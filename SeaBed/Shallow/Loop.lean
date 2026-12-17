-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Holds
import SeaBed.Shallow.Memory

/-!
# Pure loops and their summaries

This module gives the meaning of sea-mlir's `sea.loop` op in the
shallow embedding, and proves that a loop summary with an invariant is
sound and composes. The op is described in sea-mlir's design note
PureLoops.md (section 1, "Semantics", and "Formal semantics and
summaries"); sea-run runs it from sea-mlir main 4bac58c. The deep
embedding parses it, and denotes and generates it as `Sea.loop`
(`SeaBed.Deep.Denote`, `SeaBed.Deep.Gen`).

## The loop

A `sea.loop` has a state `S` (the `iter` operands: integers, pointers,
memories), read-only inputs `X` (the `ins` operands) and exits. Its body
is a function `body : X → S → Sea (LoopStep S E)`: one iteration ends with
`next s'` (`sea.loop.next`) or leaves with `exit e` (`sea.loop.exit j v`;
`E` holds the exit index `j` and its values `v`, for example as a sum
type). The body may assert, assume and read nondet values; it creates no
objects (`Sea.KeepsTable`).

Iteration `n` runs under `Sea.atCtx [.iter n]`: the body sees the oracle
shifted by the context entry `iter n`, so every site it reads is read at
the loop's context followed by `iter n`, and a loop nested in the body
extends the context once more. This is sea-run's `runCtx` and sea-unroll's
copy naming (PureLoops.md, sections 1 and 3). A context is relative: a
loop at the top of a program has context `[]`, and the body of a loop at
context `c` runs at `c ++ [.iter n]` because it runs on an oracle already
shifted by `c`.

`Sea.loopFrom body x fuel n s` is the loop L_fuel of the design note: at
most `fuel` iterations, from iteration `n` in state `s`. A run that needs
more iterations is cut and ends as `blocked`, the cut of an unrolled
program. `blocked` is benign, and partial correctness is what safety
means, so the loop is safe when `Sea.loop fuel` is safe for every fuel
(`Sea.LoopSafe`). Its other outcomes do not change once the fuel is
large enough (`Sea.loopFrom_fuel_mono`): they are the outcomes of the
least fixpoint of the design note. `stuck` keeps its meaning (a run that
sea-run cannot reach); running out of fuel is not `stuck`. Compiled,
`loopFrom` runs as the tail-recursive `Sea.loopFromTR` (the `csimp`
lemma `Sea.loopFrom_eq_loopFromRun`), so a run of many iterations does
not grow the stack.

## The context-relative oracle

The body is arbitrary Lean code in `Sea`. `Sea.atCtx d x` runs `x` on
`o.shift d`, and no operation of `Sea` recovers `o` from that view, so
the ops in the body read under the iteration's context. This is not a
guarantee about the body as a Lean term: a body can close over a value
read before the loop, for example the oracle itself by `read`, and then
look at any key. The theorems do not rely on the view for that reason.
What a body and a havoc read is a hypothesis wherever it matters
(`Sea.HavocsFrom`, `Sea.Ignores`, `Sea.DependsOn`), and a program
generated from sea, whose body reads only through its ops, meets it.
This is what lets one iteration at the context `[.summary]` stand for
every iteration `[.iter n]`.

## The loop rule

`Sea.Holds.loopFrom` is the one fuel induction for unary facts about a
loop, in the program logic of `SeaBed.Shallow.Holds`: an invariant
indexed by the head (iteration number, state, table), an obligation on
one iteration stated as `Sea.Holds`, and the fuel cut as the outcome
`blocked`. `Sea.Reach` is the strongest invariant, the heads the loop
reaches: every end of the loop comes from one (`Sea.Reach.loopFrom`) and
every invariant whose obligation holds contains it (`Sea.Reach.head`).
The unary theorems about loops that write memory
(`SeaBed.Shallow.LoopWrite`, `SeaBed.Shallow.LoopWriteMulti`) and the
symbolic loop rule `SafePost.loopFrom_bind` (`SeaBed.Sym.Deep`) are
instances.

## Safety from an invariant

`Sea.loopSafe_of_inductive` is the relational form: if `inv x s0` holds
and every iteration from a state with the invariant, on every oracle view,
has no violation and keeps the invariant (`Sea.Inductive`), the loop is
safe. It needs no havoc, and it is the loop rule with no condition on
the exits. It says nothing about the exits, so the code after the loop
gets nothing from it; the summary below does.

## The summary

Given an invariant `inv : X → S → Prop` (pure: it cannot fail), a havoc
`havoc : X → Sea S` of the state, and optional exit postconditions,
`Sea.summaryPost` is the summarized program of the design note:

    assert inv x s0
    under [.summary]:  s := havoc x;  assume inv x s
                       one iteration of the body:
                         next s'  -> assert inv x s'; block
                         exit e   -> without Post_j: continue with e
                                     with Post_j:    assert post x s0 e
                                                     e' := exitHavoc x e
                                                     assume post x s0 e'
                                                     continue with e'

`Post_j` is sea-mlir's postcondition of exit `j`, over the inputs, the
initial state and the exit values; it is optional per exit and, like the
invariant, pure. Since `E` holds the exit index with the values, it is
given by `hasPost : E → Bool`, whether the exit of `e` has one, and
`post : X → S → E → Prop`, the postcondition applied to `x`, `s0` and
`e`; `exitHavoc x e` is the fresh exit at the exit of `e`
(`Sea.summaryExit`). Without the assert, a wrong `Post_j` would be
assumed silently. The asserts of Init, Step and Exit carry the labels
`siteInit`, `siteStep` and `siteExit` (sea-mlir's `sea.summary.init`,
`.step` and `.exit`). `Sea.summary` is the summary without
postconditions, with one label `site` for its asserts: `Sea.summaryPost`
with `hasPost = fun _ => false` and `site` three times
(`Sea.summary_eq_summaryPost`); its theorems are the instances of those
below.

The obligations Step and Exit of the design note are not hypotheses of
the theorems: where one fails, the summary's assert fails, which is a
violation and covers any outcome of the loop. Where the exit's
postcondition holds, the exit havoc can return the loop's own exit.

The havoc hypothesis, `Sea.HavocsFrom inv havoc body K`, asks the havoc to
reach every state *with the invariant*, by changing only the keys `K` of
an oracle view, while the body sees what it would see on any given view
with the same interpretation of the `sea.fp` ops (`Oracle.fp`, which no
key changes). `Sea.havocsFrom_of_footprints` gives it when the body reads
only keys `Kb`, the havoc only keys `Kh`, the two are disjoint, and the
havoc can produce every state with the invariant under every
interpretation. Restricting to the invariant's
states is what makes memory states possible: `sea.mem.nondet` makes only
memories of plain bytes that no tracked update wrote, and the invariant
can say that the loop's memories are of that kind (`Clean` in
`SeaBed.Examples.MemsetLoop`). With postconditions,
`Sea.HavocsFromPost` asks the same view to make the exit havoc return the
exit the body takes, when that exit's postcondition holds of it; the
exit havoc reaches every exit value that satisfies the postcondition,
and reads keys disjoint from those of the body and the havoc
(`Sea.havocsFromPost_of_footprints`). An exit memory with a
postcondition is havocked as a memory state is, and has the same limit.

This is a decided limit (PureLoops.md, decision D8). A whole-memory
havoc by `sea.mem.nondet` cannot make a memory that holds a pointer piece
or a tracked mark, so the invariant must say that the carried memory has
neither (`Clean` in the example). In the first slice, summaries are only
for loops whose carried memory has no pointer pieces and no tracked marks,
and a verifier or VC check in sea-mlir enforces it. Without that check, a
pointer stored into the carried memory before the loop makes the
summary's first assert fail: the summary stays sound but proves nothing.
The planned extension, once there is a use, is a havoc limited to the
body's write footprint: it havocs only the cells the body may write and
keeps the others, pieces and marks included, from `s0`, and the
invariant may then refer to `s0`. Whether summaries apply at the abstract
or the placed level is still open.

A pointer in the state should go the same way as the memory, with the
invariant fixing its object and the havoc taking the object from the
inputs; no example shows it yet.

## Refinement

`Sea.Refines D p q` says that `q` covers `p`: every run of `p` that ends
in an exit or a violation (any outcome but `blocked`) has a run of `q`
from the same object table that reaches the same outcome or a violation,
on an oracle that differs from `p`'s only on the keys of `D`. It transfers
safety from `q` to `p` (`Sea.Refines.safe`) and is preserved by

* composition (`Sea.Refines.trans`), adding up the keys;
* bind (`Sea.Refines.bind`), when the witness keys of each side are keys
  the refining program of the other side does not read (`Sea.Ignores`);
* a context (`Sea.Refines.atCtx`): the keys move under it;
* the loop (`Sea.Refines.loop`): a refinement of every iteration's body
  is one of the loop, with the keys under every `[.iter n]`.

`Sea.summaryPost_refines` is the soundness theorem: the summary refines
the loop with the keys `K` of `HavocsFromPost` under `[.summary]`, and
the summary reads only those keys (`Sea.summaryPost_dependsOn`);
`Sea.summary_refines` and `Sea.summary_dependsOn` are the case without
postconditions. So two loops in sequence, each summarized with havoc and
body sites of its own, compose by `Refines.bind`; a summarized loop
nested in another loop's body composes by `Refines.bind` in the body and
`Refines.loop` around it, its keys being `[.iter j, .summary]`
in outer iteration `j` (`SeaBed.Examples.CountLoop`). Two summaries that
read the same key under the same context do not compose: their sites
must differ, as they do in a sea program, where every op has its own
site. The proofs use only the standard axioms.
-/

namespace SeaBed

/-! ## Sets of oracle keys -/

/-- A set of oracle keys, by context and site. A key `(c, site)` stands for
every value the oracle gives there: the scalars of every width and the
memory cells. -/
abbrev Keys := Ctx → Nat → Prop

namespace Keys

/-- No key. -/
def none : Keys := fun _ _ => False

/-- The keys of either set. -/
def union (K L : Keys) : Keys := fun c s => K c s ∨ L c s

/-- The key of `site` at the context `[]`. -/
def site (n : Nat) : Keys := fun c s => c = [] ∧ s = n

/-- The keys of `K` under the context `d`: `(d ++ c, site)` for every
`(c, site)` in `K`. -/
def under (d : Ctx) (K : Keys) : Keys := fun c s => ∃ c', c = d ++ c' ∧ K c' s

/-- The keys of `K` under `[.iter m]`, for every `m ≥ n`: what the
iterations of a loop from iteration `n` on read when each reads `K`. -/
def iters (n : Nat) (K : Keys) : Keys :=
  fun c s => ∃ m, n ≤ m ∧ ∃ c', c = .iter m :: c' ∧ K c' s

end Keys

/-! ## Oracles that agree off a set of keys -/

theorem Oracle.ext' {o o' : Oracle} (h1 : o.scalarAt = o'.scalarAt) (h2 : o.cellAt = o'.cellAt)
    (h3 : o.wcellAt = o'.wcellAt) (h4 : o.fp = o'.fp) : o = o' := by
  cases o; cases o'; simp_all

/-- `o'` agrees with `o` on every key outside `D`, and has the same
interpretation of the `sea.fp` ops (which is not a key: no key set
changes it). -/
def Oracle.AgreeOff (D : Keys) (o' o : Oracle) : Prop :=
  o'.fp = o.fp ∧
  ∀ c s, ¬ D c s → o'.scalarAt c s = o.scalarAt c s ∧ o'.cellAt c s = o.cellAt c s ∧
    o'.wcellAt c s = o.wcellAt c s

theorem Oracle.AgreeOff.refl (D : Keys) (o : Oracle) : o.AgreeOff D o :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem Oracle.AgreeOff.mono {D D' : Keys} {o' o : Oracle} (h : o'.AgreeOff D o)
    (hD : ∀ c s, D c s → D' c s) : o'.AgreeOff D' o :=
  ⟨h.1, fun c s hc => h.2 c s fun hd => hc (hD c s hd)⟩

theorem Oracle.AgreeOff.eq_of_none {o' o : Oracle} (h : o'.AgreeOff Keys.none o) : o' = o :=
  Oracle.ext' (funext fun c => funext fun s => (h.2 c s id).1)
    (funext fun c => funext fun s => (h.2 c s id).2.1)
    (funext fun c => funext fun s => (h.2 c s id).2.2) h.1

theorem Oracle.AgreeOff.shift {D E : Keys} {o' o : Oracle} (h : o'.AgreeOff D o) (d : Ctx)
    (hD : ∀ c s, D (d ++ c) s → E c s) : (o'.shift d).AgreeOff E (o.shift d) :=
  ⟨h.1, fun c s hc => h.2 (d ++ c) s fun hd => hc (hD c s hd)⟩

/-- `v` on the keys of `D`, `o` elsewhere, with `o`'s interpretation of the
`sea.fp` ops. -/
noncomputable def Oracle.override (D : Keys) (v o : Oracle) : Oracle :=
  open Classical in
  ⟨fun c s => if D c s then v.scalarAt c s else o.scalarAt c s,
   fun c s => if D c s then v.cellAt c s else o.cellAt c s,
   fun c s => if D c s then v.wcellAt c s else o.wcellAt c s, o.fp⟩

theorem Oracle.override_of_mem {D : Keys} {c : Ctx} {s : Nat} (h : D c s) (v o : Oracle) :
    (Oracle.override D v o).scalarAt c s = v.scalarAt c s ∧
      (Oracle.override D v o).cellAt c s = v.cellAt c s ∧
      (Oracle.override D v o).wcellAt c s = v.wcellAt c s := by
  simp [Oracle.override, h]

theorem Oracle.override_of_not_mem {D : Keys} {c : Ctx} {s : Nat} (h : ¬ D c s) (v o : Oracle) :
    (Oracle.override D v o).scalarAt c s = o.scalarAt c s ∧
      (Oracle.override D v o).cellAt c s = o.cellAt c s ∧
      (Oracle.override D v o).wcellAt c s = o.wcellAt c s := by
  simp [Oracle.override, h]

/-- `v` under the context `d`, `o` elsewhere: key `(d ++ c, site)` is key
`(c, site)` of `v`. The interpretation of the `sea.fp` ops is `v`'s, so
that the view under `d` is `v` (`Oracle.shift_graftAt`). -/
def Oracle.graftAt (o : Oracle) (d : Ctx) (v : Oracle) : Oracle :=
  ⟨fun c => if d.isPrefixOf c then v.scalarAt (c.drop d.length) else o.scalarAt c,
   fun c => if d.isPrefixOf c then v.cellAt (c.drop d.length) else o.cellAt c,
   fun c => if d.isPrefixOf c then v.wcellAt (c.drop d.length) else o.wcellAt c, v.fp⟩

@[simp] theorem Oracle.shift_graftAt (d : Ctx) (v o : Oracle) : (o.graftAt d v).shift d = v := by
  apply Oracle.ext'
  rotate_right
  · rfl
  all_goals funext c; simp [Oracle.graftAt, Oracle.shift, List.isPrefixOf_iff_prefix]

/-- Grafting a view that agrees with `o` under `d` off `D` changes only
the keys of `D` under `d`. -/
theorem Oracle.agreeOff_graftAt {D : Keys} {d : Ctx} {v o : Oracle} (h : v.AgreeOff D (o.shift d)) :
    (o.graftAt d v).AgreeOff (D.under d) o := by
  refine ⟨h.1, fun c s hc => ?_⟩
  by_cases hp : d.isPrefixOf c
  · obtain ⟨c', rfl⟩ := (List.isPrefixOf_iff_prefix.mp hp)
    have := h.2 c' s fun hd => hc ⟨c', rfl, hd⟩
    simpa [Oracle.graftAt, Oracle.shift, List.isPrefixOf_iff_prefix] using this
  · have hp' : ¬ d <+: c := by rwa [List.isPrefixOf_iff_prefix] at hp
    simp [Oracle.graftAt, hp']

/-- `o` with the scalar of site `site` and width `w` at context `[]` set to
`val`. A havoc by `Sea.nondet w site` can be steered with it. -/
def Oracle.setScalar (o : Oracle) (site w : Nat) (val : BitVec w) : Oracle where
  scalarAt c s w' := if h : c = [] ∧ s = site ∧ w' = w then h.2.2 ▸ val else o.scalarAt c s w'
  cellAt := o.cellAt
  wcellAt := o.wcellAt
  fp := o.fp

@[simp] theorem Oracle.scalar_setScalar (o : Oracle) (site w : Nat) (val : BitVec w) :
    (o.setScalar site w val).scalar site w = val := by
  simp [Oracle.setScalar, Oracle.scalar]

/-! ## Runs -/

namespace Sea

open Std.WP Lean.Order

@[simp] theorem run'_pure (a : α) (o : Oracle) (t : ObjTable) :
    (pure a : Sea α).run' o t = .ok (a, t) := rfl

@[simp] theorem run'_check (site : Nat) (c : Bool) (o : Oracle) (t : ObjTable) :
    (Sea.check site c).run' o t = if c then .ok ((), t) else .error (.failed site) := rfl

@[simp] theorem run'_assume (c : Bool) (o : Oracle) (t : ObjTable) :
    (Sea.assume c).run' o t = if c then .ok ((), t) else .error .blocked := rfl

@[simp] theorem run'_nondet (w site : Nat) (o : Oracle) (t : ObjTable) :
    (Sea.nondet w site).run' o t = .ok (o.scalar site w, t) := rfl

/-- The safety triple, read on runs: no oracle and no object table lead to
an outcome other than a halt or `blocked`. The converse of
`Sea.benign_of_safe`. -/
theorem safe_iff_run {p : Sea α} :
    Sea.Safe p ↔ ∀ o t e, p.run' o t = .error e → e = .blocked := by
  constructor
  · intro h o t e he; exact Sea.benign_of_safe h o t he
  · intro h
    refine ⟨fun o t _ => ?_⟩
    simp only [wp, WP.wpTrans, pushExcept, PredTrans.pushArg]
    have := h o t
    revert this
    simp only [Sea.run', ReaderT.run, StateT.run]
    cases p o t with
    | ok a => intro _; trivial
    | error e => intro he; cases he e rfl; trivial

/-- Safety under the interpretations `A`: no oracle whose interpretation
satisfies `A`, and no object table, leads to an outcome other than a halt
or `blocked`. A property of floating point a proof needs is such an `A`;
`SafeUnder (fun _ => True)` is `Sea.Safe` (`safeUnder_true_iff`). -/
def SafeUnder (A : FPInterp → Prop) (p : Sea α) : Prop :=
  ∀ o t e, A o.fp → p.run' o t = .error e → e = .blocked

theorem safeUnder_true_iff {p : Sea α} : SafeUnder (fun _ => True) p ↔ Sea.Safe p := by
  rw [safe_iff_run]
  exact ⟨fun h o t e => h o t e trivial, fun h o t e _ => h o t e⟩

/-- Safety under `A` implies safety under a stronger `A'`. -/
theorem SafeUnder.mono {A A' : FPInterp → Prop} {p : Sea α} (h : SafeUnder A p)
    (hA : ∀ I, A' I → A I) : SafeUnder A' p :=
  fun o t e ha he => h o t e (hA _ ha) he

/-- An end of a run that is not `blocked`: an exit or a violation. These
are the outcomes a refinement carries over. -/
def NotBlocked (r : Except Outcome (α × ObjTable)) : Prop := r ≠ .error .blocked

/-- Run `x` with the oracle shifted by the context `d`: every site `x`
reads is read at `d ++ c`, where `c` is the context `x` itself would
read at. The loop runs its iterations under it. -/
def atCtx (d : Ctx) (x : Sea α) : Sea α := fun o => x (o.shift d)

@[simp] theorem run'_atCtx (d : Ctx) (x : Sea α) (o : Oracle) (t : ObjTable) :
    (atCtx d x).run' o t = x.run' (o.shift d) t := rfl

/-! ## Footprints -/

/-- `p` does not read the keys of `D`: oracles that agree off `D` give the
same run. -/
def Ignores (D : Keys) (p : Sea α) : Prop :=
  ∀ o' o t, o'.AgreeOff D o → p.run' o' t = p.run' o t

/-- `p` reads only the keys of `K`. -/
def DependsOn (K : Keys) (p : Sea α) : Prop := Ignores (fun c s => ¬ K c s) p

theorem Ignores.mono {D D' : Keys} {p : Sea α} (h : Ignores D p) (hD : ∀ c s, D' c s → D c s) :
    Ignores D' p :=
  fun o' o t ha => h o' o t (ha.mono hD)

theorem Ignores.none (p : Sea α) : Ignores Keys.none p := by
  intro o' o t ha; rw [ha.eq_of_none]

/-- A program that does not read the oracle ignores every key. -/
theorem Ignores.of_run {p : Sea α} (h : ∀ o' o t, p.run' o' t = p.run' o t) (D : Keys) :
    Ignores D p :=
  fun o' o t _ => h o' o t

theorem Ignores.pure (a : α) (D : Keys) : Ignores D (Pure.pure a : Sea α) :=
  Ignores.of_run (fun _ _ _ => rfl) D

theorem Ignores.check (site : Nat) (c : Bool) (D : Keys) : Ignores D (Sea.check site c) :=
  Ignores.of_run (fun _ _ _ => rfl) D

theorem Ignores.assume (c : Bool) (D : Keys) : Ignores D (Sea.assume c) :=
  Ignores.of_run (fun _ _ _ => rfl) D

theorem Ignores.nondet {D : Keys} (w site : Nat) (h : ¬ D [] site) :
    Ignores D (Sea.nondet w site) := by
  intro o' o t ha
  simp only [run'_nondet, Oracle.scalar, (ha.2 [] site h).1]

theorem Ignores.memNondet {D : Keys} (site : Nat) (h : ¬ D [] site) :
    Ignores D (Sea.memNondet site) := by
  intro o' o t ha
  show Except.ok (({ byte := o'.cellAt [] site } : Mem), t) = .ok ({ byte := o.cellAt [] site }, t)
  rw [(ha.2 [] site h).2.1]

/-- A read of the interpretation reads no key: oracles that agree off
any keys have the same interpretation. -/
theorem Ignores.fp {α : Type} (D : Keys) (g : FPInterp → α) : Ignores D (Sea.fp g) := by
  intro o' o t ha
  show Except.ok (g o'.fp, t) = .ok (g o.fp, t)
  rw [ha.1]

theorem Ignores.bind {D : Keys} {x : Sea α} {f : α → Sea β} (hx : Ignores D x)
    (hf : ∀ a, Ignores D (f a)) : Ignores D (x >>= f) := by
  intro o' o t ha
  rw [run'_bind, run'_bind, hx o' o t ha]
  cases x.run' o t with
  | error e => rfl
  | ok p => exact hf p.1 o' o p.2 ha

theorem Ignores.ite {D : Keys} {c : Prop} [Decidable c] {x y : Sea α} (hx : Ignores D x)
    (hy : Ignores D y) : Ignores D (if c then x else y) := by
  split <;> assumption

theorem Ignores.atCtx {D E : Keys} {p : Sea α} (d : Ctx) (h : Ignores E p)
    (hD : ∀ c s, D (d ++ c) s → E c s) : Ignores D (atCtx d p) :=
  fun _ _ t ha => h _ _ t (ha.shift d hD)

/-! ## Refinement -/

/-- `r'` covers `r`: it is `r`, or a violation. A safe program has
neither, so covering transfers safety. -/
def Covers (r r' : Except Outcome (α × ObjTable)) : Prop :=
  r' = r ∨ ∃ e, r' = .error e ∧ e ≠ .blocked

/-- `q` refines `p` with witnesses in `D`: every run of `p` that is not
`blocked` is covered by a run of `q` from the same table, on an oracle
that differs from `p`'s only on the keys of `D`. -/
def Refines (D : Keys) (p q : Sea α) : Prop :=
  ∀ o t r, p.run' o t = r → NotBlocked r → ∃ o', o'.AgreeOff D o ∧ Covers r (q.run' o' t)

theorem Refines.refl (p : Sea α) : Refines Keys.none p p :=
  fun o _ _ h _ => ⟨o, .refl _ _, Or.inl h⟩

theorem Refines.mono {D D' : Keys} {p q : Sea α} (h : Refines D p q)
    (hD : ∀ c s, D c s → D' c s) : Refines D' p q := by
  intro o t r hp hr
  obtain ⟨o', ha, hc⟩ := h o t r hp hr
  exact ⟨o', ha.mono hD, hc⟩

/-- Refinement is transitive: the witness keys add up. -/
theorem Refines.trans {D₁ D₂ : Keys} {p q r : Sea α} (h₁ : Refines D₁ p q) (h₂ : Refines D₂ q r) :
    Refines (D₁.union D₂) p r := by
  intro o t res hp hr
  obtain ⟨o₁, ha₁, hc₁⟩ := h₁ o t res hp hr
  have agree : ∀ {o₂ : Oracle}, o₂.AgreeOff D₂ o₁ → o₂.AgreeOff (D₁.union D₂) o := by
    intro o₂ ha₂
    refine ⟨ha₂.1.trans ha₁.1, fun c s hc => ?_⟩
    have a := ha₂.2 c s (fun h => hc (Or.inr h))
    have b := ha₁.2 c s (fun h => hc (Or.inl h))
    exact ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩
  rcases hc₁ with hc₁ | ⟨e, hc₁, he⟩
  · obtain ⟨o₂, ha₂, hc₂⟩ := h₂ o₁ t res hc₁ hr
    exact ⟨o₂, agree ha₂, hc₂⟩
  · obtain ⟨o₂, ha₂, hc₂⟩ := h₂ o₁ t _ hc₁ (by intro h; cases h; exact he rfl)
    refine ⟨o₂, agree ha₂, ?_⟩
    rcases hc₂ with hc₂ | ⟨e', hc₂, he'⟩
    · exact Or.inr ⟨e, hc₂, he⟩
    · exact Or.inr ⟨e', hc₂, he'⟩

/-- **Refinement transfers safety.** -/
theorem Refines.safe {D : Keys} {p q : Sea α} (h : Refines D p q) (hq : Sea.Safe q) :
    Sea.Safe p := by
  rw [safe_iff_run] at hq ⊢
  intro o t e he
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨o', _, hc⟩ := h o t _ he (by intro h; cases h; exact hne rfl)
  rcases hc with hc | ⟨e', hc, hne'⟩
  · exact hne (hq _ _ _ hc)
  · exact hne' (hq _ _ _ hc)

/-- **Refinement keeps safety under every set of interpretations.** The
witness oracle of a refinement has the interpretation of the run it
covers (`AgreeOff`), so a refinement relates runs under one
interpretation, and safety of `q` under `A` gives safety of `p` under
`A`. -/
theorem Refines.safeUnder {D : Keys} {A : FPInterp → Prop} {p q : Sea α} (h : Refines D p q)
    (hq : SafeUnder A q) : SafeUnder A p := by
  intro o t e hA he
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨o', ha, hc⟩ := h o t _ he (by intro h; cases h; exact hne rfl)
  have hA' : A o'.fp := ha.1 ▸ hA
  rcases hc with hc | ⟨e', hc, hne'⟩
  · exact hne (hq _ _ _ hA' hc)
  · exact hne' (hq _ _ _ hA' hc)

/-- **Refinement is preserved by bind**, when each side's witness keys are
invisible to the other side's refining program. -/
theorem Refines.bind {D₁ D₂ : Keys} {p q : Sea α} {f g : α → Sea β}
    (hpq : Refines D₁ p q) (hfg : ∀ a, Refines D₂ (f a) (g a)) (hq : Ignores D₂ q)
    (hg : ∀ a, Ignores D₁ (g a)) : Refines (D₁.union D₂) (p >>= f) (q >>= g) := by
  intro o t r h hr
  rw [run'_bind] at h
  cases hp : p.run' o t with
  | error e =>
    rw [hp] at h
    subst h
    have hne : e ≠ .blocked := fun h' => hr (by subst h'; rfl)
    obtain ⟨o₁, ha, hc⟩ := hpq o t _ hp (fun h' => hne (by cases h'; rfl))
    refine ⟨o₁, ha.mono fun _ _ h => Or.inl h, ?_⟩
    rw [run'_bind]
    rcases hc with hc | ⟨e', hc, hne⟩ <;> rw [hc]
    · exact Or.inl rfl
    · exact Or.inr ⟨e', rfl, hne⟩
  | ok p' =>
    obtain ⟨a, t₁⟩ := p'
    rw [hp] at h
    obtain ⟨o₁, ha₁, hc₁⟩ := hpq o t _ hp (by intro h; cases h)
    rcases hc₁ with hc₁ | ⟨e', hc₁, hne⟩
    · obtain ⟨o₂, ha₂, hc₂⟩ := hfg a o t₁ r h hr
      refine ⟨Oracle.override D₁ o₁ o₂, ?_, ?_⟩
      · refine ⟨ha₂.1, fun c s hc => ?_⟩
        have h1 : ¬ D₁ c s := fun h => hc (Or.inl h)
        have h2 : ¬ D₂ c s := fun h => hc (Or.inr h)
        rw [(Oracle.override_of_not_mem h1 _ _).1, (Oracle.override_of_not_mem h1 _ _).2.1,
            (Oracle.override_of_not_mem h1 _ _).2.2]
        exact ha₂.2 c s h2
      · have e₁ : q.run' (Oracle.override D₁ o₁ o₂) t = q.run' o₁ t := by
          apply hq
          refine ⟨ha₂.1.trans ha₁.1.symm, fun c s hc => ?_⟩
          by_cases h1 : D₁ c s
          · exact Oracle.override_of_mem h1 _ _
          · rw [(Oracle.override_of_not_mem h1 _ _).1, (Oracle.override_of_not_mem h1 _ _).2.1,
                (Oracle.override_of_not_mem h1 _ _).2.2,
              (ha₂.2 c s hc).1, (ha₂.2 c s hc).2.1, (ha₂.2 c s hc).2.2, (ha₁.2 c s h1).1,
              (ha₁.2 c s h1).2.1, (ha₁.2 c s h1).2.2]
            exact ⟨rfl, rfl, rfl⟩
        have e₂ : (g a).run' (Oracle.override D₁ o₁ o₂) t₁ = (g a).run' o₂ t₁ := by
          apply hg a
          exact ⟨rfl, fun c s hc => Oracle.override_of_not_mem hc _ _⟩
        rw [run'_bind, e₁, hc₁]
        simp only
        rw [e₂]
        exact hc₂
    · refine ⟨o₁, ha₁.mono fun _ _ h => Or.inl h, ?_⟩
      rw [run'_bind, hc₁]
      exact Or.inr ⟨e', rfl, hne⟩

/-- **Refinement is preserved under a context**: the witness keys move
under it. -/
theorem Refines.atCtx {D : Keys} {p q : Sea α} (d : Ctx) (h : Refines D p q) :
    Refines (D.under d) (atCtx d p) (atCtx d q) := by
  intro o t r hp hr
  obtain ⟨v, hv, hc⟩ := h (o.shift d) t r hp hr
  refine ⟨o.graftAt d v, Oracle.agreeOff_graftAt hv, ?_⟩
  simpa only [run'_atCtx, Oracle.shift_graftAt] using hc

end Sea

/-! ## The loop -/

/-- How one iteration of a loop body ends: with the next state
(`sea.loop.next`) or by leaving the loop (`sea.loop.exit j v`, with the
exit index and values in `e`). -/
inductive LoopStep (S E : Type) where
  | next (s : S)
  | exit (e : E)

namespace Sea

variable {X S E : Type}

/-- The loop L_fuel from iteration `n` in state `s`: at most `fuel`
iterations; iteration `n` runs the body under `[.iter n]`. A run that needs
more iterations is cut, as `blocked`. -/
def loopFrom (body : X → S → Sea (LoopStep S E)) (x : X) : (fuel n : Nat) → S → Sea E
  | 0, _, _ => fun _ _ => .error .blocked
  | fuel + 1, n, s => do
    match ← atCtx [.iter n] (body x s) with
    | .next s' => loopFrom body x fuel (n + 1) s'
    | .exit e => pure e

/-- `sea.loop` with inputs `x` and initial state `s0`, cut after `fuel`
iterations. -/
def loop (fuel : Nat) (body : X → S → Sea (LoopStep S E)) (x : X) (s0 : S) : Sea E :=
  loopFrom body x fuel 0 s0

/-- The loop is safe: safe at every fuel. Non-termination is not a
violation (partial correctness). -/
def LoopSafe (body : X → S → Sea (LoopStep S E)) (x : X) (s0 : S) : Prop :=
  ∀ fuel, Sea.Safe (loop fuel body x s0)

theorem loopFrom_succ (body : X → S → Sea (LoopStep S E)) (x : X) (fuel n : Nat) (s : S) :
    loopFrom body x (fuel + 1) n s =
      (atCtx [.iter n] (body x s) >>= fun st => match st with
        | .next s' => loopFrom body x fuel (n + 1) s'
        | .exit e => pure e) := rfl

theorem run'_loopFrom_succ (body : X → S → Sea (LoopStep S E)) (x : X) (fuel n : Nat) (s : S)
    (o : Oracle) (t : ObjTable) :
    (loopFrom body x (fuel + 1) n s).run' o t =
      match (body x s).run' (o.shift [.iter n]) t with
      | .ok (.next s', t') => (loopFrom body x fuel (n + 1) s').run' o t'
      | .ok (.exit e, t') => .ok (e, t')
      | .error e => .error e := by
  simp only [loopFrom, run'_bind, run'_atCtx]
  cases (body x s).run' (o.shift [.iter n]) t with
  | error e => rfl
  | ok p => obtain ⟨a, t'⟩ := p; cases a <;> rfl

/-! ## The loop rule

One theorem does the fuel induction for every unary fact about a loop:
`Holds.loopFrom`. Its invariant `inv n s t` is indexed by the head: it
holds of the state `s` and table `t` at the start of iteration `n`. Its
one obligation is a `Holds` of the body, at the oracle view of that
iteration: a `next` state satisfies the invariant at the next head, an
exit satisfies `Q`, and an outcome satisfies `Qe`. The fuel cut is the
outcome `blocked`, so `Qe .blocked` is the price of partial correctness.
There is no ghost accumulator: a fact that grows over the iterations (the
cells written so far, the count) goes into the invariant, with the head
index or the state to say how far it has grown.

`Reach` is the strongest such invariant: the heads that the loop
reaches. Every end of the loop comes from a reached head
(`Reach.loopFrom`), and every invariant whose obligation holds contains
it (`Reach.head`). -/

/-- The postcondition of one iteration from the head of iteration `n`: a
`next` state satisfies the invariant at head `n + 1`, an exit `e`
satisfies `Q`. -/
def StepPost (inv : Nat → S → ObjTable → Prop) (Q : E → ObjTable → Prop) (n : Nat) :
    LoopStep S E → ObjTable → Prop
  | .next s', t' => inv (n + 1) s' t'
  | .exit e, t' => Q e t'

/-- A computation under a context is the computation on the shifted
oracle. -/
theorem holds_atCtx {α : Type} {d : Ctx} {x : Sea α} {Q : α → ObjTable → Prop}
    {Qe : Outcome → Prop} {o : Oracle} {t : ObjTable} :
    Holds (atCtx d x) Q Qe o t ↔ Holds x Q Qe (o.shift d) t := Iff.rfl

/-- **The loop rule.** If every iteration from a head with the
invariant, run on that iteration's view of the oracle, ends in a `next`
state with the invariant at the next head, an exit with `Q`, or an
outcome with `Qe`, and the fuel cut is allowed (`Qe .blocked`), then the
loop from any head with the invariant ends with `Q` or `Qe`. This is the
one fuel induction over `Sea.loopFrom` for unary facts. The obligation
comes before the fuel cut, so a cut proved by `rfl` or `trivial` is
checked against the `Qe` of the obligation (or of the goal) rather than
fixing it. -/
theorem Holds.loopFrom {body : X → S → Sea (LoopStep S E)} {x : X} {o : Oracle}
    {inv : Nat → S → ObjTable → Prop} {Q : E → ObjTable → Prop} {Qe : Outcome → Prop}
    (hstep : ∀ n s t, inv n s t →
      Holds (body x s) (StepPost inv Q n) Qe (o.shift [.iter n]) t)
    (hcut : Qe .blocked) :
    ∀ fuel n s t, inv n s t → Holds (Sea.loopFrom body x fuel n s) Q Qe o t
  | 0, _, _, _, _ => hcut
  | fuel + 1, n, s, t, h => by
    rw [loopFrom_succ]
    refine Holds.bind (holds_atCtx.mpr ((hstep n s t h).mono (fun st t' hp => ?_) (fun _ he => he)))
    cases st with
    | next s' => exact Holds.loopFrom hstep hcut fuel (n + 1) s' t' hp
    | exit e => exact Holds.pure hp

/-- The loop rule for `Sea.loop`: the loop from head 0. -/
theorem Holds.loop {body : X → S → Sea (LoopStep S E)} {x : X} {s0 : S} {fuel : Nat}
    {o : Oracle} {t : ObjTable} {inv : Nat → S → ObjTable → Prop} {Q : E → ObjTable → Prop}
    {Qe : Outcome → Prop}
    (hstep : ∀ n s t, inv n s t →
      Holds (body x s) (StepPost inv Q n) Qe (o.shift [.iter n]) t)
    (hcut : Qe .blocked) (hinit : inv 0 s0 t) : Holds (Sea.loop fuel body x s0) Q Qe o t :=
  Holds.loopFrom hstep hcut fuel 0 s0 t hinit

/-- The loop rule with the body's obligation on every oracle view, as a
proof that does not look at the oracle gives it. -/
theorem Holds.loopFrom_anyOracle {body : X → S → Sea (LoopStep S E)} {x : X} {o : Oracle}
    {inv : Nat → S → ObjTable → Prop} {Q : E → ObjTable → Prop} {Qe : Outcome → Prop}
    (hstep : ∀ n s v t, inv n s t → Holds (body x s) (StepPost inv Q n) Qe v t)
    (hcut : Qe .blocked) :
    ∀ fuel n s t, inv n s t → Holds (Sea.loopFrom body x fuel n s) Q Qe o t :=
  Holds.loopFrom (fun n s t h => hstep n s _ t h) hcut

/-- The heads a loop reaches from head `n0` in state `s0` with table
`t0`, on oracle `o`: the start, and the `next` state and table of an
iteration from a reached head, run on that iteration's view. The
strongest invariant of the loop; it does not depend on the fuel. -/
inductive Reach (body : X → S → Sea (LoopStep S E)) (x : X) (o : Oracle) (n0 : Nat) (s0 : S)
    (t0 : ObjTable) : Nat → S → ObjTable → Prop
  /-- The start head is reached. -/
  | start : Reach body x o n0 s0 t0 n0 s0 t0
  /-- An iteration from a reached head that continues reaches the next head. -/
  | next {n : Nat} {s s' : S} {t t' : ObjTable} : Reach body x o n0 s0 t0 n s t →
      (body x s).run' (o.shift [.iter n]) t = .ok (.next s', t') →
      Reach body x o n0 s0 t0 (n + 1) s' t'

/-- **Every end of a loop comes from a reached head.** A normal end is an
exit of an iteration from a reached head; an outcome is the fuel cut or
the outcome of an iteration from a reached head. -/
theorem Reach.loopFrom {body : X → S → Sea (LoopStep S E)} {x : X} {o : Oracle} (fuel n0 : Nat)
    (s0 : S) (t0 : ObjTable) :
    Holds (Sea.loopFrom body x fuel n0 s0)
      (fun e t' => ∃ n s t, Reach body x o n0 s0 t0 n s t ∧
        (body x s).run' (o.shift [.iter n]) t = .ok (.exit e, t'))
      (fun e => e = .blocked ∨ ∃ n s t, Reach body x o n0 s0 t0 n s t ∧
        (body x s).run' (o.shift [.iter n]) t = .error e) o t0 := by
  refine Holds.loopFrom (inv := Reach body x o n0 s0 t0) (fun n s t hr => ?_) (.inl rfl)
    fuel n0 s0 t0 .start
  refine Holds.intro (fun st t' hb => ?_) (fun e hb => .inr ⟨n, s, t, hr, hb⟩)
  cases st with
  | next s' => exact .next hr hb
  | exit e => exact ⟨n, s, t, hr, hb⟩

/-- **The invariant holds at every reached head.** An invariant that
holds at the start and whose loop-rule obligation holds (for any `Q` and
`Qe`) contains `Reach`: it holds at the head of every iteration the loop
runs, whatever the loop does after. -/
theorem Reach.head {body : X → S → Sea (LoopStep S E)} {x : X} {o : Oracle} {n0 : Nat} {s0 : S}
    {t0 : ObjTable} {inv : Nat → S → ObjTable → Prop} {Q : E → ObjTable → Prop}
    {Qe : Outcome → Prop} (hinit : inv n0 s0 t0)
    (hstep : ∀ n s t, inv n s t →
      Holds (body x s) (StepPost inv Q n) Qe (o.shift [.iter n]) t)
    {n : Nat} {s : S} {t : ObjTable} (h : Reach body x o n0 s0 t0 n s t) : inv n s t := by
  induction h with
  | start => exact hinit
  | next _ hb ih => exact (hstep _ _ _ ih).ok hb

/-- More fuel does not change an outcome other than `blocked`: the outcomes
of `loop` over all fuels, `blocked` aside, are those of the least
fixpoint characterization, and a fuel that reaches one is enough. It
relates the runs at two fuels, so it does its own induction on the fuel;
the loop rule `Sea.Holds.loopFrom` is for unary facts. -/
theorem loopFrom_fuel_mono (body : X → S → Sea (LoopStep S E)) (x : X) (o : Oracle) :
    ∀ (fuel k n : Nat) (s : S) (t : ObjTable) (r : Except Outcome (E × ObjTable)),
      (loopFrom body x fuel n s).run' o t = r → NotBlocked r →
      (loopFrom body x (fuel + k) n s).run' o t = r := by
  intro fuel
  induction fuel with
  | zero => intro k n s t r h hr; exact absurd h.symm hr
  | succ fuel ih =>
    intro k n s t r h hr
    rw [Nat.add_right_comm, run'_loopFrom_succ]
    rw [run'_loopFrom_succ] at h
    cases hb : (body x s).run' (o.shift [.iter n]) t with
    | error e => rw [hb] at h; exact h
    | ok p =>
      obtain ⟨a, t'⟩ := p
      rw [hb] at h
      cases a with
      | next s' => exact ih k _ _ _ r h hr
      | exit e => exact h

/-- `loopFrom` with the oracle and the object table as arguments, so that
the next iteration is a tail call. The compiled code of `loopFrom` is
this function (`loopFrom_eq_loopFromRun`, a `csimp` lemma), so a long
loop runs in constant stack; the evaluator of the deep embedding
(`SeaBed.Deep.Prog.runAt`) calls it directly. -/
def loopFromTR (body : X → S → Sea (LoopStep S E)) (x : X) :
    (fuel n : Nat) → S → Oracle → ObjTable → Except Outcome (E × ObjTable)
  | 0, _, _, _, _ => .error .blocked
  | fuel + 1, n, s, o, t =>
    match body x s (o.shift [.iter n]) t with
    | .ok (.next s', t') => loopFromTR body x fuel (n + 1) s' o t'
    | .ok (.exit e, t') => .ok (e, t')
    | .error e => .error e

/-- `loopFromTR` runs as `loopFrom`. It relates two implementations of the
loop, so it does its own induction on the fuel; the loop rule
`Sea.Holds.loopFrom` is for unary facts. -/
theorem loopFromTR_eq (body : X → S → Sea (LoopStep S E)) (x : X) :
    ∀ (fuel n : Nat) (s : S) (o : Oracle) (t : ObjTable),
      loopFromTR body x fuel n s o t = (loopFrom body x fuel n s).run' o t := by
  intro fuel
  induction fuel with
  | zero => intro n s o t; rfl
  | succ fuel ih =>
    intro n s o t
    rw [run'_loopFrom_succ]
    show (match body x s (o.shift [.iter n]) t with
      | .ok (.next s', t') => loopFromTR body x fuel (n + 1) s' o t'
      | .ok (.exit e, t') => .ok (e, t')
      | .error e => .error e) = _
    change _ = (match (body x s) (o.shift [.iter n]) t with
      | .ok (.next s', t') => (loopFrom body x fuel (n + 1) s').run' o t'
      | .ok (.exit e, t') => .ok (e, t')
      | .error e => .error e)
    cases body x s (o.shift [.iter n]) t with
    | error e => rfl
    | ok p =>
      obtain ⟨a, t'⟩ := p
      cases a with
      | next s' => exact ih (n + 1) s' o t'
      | exit e => rfl

/-- `loopFromTR` as a computation of `Sea`. -/
def loopFromRun (body : X → S → Sea (LoopStep S E)) (x : X) (fuel n : Nat) (s : S) : Sea E :=
  fun o t => loopFromTR body x fuel n s o t

/-- The compiled code of `loopFrom` is the tail-recursive `loopFromTR`. -/
@[csimp] theorem loopFrom_eq_loopFromRun : @loopFrom = @loopFromRun := by
  funext X S E body x fuel n s o t
  exact (loopFromTR_eq body x fuel n s o t).symm

/-- A loop ignores a key set whose keys under `[.iter m]`, for every
iteration `m` it can run, are keys its body ignores. It relates the runs
on two oracles, so it does its own induction on the fuel; the loop rule
`Sea.Holds.loopFrom` is for unary facts. -/
theorem loopFrom_ignores {D K : Keys} {body : X → S → Sea (LoopStep S E)} {x : X}
    (hb : ∀ s, Ignores K (body x s)) :
    ∀ (fuel n : Nat) (s : S), (∀ m c st, n ≤ m → D (.iter m :: c) st → K c st) →
      Ignores D (loopFrom body x fuel n s) := by
  intro fuel
  induction fuel with
  | zero => intro n s _; exact Ignores.of_run (fun _ _ _ => rfl) D
  | succ fuel ih =>
    intro n s hD o' o t ha
    rw [run'_loopFrom_succ, run'_loopFrom_succ,
      hb s _ _ t (ha.shift [.iter n] fun c st h => hD n c st (Nat.le_refl n) h)]
    cases (body x s).run' (o.shift [.iter n]) t with
    | error e => rfl
    | ok p =>
      obtain ⟨a, t'⟩ := p
      cases a with
      | next s' => exact ih (n + 1) s' (fun m c st hm h => hD m c st (by omega) h) o' o t' ha
      | exit e => rfl

/-- **Refinement is preserved by the loop**: if every iteration's body is
refined with witnesses in `D`, the loop is, with witnesses in `D` under
every iteration's context. It relates two loops, so it does its own
induction on the fuel; the loop rule `Sea.Holds.loopFrom` is for unary
facts. -/
theorem Refines.loopFrom {D : Keys} {body body' : X → S → Sea (LoopStep S E)} {x : X}
    (hb : ∀ s, Refines D (body x s) (body' x s)) :
    ∀ (fuel n : Nat) (s : S),
      Refines (Keys.iters n D) (loopFrom body x fuel n s) (loopFrom body' x fuel n s) := by
  intro fuel
  induction fuel with
  | zero => intro n s o t r h hr; exact absurd h.symm hr
  | succ fuel ih =>
    intro n s
    rw [loopFrom_succ, loopFrom_succ]
    refine (Refines.bind (D₂ := Keys.iters (n + 1) D) ((hb s).atCtx [.iter n]) ?_ ?_ ?_).mono ?_
    · intro st
      cases st with
      | next s' => exact ih (n + 1) s'
      | exit e => exact (Refines.refl _).mono fun _ _ h => h.elim
    · refine Ignores.atCtx [.iter n] (Ignores.none _) ?_
      rintro c st ⟨m, hm, c', hc, -⟩
      simp only [List.cons_append, List.nil_append, List.cons.injEq, CtxEntry.iter.injEq] at hc
      omega
    · intro st
      cases st with
      | next s' =>
        refine loopFrom_ignores (K := Keys.none) (fun _ => Ignores.none _) fuel (n + 1) s' ?_
        rintro m c st hm ⟨c', hc, -⟩
        simp only [List.cons_append, List.nil_append, List.cons.injEq, CtxEntry.iter.injEq] at hc
        omega
      | exit e => exact Ignores.pure e _
    · rintro c st (⟨c', rfl, h⟩ | ⟨m, hm, c', rfl, h⟩)
      · exact ⟨n, Nat.le_refl n, c', rfl, h⟩
      · exact ⟨m, by omega, c', rfl, h⟩

theorem Refines.loop {D : Keys} {body body' : X → S → Sea (LoopStep S E)} {x : X}
    (hb : ∀ s, Refines D (body x s) (body' x s)) (fuel : Nat) (s0 : S) :
    Refines (Keys.iters 0 D) (loop fuel body x s0) (loop fuel body' x s0) :=
  Refines.loopFrom hb fuel 0 s0

/-! ## Safety from an inductive invariant -/

/-- `inv` is an inductive invariant of the body with inputs `x`: from a
state with the invariant, on every oracle view and table, an iteration
ends in no violation, and a next state has the invariant. -/
def Inductive (inv : X → S → Prop) (body : X → S → Sea (LoopStep S E)) (x : X) : Prop :=
  ∀ v t s, inv x s →
    (∀ e, (body x s).run' v t = .error e → e = .blocked) ∧
    ∀ s' t', (body x s).run' v t = .ok (.next s', t') → inv x s'

/-- **The loop is safe if it has an inductive invariant** that holds
initially. No havoc and no summary program are needed; this is the
relational form of the summary obligations. -/
theorem loopSafe_of_inductive {inv : X → S → Prop} {body : X → S → Sea (LoopStep S E)} {x : X}
    {s0 : S} (hinit : inv x s0) (hind : Inductive inv body x) : LoopSafe body x s0 := by
  intro fuel
  refine safe_iff_holds.mpr fun o t => ?_
  refine Holds.loopFrom (inv := fun _ s _ => inv x s) (fun n s t hs => ?_) trivial
    fuel 0 s0 t hinit
  obtain ⟨hviol, hnext⟩ := hind (o.shift [.iter n]) t s hs
  refine Holds.intro (fun st t' hb => ?_) (fun e hb => by rw [hviol e hb]; trivial)
  cases st with
  | next s' => exact hnext s' t' hb
  | exit _ => trivial

/-! ## The summary -/

/-- The body's iteration does not change the object table: it creates no
objects. -/
def KeepsTable (x : Sea α) : Prop :=
  ∀ o t a t', x.run' o t = .ok (a, t') → t' = t

variable (inv : X → S → Prop) [∀ x s, Decidable (inv x s)] (site siteInit siteStep siteExit : Nat)
  (havoc : X → Sea S) (hasPost : E → Bool) (post : X → S → E → Prop)
  [∀ x s0 e, Decidable (post x s0 e)]
  (exitHavoc : X → E → Sea E) (body : X → S → Sea (LoopStep S E))

/-- The end of the summarized iteration at exit `e`. Without a
postcondition (`hasPost e = false`) it continues with `e`. With one, it
asserts `post x s0 e`, takes a fresh exit `e' ← exitHavoc x e`, assumes
`post x s0 e'` and continues with `e'`.

`E` holds the exit index `j` and its values `v_j`, so the `Post_j` of
sea-mlir, one optional region per exit over `(ins, s0, v_j)`, is here
`hasPost`, which says whether the exit of `e` has one, and `post`, the
predicate of that exit applied to `x`, `s0` and `e`. `exitHavoc x e` is
the fresh `v'` of the same exit: it gets `e` so that it can keep its exit
index and havoc only its values. Soundness asks only that it can produce
`e` itself when `post x s0 e` holds (`Sea.HavocsFromPost`); that `hasPost`
and the exit index of `exitHavoc`'s result depend on the index alone is
what makes the model the design note's, and the theorems do not need
it. The assert carries the label `siteExit` (sea-mlir's
`sea.summary.exit`). -/
def summaryExit (x : X) (s0 : S) (e : E) : Sea E :=
  if hasPost e then do
    Sea.check siteExit (decide (post x s0 e))
    let e' ← exitHavoc x e
    Sea.assume (decide (post x s0 e'))
    pure e'
  else pure e

/-- The summarized iteration with exit postconditions, read at the
context `[.summary]`: havoc the state, assume the invariant, run the body
once; on `next` assert the invariant and block, on `exit` end with
`Sea.summaryExit`, which needs the initial state `s0` for the
postcondition. -/
def summaryIterPost (x : X) (s0 : S) : Sea E := do
  let s ← havoc x
  Sea.assume (decide (inv x s))
  match ← body x s with
  | .next s' =>
    Sea.check siteStep (decide (inv x s'))
    fun _ _ => .error .blocked
  | .exit e => summaryExit siteExit hasPost post exitHavoc x s0 e

/-- The loop replaced by its summary with exit postconditions: assert the
invariant on the initial state, then one summarized iteration under
`[.summary]`. This is the summarized program of the design note. The
asserts of the contract carry the labels `siteInit`, `siteStep` and
`siteExit`, as sea-mlir names them `sea.summary.init`, `.step` and
`.exit`. -/
def summaryPost (x : X) (s0 : S) : Sea E := do
  Sea.check siteInit (decide (inv x s0))
  atCtx [.summary] (summaryIterPost inv siteStep siteExit havoc hasPost post exitHavoc body x s0)

/-- The summarized iteration without exit postconditions: on `exit` it
continues with the exit the body computes. -/
def summaryIter (x : X) : Sea E := do
  let s ← havoc x
  Sea.assume (decide (inv x s))
  match ← body x s with
  | .next s' =>
    Sea.check site (decide (inv x s'))
    fun _ _ => .error .blocked
  | .exit e => pure e

/-- The loop replaced by its summary without exit postconditions: assert
the invariant on the initial state, then one summarized iteration under
`[.summary]`. -/
def summary (x : X) (s0 : S) : Sea E := do
  Sea.check site (decide (inv x s0))
  atCtx [.summary] (summaryIter inv site havoc body x)

/-- The havoc reaches every state with the invariant, changing only the
keys `K` of a view and keeping what the body sees of another view `w`: for
all views `w` and `base` and every state `s` with the invariant there is a
view `v` that agrees with `base` off `K`, on which `havoc` returns `s`
(and keeps the table), and on which the body runs as on `w`, when `w`
and `base` interpret the `sea.fp` ops alike (as two views of one
oracle do). `havocsFrom_of_footprints` gives it from footprints. -/
def HavocsFrom (K : Keys) : Prop :=
  ∀ x (w base : Oracle) t s, w.fp = base.fp → inv x s → ∃ v, v.AgreeOff K base ∧
    (havoc x).run' v t = .ok (s, t) ∧ ∀ s₁ t₁, (body x s₁).run' v t₁ = (body x s₁).run' w t₁

/-- `Sea.HavocsFrom` with the exit havoc: the view `v` also makes the exit
havoc reproduce the exit the body takes on `w` from `s`, when that exit
has a postcondition and it holds of it (with the initial state `s0`).
`havocsFromPost_of_footprints` gives it from footprints. -/
def HavocsFromPost (K : Keys) : Prop :=
  ∀ x s0 (w base : Oracle) t s, w.fp = base.fp → inv x s → ∃ v, v.AgreeOff K base ∧
    (havoc x).run' v t = .ok (s, t) ∧
    (∀ s₁ t₁, (body x s₁).run' v t₁ = (body x s₁).run' w t₁) ∧
    ∀ e t', (body x s).run' w t = .ok (.exit e, t') → hasPost e = true → post x s0 e →
      (exitHavoc x e).run' v t' = .ok (e, t')

variable {inv site siteInit siteStep siteExit havoc hasPost post exitHavoc body}

/-- Without exit postconditions the summary is `Sea.summaryPost` with no
exit having one and the one label `site` for every assert; `post` and
`exitHavoc` are then never run. -/
theorem summaryIter_eq_summaryIterPost (x : X) (s0 : S) :
    summaryIter inv site havoc body x =
      summaryIterPost inv site site havoc (fun _ => false) post exitHavoc body x s0 := rfl

theorem summary_eq_summaryPost (x : X) (s0 : S) :
    summary inv site havoc body x s0 =
      summaryPost inv site site site havoc (fun _ => false) post exitHavoc body x s0 := rfl

omit [∀ x s, Decidable (inv x s)] [∀ x s0 e, Decidable (post x s0 e)] in
/-- With no exit postcondition, the exit havoc is never asked for. -/
theorem HavocsFrom.toPost {K : Keys} (h : HavocsFrom inv havoc body K) :
    HavocsFromPost inv havoc (fun _ => false) post exitHavoc body K := by
  intro x _ w base t s hfp hs
  obtain ⟨v, ha, hh, hb⟩ := h x w base t s hfp hs
  exact ⟨v, ha, hh, hb, fun _ _ _ hp => nomatch hp⟩

theorem run'_summaryIterPost_of_havoc {x : X} {s0 : S} {v : Oracle} {t : ObjTable} {s : S}
    (hh : (havoc x).run' v t = .ok (s, t)) (hs : inv x s) :
    (summaryIterPost inv siteStep siteExit havoc hasPost post exitHavoc body x s0).run' v t =
      match (body x s).run' v t with
      | .ok (.next s', _) => if inv x s' then .error .blocked else .error (.failed siteStep)
      | .ok (.exit e, t') => (summaryExit siteExit hasPost post exitHavoc x s0 e).run' v t'
      | .error e => .error e := by
  simp only [summaryIterPost, run'_bind, hh, run'_assume, hs, decide_true, ↓reduceIte]
  cases (body x s).run' v t with
  | error e => rfl
  | ok p =>
    obtain ⟨a, t'⟩ := p
    cases a with
    | exit e => rfl
    | next s' =>
      simp only [run'_bind, run'_check]
      by_cases h' : inv x s' <;> simp [h'] <;> rfl

/-- The end of the summarized iteration covers the exit `e`: without a
postcondition it is `e`; with one that fails, the assert fails; with one
that holds, the exit havoc can return `e`. -/
theorem summaryExit_covers {x : X} {s0 : S} {e : E} {v : Oracle} {t : ObjTable}
    (he : hasPost e = true → post x s0 e → (exitHavoc x e).run' v t = .ok (e, t)) :
    Covers (.ok (e, t)) ((summaryExit siteExit hasPost post exitHavoc x s0 e).run' v t) := by
  unfold summaryExit
  cases hp : hasPost e with
  | false => exact Or.inl rfl
  | true =>
    by_cases hq : post x s0 e
    · refine Or.inl ?_
      simp only [↓reduceIte, run'_bind, run'_check, hq, decide_true, he hp hq, run'_assume,
        run'_pure]
    · refine Or.inr ⟨.failed siteExit, ?_, by simp⟩
      simp only [↓reduceIte, run'_bind, run'_check, hq, decide_false]
      rfl

omit [∀ x s, Decidable (inv x s)] [∀ x s0 e, Decidable (post x s0 e)] in
/-- The havoc hypothesis from footprints, with the exit havoc: the body
reads only `Kb`, the havoc only `Kh`, the exit havoc only `Ke`, the three
are pairwise disjoint, the havoc reaches every state with the invariant
on some view with any given interpretation of the `sea.fp` ops, and the
exit havoc reaches every exit whose postcondition holds, likewise. -/
theorem havocsFromPost_of_footprints {Kb Kh Ke : Keys} (hb : ∀ x s, DependsOn Kb (body x s))
    (hh : ∀ x, DependsOn Kh (havoc x)) (he : ∀ x e, DependsOn Ke (exitHavoc x e))
    (hbh : ∀ c s, Kb c s → Kh c s → False) (hbe : ∀ c s, Kb c s → Ke c s → False)
    (hhe : ∀ c s, Kh c s → Ke c s → False)
    (hsurj : ∀ x s t (I : FPInterp), inv x s → ∃ v : Oracle, v.fp = I ∧
      (havoc x).run' v t = .ok (s, t))
    (hsurjE : ∀ x s0 e t (I : FPInterp), hasPost e = true → post x s0 e →
      ∃ v : Oracle, v.fp = I ∧ (exitHavoc x e).run' v t = .ok (e, t)) :
    HavocsFromPost inv havoc hasPost post exitHavoc body ((Kb.union Kh).union Ke) := by
  intro x s0 w base t s hfp hs
  obtain ⟨vh, hvhf, hvh⟩ := hsurj x s t base.fp hs
  -- The view of the exit havoc: `w`'s exit, if it has a postcondition that holds.
  have hve : ∃ ve : Oracle, ve.fp = base.fp ∧ ∀ e t', (body x s).run' w t = .ok (.exit e, t') →
      hasPost e = true → post x s0 e → (exitHavoc x e).run' ve t' = .ok (e, t') := by
    cases hw : (body x s).run' w t with
    | error _ => exact ⟨base, rfl, fun _ _ h => nomatch h⟩
    | ok p =>
      obtain ⟨a, t'⟩ := p
      cases a with
      | next _ => exact ⟨base, rfl, fun _ _ h => nomatch h⟩
      | exit e =>
        by_cases hp : hasPost e = true ∧ post x s0 e
        · obtain ⟨ve, hvef, hve⟩ := hsurjE x s0 e t' base.fp hp.1 hp.2
          refine ⟨ve, hvef, fun e₁ t₁ h => ?_⟩
          cases h
          exact fun _ _ => hve
        · exact ⟨base, rfl, fun e₁ t₁ h h1 h2 => by cases h; exact absurd ⟨h1, h2⟩ hp⟩
  obtain ⟨ve, hvef, hve⟩ := hve
  refine ⟨Oracle.override Ke ve (Oracle.override Kh vh (Oracle.override Kb w base)), ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, fun c st hc => ?_⟩
    have h1 : ¬ Kb c st := fun h => hc (Or.inl (Or.inl h))
    have h2 : ¬ Kh c st := fun h => hc (Or.inl (Or.inr h))
    have h3 : ¬ Ke c st := fun h => hc (Or.inr h)
    rw [(Oracle.override_of_not_mem h3 _ _).1, (Oracle.override_of_not_mem h3 _ _).2.1,
        (Oracle.override_of_not_mem h3 _ _).2.2,
      (Oracle.override_of_not_mem h2 _ _).1, (Oracle.override_of_not_mem h2 _ _).2.1,
      (Oracle.override_of_not_mem h2 _ _).2.2]
    exact Oracle.override_of_not_mem h1 _ _
  · rw [← hvh]
    apply hh x
    refine ⟨hvhf.symm, fun c st hc => ?_⟩
    have hk := Classical.not_not.mp hc
    have h3 : ¬ Ke c st := fun h => hhe c st hk h
    rw [(Oracle.override_of_not_mem h3 _ _).1, (Oracle.override_of_not_mem h3 _ _).2.1,
        (Oracle.override_of_not_mem h3 _ _).2.2]
    exact Oracle.override_of_mem hk _ _
  · intro s₁ t₁
    apply hb x s₁
    refine ⟨hfp.symm, fun c st hc => ?_⟩
    have hk := Classical.not_not.mp hc
    have h2 : ¬ Kh c st := fun h => hbh c st hk h
    have h3 : ¬ Ke c st := fun h => hbe c st hk h
    rw [(Oracle.override_of_not_mem h3 _ _).1, (Oracle.override_of_not_mem h3 _ _).2.1,
        (Oracle.override_of_not_mem h3 _ _).2.2,
      (Oracle.override_of_not_mem h2 _ _).1, (Oracle.override_of_not_mem h2 _ _).2.1,
      (Oracle.override_of_not_mem h2 _ _).2.2]
    exact Oracle.override_of_mem hk _ _
  · intro e t' hw hp hq
    rw [← hve e t' hw hp hq]
    apply he x e
    exact ⟨hvef.symm, fun c st hc => Oracle.override_of_mem (Classical.not_not.mp hc) _ _⟩

omit [∀ x s, Decidable (inv x s)] in
/-- The havoc hypothesis from footprints: the body reads only `Kb`, the
havoc only `Kh`, the two are disjoint, and the havoc reaches every state
with the invariant on some view with any given interpretation of the
`sea.fp` ops. -/
theorem havocsFrom_of_footprints {Kb Kh : Keys} (hb : ∀ x s, DependsOn Kb (body x s))
    (hh : ∀ x, DependsOn Kh (havoc x)) (hdisj : ∀ c s, Kb c s → Kh c s → False)
    (hsurj : ∀ x s t (I : FPInterp), inv x s → ∃ v : Oracle, v.fp = I ∧
      (havoc x).run' v t = .ok (s, t)) :
    HavocsFrom inv havoc body (Kb.union Kh) := by
  intro x w base t s hfp hs
  obtain ⟨vh, hvhf, hvh⟩ := hsurj x s t base.fp hs
  refine ⟨Oracle.override Kh vh (Oracle.override Kb w base), ?_, ?_, ?_⟩
  · refine ⟨rfl, fun c st hc => ?_⟩
    have h1 : ¬ Kb c st := fun h => hc (Or.inl h)
    have h2 : ¬ Kh c st := fun h => hc (Or.inr h)
    rw [(Oracle.override_of_not_mem h2 _ _).1, (Oracle.override_of_not_mem h2 _ _).2.1,
        (Oracle.override_of_not_mem h2 _ _).2.2]
    exact Oracle.override_of_not_mem h1 _ _
  · rw [← hvh]
    apply hh x
    exact ⟨hvhf.symm, fun c st hc => Oracle.override_of_mem (Classical.not_not.mp hc) _ _⟩
  · intro s₁ t₁
    apply hb x s₁
    refine ⟨hfp.symm, fun c st hc => ?_⟩
    have hk := Classical.not_not.mp hc
    have h2 : ¬ Kh c st := fun h => hdisj c st hk h
    rw [(Oracle.override_of_not_mem h2 _ _).1, (Oracle.override_of_not_mem h2 _ _).2.1,
        (Oracle.override_of_not_mem h2 _ _).2.2]
    exact Oracle.override_of_mem hk _ _

/-- The core simulation, for the loop from iteration `n` in a state with the
invariant: one summarized iteration on a view that agrees with `o.shift
[.summary]` off `K` covers the loop's outcome. It relates the loop to
its summary, so it does its own induction on the fuel. The loop rule
`Sea.Holds.loopFrom` fits only with an invariant that carries "or the
summary already fails", which makes the proof longer. -/
theorem summaryIterPost_covers {K : Keys} (hkeep : ∀ x s, KeepsTable (body x s))
    (hhav : HavocsFromPost inv havoc hasPost post exitHavoc body K) (x : X) (s0 : S)
    (o : Oracle) :
    ∀ (fuel n : Nat) (s : S) (t : ObjTable) (r : Except Outcome (E × ObjTable)),
      inv x s → (loopFrom body x fuel n s).run' o t = r → NotBlocked r →
      ∃ v, v.AgreeOff K (o.shift [.summary]) ∧
        Covers r ((summaryIterPost inv siteStep siteExit havoc hasPost post exitHavoc body x
          s0).run' v t) := by
  intro fuel
  induction fuel with
  | zero => intro n s t r _ h hr; exact absurd h.symm hr
  | succ fuel ih =>
    intro n s t r hs h hr
    obtain ⟨v, hag, hv, hb, he⟩ := hhav x s0 (o.shift [.iter n]) (o.shift [.summary]) t s rfl hs
    rw [run'_loopFrom_succ] at h
    have hit := run'_summaryIterPost_of_havoc (siteStep := siteStep) (siteExit := siteExit)
      (body := body) (hasPost := hasPost)
      (post := post) (exitHavoc := exitHavoc) (s0 := s0) hv hs
    rw [hb] at hit
    cases heq : (body x s).run' (o.shift [.iter n]) t with
    | error e =>
      rw [heq] at h hit
      exact ⟨v, hag, Or.inl (hit.trans h)⟩
    | ok p =>
      obtain ⟨a, t'⟩ := p
      rw [heq] at h hit
      cases a with
      | exit e =>
        subst h
        exact ⟨v, hag, hit ▸ summaryExit_covers (he e t' heq)⟩
      | next s' =>
        have ht : t' = t := hkeep x s _ t _ t' heq
        subst ht
        by_cases hs' : inv x s'
        · exact ih (n + 1) s' t' r hs' h hr
        · refine ⟨v, hag, Or.inr ⟨.failed siteStep, ?_, by simp⟩⟩
          simp only [hs', ↓reduceIte] at hit
          exact hit

/-- **Soundness of the summary with exit postconditions, as a
refinement.** Every run of the loop on oracle `o` that ends in an exit or
a violation is covered by a run of the summary on an oracle that differs
from `o` only on the keys `K` under `[.summary]`: it reaches the same
outcome (object table included), or a violation, possibly one of its own
asserts of the invariant or of a postcondition. `K` holds the keys the
havoc, the exit havoc and the body read
(`havocsFromPost_of_footprints`). The Step and Exit obligations are not
hypotheses: where one fails, the summary's assert fails. -/
theorem summaryPost_refines {K : Keys} (hkeep : ∀ x s, KeepsTable (body x s))
    (hhav : HavocsFromPost inv havoc hasPost post exitHavoc body K) (fuel : Nat) (x : X)
    (s0 : S) :
    Refines (K.under [.summary]) (loop fuel body x s0)
      (summaryPost inv siteInit siteStep siteExit havoc hasPost post exitHavoc body x s0) := by
  intro o t r h hr
  by_cases h0 : inv x s0
  · obtain ⟨v, hag, hc⟩ :=
      summaryIterPost_covers (siteStep := siteStep) (siteExit := siteExit) hkeep hhav x s0 o fuel
        0 s0 t r h0 h hr
    refine ⟨o.graftAt [.summary] v, Oracle.agreeOff_graftAt hag, ?_⟩
    simp only [summaryPost, run'_bind, run'_check, h0, decide_true, ↓reduceIte, run'_atCtx,
      Oracle.shift_graftAt]
    exact hc
  · refine ⟨o, .refl _ _, Or.inr ⟨.failed siteInit, ?_, by simp⟩⟩
    simp only [summaryPost, run'_bind, run'_check, h0, decide_false]
    rfl

/-- The summary with exit postconditions reads only the keys `K` under
`[.summary]` when the body, the havoc and the exit havoc read only keys
of `K`. -/
theorem summaryPost_dependsOn {K : Keys} (hb : ∀ x s, DependsOn K (body x s))
    (hh : ∀ x, DependsOn K (havoc x)) (he : ∀ x e, DependsOn K (exitHavoc x e)) (x : X)
    (s0 : S) :
    DependsOn (K.under [.summary])
      (summaryPost inv siteInit siteStep siteExit havoc hasPost post exitHavoc body x s0) := by
  refine Ignores.bind (Ignores.check _ _ _) fun _ =>
    Ignores.atCtx (E := fun c s => ¬ K c s) [.summary] ?_ ?_
  · refine Ignores.bind (hh x) fun s => Ignores.bind (Ignores.assume _ _) fun _ =>
      Ignores.bind (hb x s) fun st => ?_
    cases st with
    | next s' =>
      exact Ignores.bind (Ignores.check _ _ _) fun _ => Ignores.of_run (fun _ _ _ => rfl) _
    | exit e =>
      unfold summaryExit
      exact Ignores.ite (Ignores.bind (Ignores.check _ _ _) fun _ => Ignores.bind (he x e)
        fun _ => Ignores.bind (Ignores.assume _ _) fun _ => Ignores.pure _ _) (Ignores.pure e _)
  · intro c st h hk
    exact h ⟨c, rfl, hk⟩

/-- **The loop is safe if its summary with exit postconditions is.** -/
theorem loopSafe_of_summaryPost {K : Keys} (hkeep : ∀ x s, KeepsTable (body x s))
    (hhav : HavocsFromPost inv havoc hasPost post exitHavoc body K) (x : X) (s0 : S)
    (hsafe : Sea.Safe
      (summaryPost inv siteInit siteStep siteExit havoc hasPost post exitHavoc body x s0)) :
    LoopSafe body x s0 :=
  fun fuel => (summaryPost_refines hkeep hhav fuel x s0).safe hsafe

/-! ### Without exit postconditions

The theorems for `Sea.summary`, from those for `Sea.summaryPost` with no
exit having a postcondition. -/

variable (inv site havoc body) in
theorem run'_summaryIter_of_havoc {x : X} {v : Oracle} {t : ObjTable} {s : S}
    (hh : (havoc x).run' v t = .ok (s, t)) (hs : inv x s) :
    (summaryIter inv site havoc body x).run' v t =
      match (body x s).run' v t with
      | .ok (.next s', _) => if inv x s' then .error .blocked else .error (.failed site)
      | .ok (.exit e, t') => .ok (e, t')
      | .error e => .error e := by
  rw [summaryIter_eq_summaryIterPost (post := fun _ _ (_ : E) => True)
    (exitHavoc := fun _ e => pure e) (s0 := s), run'_summaryIterPost_of_havoc hh hs]
  rfl

/-- The core simulation, for the loop from iteration `n` in a state with
the invariant: one summarized iteration on a view that agrees with
`o.shift [.summary]` off `K` covers the loop's outcome. -/
theorem summaryIter_covers {K : Keys} (hkeep : ∀ x s, KeepsTable (body x s))
    (hhav : HavocsFrom inv havoc body K) (x : X) (o : Oracle) :
    ∀ (fuel n : Nat) (s : S) (t : ObjTable) (r : Except Outcome (E × ObjTable)),
      inv x s → (loopFrom body x fuel n s).run' o t = r → NotBlocked r →
      ∃ v, v.AgreeOff K (o.shift [.summary]) ∧
        Covers r ((summaryIter inv site havoc body x).run' v t) := by
  intro fuel n s t r hs h hr
  rw [summaryIter_eq_summaryIterPost (post := fun _ _ (_ : E) => True)
    (exitHavoc := fun _ e => pure e) (s0 := s)]
  exact summaryIterPost_covers hkeep (HavocsFrom.toPost hhav) x s o fuel n s t r hs h hr

/-- **Soundness of the summary, as a refinement.** Every run of the loop
on oracle `o` that ends in an exit or a violation is covered by a run of
the summary on an oracle that differs from `o` only on the keys `K` under
`[.summary]`: it reaches the same outcome (object table included), or a
violation, possibly one of its own invariant asserts. `K` holds the keys
the havoc and the body read (`havocsFrom_of_footprints`). -/
theorem summary_refines {K : Keys} (hkeep : ∀ x s, KeepsTable (body x s))
    (hhav : HavocsFrom inv havoc body K) (fuel : Nat) (x : X) (s0 : S) :
    Refines (K.under [.summary]) (loop fuel body x s0) (summary inv site havoc body x s0) := by
  rw [summary_eq_summaryPost (post := fun _ _ (_ : E) => True) (exitHavoc := fun _ e => pure e)]
  exact summaryPost_refines hkeep (HavocsFrom.toPost hhav) fuel x s0

/-- The summary reads only the keys `K` under `[.summary]` when the body
and the havoc read only keys of `K`. -/
theorem summary_dependsOn {K : Keys} (hb : ∀ x s, DependsOn K (body x s))
    (hh : ∀ x, DependsOn K (havoc x)) (x : X) (s0 : S) :
    DependsOn (K.under [.summary]) (summary inv site havoc body x s0) := by
  rw [summary_eq_summaryPost (post := fun _ _ (_ : E) => True) (exitHavoc := fun _ e => pure e)]
  exact summaryPost_dependsOn hb hh (fun _ e => Ignores.pure e _) x s0

/-- **The loop is safe if its summary is.** -/
theorem loopSafe_of_summary {K : Keys} (hkeep : ∀ x s, KeepsTable (body x s))
    (hhav : HavocsFrom inv havoc body K) (x : X) (s0 : S)
    (hsafe : Sea.Safe (summary inv site havoc body x s0)) : LoopSafe body x s0 :=
  fun fuel => (summary_refines hkeep hhav fuel x s0).safe hsafe

end Sea

end SeaBed
