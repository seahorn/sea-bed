-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Monad

/-!
# Pure loops and their summaries

This module gives the meaning of sea-mlir's planned `sea.loop` op in the
shallow embedding, and proves that a loop summary with an invariant is
sound. The op is described in sea-mlir's design note PureLoops.md
(section 1, "Semantics", and "Formal semantics and summaries"); sea-mlir
has not implemented it yet, and the deep embedding does not parse it.

## The loop

A `sea.loop` has a state `S` (the `iter` operands: integers, pointers,
memories), read-only inputs `X` (the `ins` operands) and exits. Its body
is a function `body : X → S → Sea (LoopStep S E)`: one iteration ends with
`next s'` (`sea.loop.next`) or leaves with `exit e` (`sea.loop.exit j v`;
`E` holds the exit index `j` and its values `v`, for example as a sum
type). The body may assert, assume and read nondet values; it creates no
objects (see "The object table" below).

Iteration `n` runs under `Sea.atCtx [.iter n]`: the body sees the oracle
shifted by the context entry `iter n`, so every site it reads is read at
the loop's context followed by `iter n`, and a loop nested in the body
extends the context once more. This is sea-run's `runCtx` and sea-unroll's
copy naming (PureLoops.md, section 4). A context is relative: a loop at
the top of a program has context `[]`, and the body of a loop at context
`c` runs at `c ++ [.iter n]` because it runs on an oracle already shifted
by `c`.

`Sea.loopFrom body x fuel n s` is the loop L_fuel of the design note: at
most `fuel` iterations, from iteration `n` in state `s`. A run that needs
more iterations is cut and ends as `blocked`, the cut of an unrolled
program. `blocked` is benign, and partial correctness is what safety
means, so the loop is safe when `Sea.loop fuel` is safe for every fuel
(`Sea.LoopSafe`). Its other outcomes do not depend on the fuel once it is
large enough (`Sea.loopFrom_fuel_mono`), and they are the outcomes of the
least fixpoint of section 1 of the design note (`Sea.LoopReaches`).
`stuck` keeps its meaning (a run that sea-run cannot reach); running out
of fuel is not `stuck`.

## The context-relative oracle

The body is arbitrary Lean code in `Sea`, so it could in principle read
any key of the oracle. It cannot: `Sea.atCtx d x` runs `x` on
`o.shift d`, and no operation of `Sea` recovers `o` from it. A body
therefore reads only keys under its iteration's context, by construction
and without a hypothesis. This is what lets one iteration at the context
`[.summary]` stand for every iteration `[.iter n]`.

## The summary

Given an invariant `inv : X → S → Prop` (pure: it cannot fail) and a
havoc `havoc : Sea S` of the state, `Sea.summary` is the summarized
program of the design note:

    assert inv x s0
    under [.summary]:  s := havoc;  assume inv x s
                       one iteration of the body:
                         next s'  -> assert inv x s'; block
                         exit e   -> continue with e

The asserts carry the label `site`. `Post_j` contracts are not modelled:
an exit continues with the value the summarized iteration computes.

Two hypotheses tie the havoc and the body to the theorem:

* `Sea.KeepsTable` for the body: an iteration that does not fail returns
  the object table it started with. This is the design note's first-slice
  rule (no `sea.alloca`, `sea.malloc` or `sea.ptr.nondet` in the body),
  the frame the theorem needs.
* `Sea.Havocs havoc body`: for every oracle view and state `s` there is a
  view on which `havoc` returns `s`, and on which the body runs exactly as
  on the first. In sea-mlir the havoc reads at sites of its own (D6), which
  the body does not read; here that is what the hypothesis asks.

## The theorem

`Sea.summary_simulates`: every run of `Sea.loop fuel body x s0` on oracle
`o` that ends in an exit or a violation (any outcome but `blocked`) has a
counterpart run of the summary on an oracle `o.graft .summary v`, which
agrees with `o` on every key outside the `[.summary]` subtree. The view
`v` under `[.summary]` runs the body as `o` shifted by `[.iter n]` for
some iteration `n`. The counterpart reaches the same outcome (object
table included), or fails one of the summary's own invariant asserts.
With the invariant's initiation and consecution as hypotheses, it reaches
the same outcome (`Sea.summary_simulates_of_inductive`).

Safety follows: `Sea.loopSafe_of_summary` for the loop alone and
`Sea.safe_of_summary_in` for a program `pre; loop; post` whose other parts
do not read under `[.summary]`. The proofs use only the standard axioms.
-/

namespace SeaBed

/-! ## The oracle under a context -/

/-- The oracle that reads `v` under the context entry `e` and `o`
everywhere else: key `(e :: c, site)` is key `(c, site)` of `v`. -/
def Oracle.graft (o : Oracle) (e : CtxEntry) (v : Oracle) : Oracle where
  scalarAt c := match c with
    | e' :: c' => if e' = e then v.scalarAt c' else o.scalarAt (e' :: c')
    | [] => o.scalarAt []
  cellAt c := match c with
    | e' :: c' => if e' = e then v.cellAt c' else o.cellAt (e' :: c')
    | [] => o.cellAt []

@[simp] theorem Oracle.graft_shift_self (e : CtxEntry) (v o : Oracle) :
    (o.graft e v).shift [e] = v := by
  simp [Oracle.graft, Oracle.shift]

theorem Oracle.graft_shift_ne {e e' : CtxEntry} (h : e' ≠ e) (v o : Oracle) :
    (o.graft e v).shift [e'] = o.shift [e'] := by
  simp [Oracle.graft, Oracle.shift, h]

/-- `o'` agrees with `o` on every key whose context does not start with
`e`. -/
def Oracle.AgreeOff (e : CtxEntry) (o' o : Oracle) : Prop :=
  ∀ c, c.head? ≠ some e → o'.scalarAt c = o.scalarAt c ∧ o'.cellAt c = o.cellAt c

theorem Oracle.agreeOff_graft (e : CtxEntry) (v o : Oracle) : (o.graft e v).AgreeOff e o := by
  intro c hc
  cases c with
  | nil => exact ⟨rfl, rfl⟩
  | cons e' c =>
    have : e' ≠ e := fun h => hc (by simp [h])
    simp [Oracle.graft, this]

/-- `o` with the scalar of site `site` and width `w` at context `[]` set to
`val`. A havoc by `Sea.nondet w site` can be steered with it. -/
def Oracle.setScalar (o : Oracle) (site w : Nat) (val : BitVec w) : Oracle where
  scalarAt c s w' := if h : c = [] ∧ s = site ∧ w' = w then h.2.2 ▸ val else o.scalarAt c s w'
  cellAt := o.cellAt

@[simp] theorem Oracle.scalar_setScalar (o : Oracle) (site w : Nat) (val : BitVec w) :
    (o.setScalar site w val).scalar site w = val := by
  simp [Oracle.setScalar, Oracle.scalar]

/-! ## Runs -/

namespace Sea

open Std.WP Lean.Order

theorem run'_bind (x : Sea α) (f : α → Sea β) (o : Oracle) (t : ObjTable) :
    (x >>= f).run' o t =
      match x.run' o t with
      | .ok (a, t') => (f a).run' o t'
      | .error e => .error e := by
  simp only [Sea.run', bind, ReaderT.bind, ReaderT.run, StateT.bind, StateT.run]
  cases x o t <;> rfl

@[simp] theorem run'_pure (a : α) (o : Oracle) (t : ObjTable) :
    (pure a : Sea α).run' o t = .ok (a, t) := rfl

@[simp] theorem run'_check (site : Nat) (c : Bool) (o : Oracle) (t : ObjTable) :
    (Sea.check site c).run' o t = if c then .ok ((), t) else .error (.failed site) := rfl

@[simp] theorem run'_assume (c : Bool) (o : Oracle) (t : ObjTable) :
    (Sea.assume c).run' o t = if c then .ok ((), t) else .error .blocked := rfl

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

/-- An end of a run that is not `blocked`: an exit or a violation. These
are the outcomes the summary theorem carries over. -/
def NotBlocked (r : Except Outcome (α × ObjTable)) : Prop := r ≠ .error .blocked

/-! ## The loop -/

/-- Run `x` with the oracle shifted by the context `d`: every site `x`
reads is read at `d ++ c`, where `c` is the context `x` itself would
read at. The loop runs its iterations under it. -/
def atCtx (d : Ctx) (x : Sea α) : Sea α := fun o => x (o.shift d)

@[simp] theorem run'_atCtx (d : Ctx) (x : Sea α) (o : Oracle) (t : ObjTable) :
    (atCtx d x).run' o t = x.run' (o.shift d) t := rfl

end Sea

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

/-- The loop, unbounded, reaches `r` on oracle `o` from table `t`: some
fuel does. For an `r` that is not `blocked` this is the least fixpoint of
the design note: a fuel that reaches `r` is enough, and every larger fuel
reaches the same `r` (`loopFrom_fuel_mono`). -/
def LoopReaches (body : X → S → Sea (LoopStep S E)) (x : X) (s0 : S) (o : Oracle)
    (t : ObjTable) (r : Except Outcome (E × ObjTable)) : Prop :=
  ∃ fuel, (loop fuel body x s0).run' o t = r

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

/-- More fuel does not change an outcome other than `blocked`. -/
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

/-! ## The summary -/

/-- The body's iteration does not change the object table: it creates no
objects. -/
def KeepsTable (x : Sea α) : Prop :=
  ∀ o t a t', x.run' o t = .ok (a, t') → t' = t

/-- `havoc` can produce any state without changing what the body sees: for
every oracle view `v` and state `s` there is a view `v'` on which `havoc`
returns `s` (and keeps the table), and on which every run of the body is
the run on `v`. -/
def Havocs (havoc : Sea S) (body : X → S → Sea (LoopStep S E)) : Prop :=
  ∀ (v : Oracle) (t : ObjTable) (s : S), ∃ v', havoc.run' v' t = .ok (s, t) ∧
    ∀ x s₁ t₁, (body x s₁).run' v' t₁ = (body x s₁).run' v t₁

variable (inv : X → S → Prop) [∀ x s, Decidable (inv x s)] (site : Nat) (havoc : Sea S)
  (body : X → S → Sea (LoopStep S E))

/-- The summarized iteration, read at the context `[.summary]`: havoc the
state, assume the invariant, run the body once; on `next` assert the
invariant and block, on `exit` continue. -/
def summaryIter (x : X) : Sea E := do
  let s ← havoc
  Sea.assume (decide (inv x s))
  match ← body x s with
  | .next s' =>
    Sea.check site (decide (inv x s'))
    fun _ _ => .error .blocked
  | .exit e => pure e

/-- The loop replaced by its summary: assert the invariant on the initial
state, then one summarized iteration under `[.summary]`. -/
def summary (x : X) (s0 : S) : Sea E := do
  Sea.check site (decide (inv x s0))
  atCtx [.summary] (summaryIter inv site havoc body x)

theorem run'_summaryIter_of_havoc {x : X} {v : Oracle} {t : ObjTable} {s : S}
    (hh : havoc.run' v t = .ok (s, t)) (hs : inv x s) :
    (summaryIter inv site havoc body x).run' v t =
      match (body x s).run' v t with
      | .ok (.next s', _) => if inv x s' then .error .blocked else .error (.failed site)
      | .ok (.exit e, t') => .ok (e, t')
      | .error e => .error e := by
  simp only [summaryIter, run'_bind, hh, run'_assume, hs, decide_true, ↓reduceIte]
  cases (body x s).run' v t with
  | error e => rfl
  | ok p =>
    obtain ⟨a, t'⟩ := p
    cases a with
    | exit e => rfl
    | next s' =>
      simp only [run'_bind, run'_check]
      by_cases h' : inv x s' <;> simp [h'] <;> rfl

/-- A step of the body that breaks the invariant: from a state with the
invariant, on some oracle view and table, the body goes to a state
without it. -/
def StepBreaks (x : X) : Prop :=
  ∃ v t s s', inv x s ∧ (body x s).run' v t = .ok (.next s', t) ∧ ¬ inv x s'

variable {inv site havoc body}

/-- The core simulation, for the loop from iteration `n` in a state with
the invariant: one summarized iteration on a suitable view reaches the
loop's outcome, or the invariant is broken by a step and the summarized
iteration fails its assert. -/
theorem summaryIter_simulates (hkeep : ∀ x s, KeepsTable (body x s))
    (hhav : Havocs havoc body) (x : X) (o : Oracle) :
    ∀ (fuel n : Nat) (s : S) (t : ObjTable) (r : Except Outcome (E × ObjTable)),
      inv x s → (loopFrom body x fuel n s).run' o t = r → NotBlocked r →
      ∃ m v, (∀ x' s₁ t₁, (body x' s₁).run' v t₁ = (body x' s₁).run' (o.shift [.iter m]) t₁) ∧
        ((summaryIter inv site havoc body x).run' v t = r ∨
          ((summaryIter inv site havoc body x).run' v t = .error (.failed site) ∧
            StepBreaks inv body x)) := by
  intro fuel
  induction fuel with
  | zero => intro n s t r _ h hr; exact absurd h.symm hr
  | succ fuel ih =>
    intro n s t r hs h hr
    obtain ⟨v, hv, hb⟩ := hhav (o.shift [.iter n]) t s
    rw [run'_loopFrom_succ] at h
    have hit := run'_summaryIter_of_havoc inv site havoc body hv hs
    rw [hb] at hit
    split at h <;> rename_i heq <;> rw [heq] at hit
    · rename_i s' t'
      have ht : t' = t := hkeep x s _ t _ t' heq
      subst ht
      by_cases hs' : inv x s'
      · exact ih (n + 1) s' t' r hs' h hr
      · refine ⟨n, v, hb, Or.inr ⟨?_, ?_⟩⟩
        · simp only [hs', ↓reduceIte] at hit; exact hit
        · exact ⟨o.shift [.iter n], t', s, s', hs, heq, hs'⟩
    · rename_i e t'
      exact ⟨n, v, hb, Or.inl (hit.trans h)⟩
    · exact ⟨n, v, hb, Or.inl (hit.trans h)⟩

/-- **Soundness of the summary, as a simulation.** Every run of the loop
on oracle `o` that ends in an exit or a violation has a run of the summary
on `o.graft .summary v`: the oracle that agrees with `o` outside the
`[.summary]` subtree and reads under it a view `v` on which the body runs
as on iteration `n`'s view `o.shift [.iter n]`. That run reaches the same
outcome, or fails one of the summary's invariant asserts (`.failed
site`). -/
theorem summary_simulates (hkeep : ∀ x s, KeepsTable (body x s))
    (hhav : Havocs havoc body) (x : X) (s0 : S) (fuel : Nat) (o : Oracle) (t : ObjTable)
    (r : Except Outcome (E × ObjTable)) (h : (loop fuel body x s0).run' o t = r)
    (hr : NotBlocked r) :
    ∃ n v, (∀ x' s₁ t₁, (body x' s₁).run' v t₁ = (body x' s₁).run' (o.shift [.iter n]) t₁) ∧
      ((summary inv site havoc body x s0).run' (o.graft .summary v) t = r ∨
        ((summary inv site havoc body x s0).run' (o.graft .summary v) t =
            .error (.failed site) ∧
          (¬ inv x s0 ∨ StepBreaks inv body x))) := by
  by_cases h0 : inv x s0
  · obtain ⟨n, v, hb, hsim⟩ := summaryIter_simulates hkeep hhav x o fuel 0 s0 t r h0 h hr
    refine ⟨n, v, hb, ?_⟩
    simp only [summary, run'_bind, run'_check, h0, decide_true, ↓reduceIte, run'_atCtx,
      Oracle.graft_shift_self]
    rcases hsim with hsim | ⟨hsim, hbr⟩
    · exact Or.inl hsim
    · exact Or.inr ⟨hsim, Or.inr hbr⟩
  · obtain ⟨v, -, hb⟩ := hhav (o.shift [.iter 0]) t s0
    refine ⟨0, v, hb, Or.inr ⟨?_, Or.inl h0⟩⟩
    simp only [summary, run'_bind, run'_check, h0, decide_false]
    rfl

/-- With the invariant's initiation and consecution (over every oracle
view and table), the summary reaches exactly the loop's outcome. -/
theorem summary_simulates_of_inductive (hkeep : ∀ x s, KeepsTable (body x s))
    (hhav : Havocs havoc body) (x : X) (s0 : S) (hinit : inv x s0)
    (hstep : ¬ StepBreaks inv body x) (fuel : Nat) (o : Oracle) (t : ObjTable)
    (r : Except Outcome (E × ObjTable)) (h : (loop fuel body x s0).run' o t = r)
    (hr : NotBlocked r) :
    ∃ v, (o.graft .summary v).AgreeOff .summary o ∧
      (summary inv site havoc body x s0).run' (o.graft .summary v) t = r := by
  obtain ⟨_, v, _, hsim⟩ := summary_simulates (inv := inv) (site := site) hkeep hhav x s0 fuel o t r h hr
  refine ⟨v, Oracle.agreeOff_graft _ _ _, ?_⟩
  rcases hsim with hsim | ⟨_, hbad | hbad⟩
  · exact hsim
  · exact absurd hinit hbad
  · exact absurd hbad hstep

/-- **The loop is safe if its summary is.** -/
theorem loopSafe_of_summary (hkeep : ∀ x s, KeepsTable (body x s))
    (hhav : Havocs havoc body) (x : X) (s0 : S)
    (hsafe : Sea.Safe (summary inv site havoc body x s0)) : LoopSafe body x s0 := by
  intro fuel
  rw [safe_iff_run]
  intro o t e he
  rw [safe_iff_run] at hsafe
  refine Classical.byContradiction fun hne => ?_
  have hr : NotBlocked (.error e : Except Outcome (E × ObjTable)) := by
    intro h; cases h; exact hne rfl
  obtain ⟨_, v, _, hsim⟩ := summary_simulates (inv := inv) (site := site) hkeep hhav x s0 fuel o t _ he hr
  rcases hsim with hsim | ⟨hsim, _⟩
  · exact hne (hsafe _ _ _ hsim)
  · cases hsafe _ _ _ hsim

/-- `p` does not read under `[.summary]`: oracles that agree outside it
give the same run. -/
def IgnoresSummary (p : Sea α) : Prop :=
  ∀ o' o t, o'.AgreeOff .summary o → p.run' o' t = p.run' o t

/-- **A program is safe if it is safe with its loop summarized**, when the
parts before and after the loop do not read under `[.summary]`. The inputs
and the initial state of the loop, and the code after it, may depend on
what the code before it computed. -/
theorem safe_of_summary_in {A B : Type} (pre : Sea A) (post : A → E → Sea B)
    (xs : A → X) (s0 : A → S) (hkeep : ∀ x s, KeepsTable (body x s))
    (hhav : Havocs havoc body) (hpre : IgnoresSummary pre)
    (hpost : ∀ a e, IgnoresSummary (post a e))
    (hsafe : Sea.Safe (do let a ← pre; let e ← summary inv site havoc body (xs a) (s0 a); post a e))
    (fuel : Nat) :
    Sea.Safe (do let a ← pre; let e ← loop fuel body (xs a) (s0 a); post a e) := by
  rw [safe_iff_run] at hsafe ⊢
  intro o t e he
  refine Classical.byContradiction fun hne => ?_
  simp only [run'_bind] at he hsafe
  split at he
  · rename_i a t1 hpre1
    split at he
    · rename_i ex t2 hloop
      have hr : NotBlocked (.ok (ex, t2) : Except Outcome (E × ObjTable)) := by
        intro h; cases h
      obtain ⟨_, v, _, hsim⟩ := summary_simulates (inv := inv) (site := site) hkeep hhav
        (xs a) (s0 a) fuel o t1 _ hloop hr
      have hag := Oracle.agreeOff_graft .summary v o
      have hs := hsafe (o.graft .summary v) t
      rw [hpre _ _ _ hag, hpre1] at hs
      rcases hsim with hsim | ⟨hsim, _⟩
      · simp only [hsim] at hs
        rw [hpost _ _ _ _ _ hag] at hs
        exact hne (hs e he)
      · simp only [hsim] at hs
        cases hs _ rfl
    · rename_i e' hloop
      cases he
      have hr : NotBlocked (.error e : Except Outcome (E × ObjTable)) := by
        intro h; cases h; exact hne rfl
      obtain ⟨_, v, _, hsim⟩ := summary_simulates (inv := inv) (site := site) hkeep hhav
        (xs a) (s0 a) fuel o t1 _ hloop hr
      have hag := Oracle.agreeOff_graft .summary v o
      have hs := hsafe (o.graft .summary v) t
      rw [hpre _ _ _ hag, hpre1] at hs
      rcases hsim with hsim | ⟨hsim, _⟩
      · simp only [hsim] at hs
        exact hne (hs e rfl)
      · simp only [hsim] at hs
        cases hs _ rfl
  · rename_i e' hpre1
    cases he
    have hs := hsafe o t
    rw [hpre1] at hs
    exact hne (hs e rfl)

end Sea

end SeaBed
