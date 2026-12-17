-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Loop

/-!
# Merging witness nondets

A **witness** is a nondet whose value is used only in assert conditions:
it reaches no store, no branch, no assume, no call, no other nondet and no
checked memory access. A program often has several witnesses of one width
`w`, for instance one per `sea.box.all` that a pass instantiates at a
chosen cell. This module proves that they may be merged into one: the
witnesses `x_0 .. x_{n-1}` are replaced by one nondet `c`, drawn at the
start, and each `x_k` by `f_k c`, where each `f_k` is onto (for
`BitVec w`, a bijection; the case of interest is `f_k c = c - off_k`).
The merged program fails an assert exactly when the original does.

## The model

A program is a list of steps (`Step`) over a state `St` of the caller's
choice, run from an initial state:

* `Step.act g`: any computation `g : St → Sea St`. It can do anything the
  monad does (nondets of other sites, assumes, asserts, memory, loops),
  but it does not see the witnesses: it is a function of the state only,
  and the theorems ask that it does not read the witnesses' oracle keys
  (`ActIgnores`).
* `Step.wassert k site φ`: the assert `sea.assert` with label `site` of
  the condition `φ s x`, where `s` is the state and `x` the vector of the
  witnesses' values. The hypothesis `OneWitness` asks that `φ s x`
  depends on `x k` only: each assert reads at most one witness. It is a
  hypothesis, not a consequence of the model, because the condition of
  the transformation's client is a separate check.

What a witness reaches is fixed by this shape. Its value enters only
through `φ`, which returns a `Bool` and cannot fail, block or change the
state. So a load in the cone of a witness must be a pure function inside
`φ`: a load of an unchecked memory (a shadow memory, a total memory
model) read from the state. A checked load in the cone is outside the
model, so a witness can never cause a `memError`. A memory-safety check
that a client makes explicit as an assert before an access is an assert
like any other, and counts towards `OneWitness`. An assert under a branch
whose condition does not read a witness is `φ s x = !b s || ψ s x`.

The original program `prog xsite steps s0` reads witness `k` from the
scalar site `xsite k` (at context `[]`), at every `wassert`. A nondet of
the shallow embedding only reads the oracle, so where it is drawn does
not matter (`Sea.nondet_comm` moves a draw); reading the site at each use
is the same as drawing it once at its own position (`Sea.nondet_dup`:
re-reading a site is one draw). The merged program `merged csite
f steps s0` draws `c` from site `csite` once, before every step, and
gives each `wassert` the vector `fun k => f k c`.

## The theorems

* `prog_run_merged` (merged to original): a run of the merged program on
  oracle `o` *is* a run of the original, on `o` with each witness site
  set to `f k c` (`Oracle.setScalars`). Every outcome is kept, the final
  state and table included. Needs: the acts ignore the witness keys,
  and the witness sites are distinct.
* `merged_run_prog` (original to merged): a run of the original on `o`
  is a run of the merged program on `mergeOracle`, or the merged run
  fails an earlier assert. `mergeOracle` is `o` with `csite` set to
  `g k v`, where `k` is the witness of the first failing assert of the
  original run (`failingWitness`), `v` its value and `g k` a right
  inverse of `f k`; without such an assert, `o`. Needs: the acts ignore
  `csite`, `OneWitness`, and `f k (g k v) = v`.
* `failsAt_merged_iff`: the merged program fails an assert from table
  `t` (`Sea.FailsAt`) iff the original does. The identity of the failing
  assert is not kept: the merged program may fail an assert that comes
  earlier than the original's first failure.
* `safe_merged_iff`, `refines_merged_prog`, `refines_prog_merged`: the
  same in terms of `Sea.Safe` and `Sea.Refines`. Every violation counts:
  an original run that ends in `memError`, `limit` or `stuck` (in an
  act) is matched by a merged run that ends in the same outcome or in a
  failed assert.

`oneNondet_run_twoNondets` and `twoNondets_run_oneNondet` are the
companion rule, which is exact and needs no condition on the uses: two
nondets on mutually exclusive paths (`if b then ..x.. else ..y..`) may be
one nondet drawn before the branch (`failsAt_oneNondet_iff`,
`safe_oneNondet_iff`).

Not covered: witnesses in loops (the sites are read at context `[]`),
merging witnesses of different widths, and an assert that reads two
merged witnesses, which can change the result (the tests give a
counterexample, and one for a witness that reaches an assume).
-/

namespace SeaBed

/-! ## Moving and sharing nondets -/

namespace Sea

/-- A nondet commutes with any computation: it only reads the oracle. So
the position of `sea.nondet` in a program does not change its runs. -/
theorem nondet_comm (x : Sea α) (w site : Nat) (k : α → BitVec w → Sea β) :
    (do let a ← x; let v ← nondet w site; k a v) =
      (do let v ← nondet w site; let a ← x; k a v) := by
  funext o t
  show (x >>= fun a => nondet w site >>= k a).run' o t =
    (nondet w site >>= fun v => x >>= fun a => k a v).run' o t
  simp only [run'_bind, run'_nondet]

/-- Reading the same site twice is one draw. -/
theorem nondet_dup (w site : Nat) (k : BitVec w → BitVec w → Sea β) :
    (do let v ← nondet w site; let v' ← nondet w site; k v v') =
      (do let v ← nondet w site; k v v) := by
  funext o t
  show (nondet w site >>= fun v => nondet w site >>= k v).run' o t =
    (nondet w site >>= fun v => k v v).run' o t
  simp only [run'_bind, run'_nondet]

/-- `p` fails an assert from table `t`: some oracle drives it to
`failed`. -/
def FailsAt (p : Sea α) (t : ObjTable) : Prop := ∃ o site, p.run' o t = .error (.failed site)

/-- `p` fails an assert from table `t` under the interpretations `A`: some
oracle whose interpretation satisfies `A` drives it to `failed`.
`FailsAt` lets the interpretation vary, so two programs that differ in a
`sea.fp` op can both fail (under different interpretations); a statement
for one interpretation `I` is `FailsAtUnder (· = I)`. -/
def FailsAtUnder (A : FPInterp → Prop) (p : Sea α) (t : ObjTable) : Prop :=
  ∃ o site, A o.fp ∧ p.run' o t = .error (.failed site)

theorem failsAt_iff_under {p : Sea α} {t : ObjTable} :
    FailsAt p t ↔ FailsAtUnder (fun _ => True) p t :=
  ⟨fun ⟨o, site, h⟩ => ⟨o, site, trivial, h⟩, fun ⟨o, site, _, h⟩ => ⟨o, site, h⟩⟩

end Sea

/-! ## Oracles with chosen scalars -/

theorem Oracle.setScalar_scalarAt (o : Oracle) (site w : Nat) (val : BitVec w) (c : Ctx)
    (s w' : Nat) (h : ¬ (c = [] ∧ s = site ∧ w' = w)) :
    (o.setScalar site w val).scalarAt c s w' = o.scalarAt c s w' := by
  simp [Oracle.setScalar, h]

theorem Oracle.scalar_setScalar_of_ne (o : Oracle) {site s : Nat} (w : Nat) (val : BitVec w)
    (h : s ≠ site) : (o.setScalar site w val).scalar s w = o.scalar s w :=
  Oracle.setScalar_scalarAt o site w val [] s w (fun h' => h h'.2.1)

/-- `o.setScalar site w v` differs from `o` only at the key of `site`. -/
theorem Oracle.agreeOff_setScalar (o : Oracle) (site w : Nat) (val : BitVec w) :
    (o.setScalar site w val).AgreeOff (Keys.site site) o := by
  refine ⟨rfl, fun c s hc => ?_⟩
  refine ⟨?_, rfl, rfl⟩
  funext w'
  exact Oracle.setScalar_scalarAt o site w val c s w' fun h => hc ⟨h.1, h.2.1⟩

/-- `o` with the scalar of width `w` of site `sites k` at context `[]` set
to `vals k`, for each `k`. Where two sites coincide, the first `k` wins. -/
def Oracle.setScalars (o : Oracle) (w : Nat) (sites : Fin n → Nat) (vals : Fin n → BitVec w) :
    Oracle where
  scalarAt c s w' :=
    if h : c = [] ∧ w' = w then
      match (List.finRange n).find? (fun k => sites k == s) with
      | some k => h.2 ▸ vals k
      | none => o.scalarAt c s w'
    else o.scalarAt c s w'
  cellAt := o.cellAt
  wcellAt := o.wcellAt
  fp := o.fp

theorem Oracle.scalar_setScalars (o : Oracle) (w : Nat) {sites : Fin n → Nat}
    (hinj : Function.Injective sites) (vals : Fin n → BitVec w) (k : Fin n) :
    (o.setScalars w sites vals).scalar (sites k) w = vals k := by
  have hf : (List.finRange n).find? (fun j => sites j == sites k) = some k := by
    cases hc : (List.finRange n).find? (fun j => sites j == sites k) with
    | none =>
      rw [List.find?_eq_none] at hc
      exact absurd (by simp) (hc k (List.mem_finRange k))
    | some j =>
      have := List.find?_some hc
      simp only [beq_iff_eq] at this
      rw [hinj this]
  simp [Oracle.scalar, Oracle.setScalars, hf]

/-- The sites `sites k` at context `[]`, as oracle keys. -/
def Keys.sites (sites : Fin n → Nat) : Keys := fun c s => c = [] ∧ ∃ k, sites k = s

theorem Oracle.agreeOff_setScalars (o : Oracle) (w : Nat) (sites : Fin n → Nat)
    (vals : Fin n → BitVec w) : (o.setScalars w sites vals).AgreeOff (Keys.sites sites) o := by
  refine ⟨rfl, fun c s hc => ?_⟩
  refine ⟨?_, rfl, rfl⟩
  funext w'
  simp only [Oracle.setScalars]
  split
  · rename_i h
    have hn : (List.finRange n).find? (fun k => sites k == s) = none := by
      rw [List.find?_eq_none]
      intro k _ hk
      exact hc ⟨h.1, k, by simpa using hk⟩
    rw [hn]
  · rfl

/-- Oracles that agree off `D₁` and off `D₂` in a chain agree off the union. -/
theorem Oracle.AgreeOff.trans_union {D₁ D₂ : Keys} {o₂ o₁ o : Oracle} (h₂ : o₂.AgreeOff D₂ o₁)
    (h₁ : o₁.AgreeOff D₁ o) : o₂.AgreeOff (D₁.union D₂) o := by
  refine ⟨h₂.1.trans h₁.1, fun c s hc => ?_⟩
  have a := h₂.2 c s (fun h => hc (Or.inr h))
  have b := h₁.2 c s (fun h => hc (Or.inl h))
  exact ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩

/-! ## Programs with witnesses -/

namespace WitnessMerge

open Sea

variable {St : Type} {w n : Nat}

/-- A step of a program with `n` witnesses of width `w` (module docstring).
`act g` does not see the witnesses; `wassert k site φ` asserts `φ s x` of
the state `s` and the witness values `x`, labelled `site`, and is meant
to read witness `k` only (`Step.OneWitness`). -/
inductive Step (St : Type) (w n : Nat) where
  | act (g : St → Sea St)
  | wassert (k : Fin n) (site : Nat) (φ : St → (Fin n → BitVec w) → Bool)

/-- Run a step, taking the witness values from `draw`. -/
def Step.run (draw : Sea (Fin n → BitVec w)) : Step St w n → St → Sea St
  | .act g, s => g s
  | .wassert _ site φ, s => do
    let x ← draw
    Sea.check site (φ s x)
    pure s

/-- Run the steps in order, taking the witness values from `draw`. -/
def runSteps (draw : Sea (Fin n → BitVec w)) : List (Step St w n) → St → Sea St
  | [], s => pure s
  | a :: as, s => do
    let s' ← a.run draw s
    runSteps draw as s'

/-- The values of the scalar nondets `sea.nondet [sites k] : iw`. -/
def nondets (w : Nat) (sites : Fin n → Nat) : Sea (Fin n → BitVec w) :=
  fun o t => .ok (fun k => o.scalar (sites k) w, t)

/-- The original program: witness `k` is the nondet of site `xsite k`. -/
def prog (xsite : Fin n → Nat) (steps : List (Step St w n)) (s0 : St) : Sea St :=
  runSteps (nondets w xsite) steps s0

/-- The merged program: one nondet `c` of site `csite`, drawn first, and
witness `k` is `f k c`. -/
def merged (csite : Nat) (f : Fin n → BitVec w → BitVec w) (steps : List (Step St w n))
    (s0 : St) : Sea St := do
  let c ← Sea.nondet w csite
  runSteps (pure fun k => f k c) steps s0

/-! ### Hypotheses -/

/-- The condition of an assert reads at most witness `k`: two witness
vectors that agree at `k` give the same condition. Acts read none. -/
def Step.OneWitness : Step St w n → Prop
  | .act _ => True
  | .wassert k _ φ => ∀ s x x', x k = x' k → φ s x = φ s x'

/-- An act does not read the oracle keys of `D` (`Sea.Ignores`), from any
state. A sea program discharges it for the sites of the witnesses and of
`c` when those sites belong to the witness ops only. -/
def Step.ActIgnores (D : Keys) : Step St w n → Prop
  | .act g => ∀ s, Ignores D (g s)
  | .wassert .. => True

/-! ### Runs from fixed witness values -/

/-- The witness of the first assert that fails in the run of `steps` from
`s` with witness values `x`, on oracle `o` and table `t`; `none` if the
run ends before any assert fails. -/
def failingWitness (x : Fin n → BitVec w) (o : Oracle) :
    List (Step St w n) → St → ObjTable → Option (Fin n)
  | [], _, _ => none
  | .act g :: as, s, t =>
    match (g s).run' o t with
    | .ok (s', t') => failingWitness x o as s' t'
    | .error _ => none
  | .wassert k _ φ :: as, s, t => if φ s x then failingWitness x o as s t else some k

/-- A draw that only reads the oracle can be replaced by its values. -/
theorem run'_runSteps_reader {draw : Sea (Fin n → BitVec w)} {val : Oracle → Fin n → BitVec w}
    (hdraw : ∀ o t, draw.run' o t = .ok (val o, t)) (steps : List (Step St w n)) (s : St)
    (o : Oracle) (t : ObjTable) :
    (runSteps draw steps s).run' o t = (runSteps (pure (val o)) steps s).run' o t := by
  induction steps generalizing s t with
  | nil => rfl
  | cons a as ih =>
    simp only [runSteps]
    rw [run'_bind, run'_bind]
    cases a with
    | act g =>
      simp only [Step.run]
      cases (g s).run' o t with
      | error e => rfl
      | ok p => exact ih p.1 p.2
    | wassert k site φ =>
      simp only [Step.run, run'_bind, hdraw, run'_pure, run'_check]
      cases φ s (val o)
      · rfl
      · exact ih s t

/-- With fixed witness values, the steps ignore what their acts ignore. -/
theorem runSteps_pure_ignores {D : Keys} (x : Fin n → BitVec w) (steps : List (Step St w n))
    (h : ∀ a ∈ steps, a.ActIgnores D) (s : St) : Ignores D (runSteps (pure x) steps s) := by
  induction steps generalizing s with
  | nil => exact Ignores.pure _ D
  | cons a as ih =>
    have has : ∀ b ∈ as, b.ActIgnores D := fun b hb => h b (List.mem_cons_of_mem a hb)
    refine Ignores.bind ?_ fun s' => ih has s'
    cases a with
    | act g => exact h _ List.mem_cons_self s
    | wassert k site φ =>
      exact Ignores.bind (Ignores.pure _ D) fun _ =>
        Ignores.bind (Ignores.check _ _ D) fun _ => Ignores.pure _ D

/-- **Witness values only decide which assert fails.** Change the witness
values to `x'`, keeping the value of the first failing witness (if any):
the run ends as before, or fails an assert. -/
theorem runSteps_stable (steps : List (Step St w n)) (hone : ∀ a ∈ steps, a.OneWitness)
    (x x' : Fin n → BitVec w) (o : Oracle) (s : St) (t : ObjTable)
    (hx : ∀ k, failingWitness x o steps s t = some k → x' k = x k) :
    (runSteps (pure x') steps s).run' o t = (runSteps (pure x) steps s).run' o t ∨
      ∃ site, (runSteps (pure x') steps s).run' o t = .error (.failed site) := by
  induction steps generalizing s t with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    have has : ∀ b ∈ as, b.OneWitness := fun b hb => hone b (List.mem_cons_of_mem a hb)
    simp only [runSteps]
    rw [run'_bind, run'_bind]
    cases a with
    | act g =>
      simp only [Step.run]
      simp only [failingWitness] at hx
      cases hg : (g s).run' o t with
      | error e => exact Or.inl rfl
      | ok p =>
        rw [hg] at hx
        exact ih has p.1 p.2 hx
    | wassert k site φ =>
      simp only [Step.run, run'_bind, run'_pure, run'_check]
      by_cases hfx : φ s x = true
      · simp only [failingWitness, hfx, ite_true] at hx
        rw [hfx]
        cases φ s x'
        · exact Or.inr ⟨site, rfl⟩
        · exact ih has s t hx
      · have hfx' : φ s x = false := by simpa using hfx
        simp only [failingWitness, hfx'] at hx
        have h' : φ s x' = false :=
          (hone _ List.mem_cons_self s x' x (hx k rfl)).trans hfx'
        rw [hfx', h']
        exact Or.inl rfl

/-! ### The two directions -/

/-- The oracle of the original program that replays a run of the merged
program on `o`: `o` with each witness site `xsite k` set to `f k c`,
where `c` is `o`'s value at `csite`. -/
def replayOracle (xsite : Fin n → Nat) (csite : Nat) (f : Fin n → BitVec w → BitVec w)
    (o : Oracle) : Oracle :=
  o.setScalars w xsite fun k => f k (o.scalar csite w)

/-- The oracle of the merged program for the run of the original program
on `o` from state `s0` and table `t`. Let `x k` be `o`'s value at
`xsite k`. If the run fails an assert first at a `wassert` of witness `k`
(`failingWitness`), it is `o` with `csite` set to `g k (x k)`, so that
the merged program's witness `k` is `f k (g k (x k)) = x k`. Otherwise it
is `o`: any value of `c` will do. -/
def mergeOracle (xsite : Fin n → Nat) (csite : Nat) (g : Fin n → BitVec w → BitVec w)
    (steps : List (Step St w n)) (s0 : St) (o : Oracle) (t : ObjTable) : Oracle :=
  match failingWitness (fun k => o.scalar (xsite k) w) o steps s0 t with
  | some k => o.setScalar csite w (g k (o.scalar (xsite k) w))
  | none => o

theorem agreeOff_mergeOracle (xsite : Fin n → Nat) (csite : Nat)
    (g : Fin n → BitVec w → BitVec w) (steps : List (Step St w n)) (s0 : St) (o : Oracle)
    (t : ObjTable) : (mergeOracle xsite csite g steps s0 o t).AgreeOff (Keys.site csite) o := by
  unfold mergeOracle
  split
  · exact Oracle.agreeOff_setScalar _ _ _ _
  · exact Oracle.AgreeOff.refl _ _

theorem run'_prog (xsite : Fin n → Nat) (steps : List (Step St w n)) (s0 : St) (o : Oracle)
    (t : ObjTable) :
    (prog xsite steps s0).run' o t =
      (runSteps (pure fun k => o.scalar (xsite k) w) steps s0).run' o t :=
  run'_runSteps_reader (fun _ _ => rfl) steps s0 o t

theorem run'_merged (csite : Nat) (f : Fin n → BitVec w → BitVec w)
    (steps : List (Step St w n)) (s0 : St) (o : Oracle) (t : ObjTable) :
    (merged csite f steps s0).run' o t =
      (runSteps (pure fun k => f k (o.scalar csite w)) steps s0).run' o t := by
  simp only [merged, run'_bind, run'_nondet]

/-- **Merged to original.** The run of the merged program on `o` is the
run of the original program on `replayOracle`, which differs from `o`
only at the witness sites. Every outcome is kept, with the final state
and table.

Conditions: the witness sites are distinct (`hinj`), and no act reads
them (`hacts`). -/
theorem prog_run_merged (xsite : Fin n → Nat) (csite : Nat) (f : Fin n → BitVec w → BitVec w)
    (steps : List (Step St w n)) (s0 : St) (hinj : Function.Injective xsite)
    (hacts : ∀ a ∈ steps, a.ActIgnores (Keys.sites xsite)) (o : Oracle) (t : ObjTable) :
    (prog xsite steps s0).run' (replayOracle xsite csite f o) t =
      (merged csite f steps s0).run' o t := by
  rw [run'_prog, run'_merged]
  have hx : (fun k => (replayOracle xsite csite f o).scalar (xsite k) w) =
      fun k => f k (o.scalar csite w) :=
    funext fun k => Oracle.scalar_setScalars o w hinj _ k
  rw [hx]
  exact runSteps_pure_ignores _ steps hacts s0 _ _ t (Oracle.agreeOff_setScalars _ _ _ _)

/-- **Original to merged.** The run of the original program on `o` from
`s0` and `t` is the run of the merged program on `mergeOracle`, which
differs from `o` only at `csite`, or the merged run fails an assert (one
reached no later than the original's first failing assert, or the end
of its run).

Conditions: `g k` is a right inverse of `f k` (`hfg`; `f k` is onto),
each assert reads at most one witness (`hone`), and no act reads `csite`
(`hacts`). -/
theorem merged_run_prog (xsite : Fin n → Nat) (csite : Nat) (f g : Fin n → BitVec w → BitVec w)
    (steps : List (Step St w n)) (s0 : St) (hfg : ∀ k v, f k (g k v) = v)
    (hone : ∀ a ∈ steps, a.OneWitness) (hacts : ∀ a ∈ steps, a.ActIgnores (Keys.site csite))
    (o : Oracle) (t : ObjTable) :
    (merged csite f steps s0).run' (mergeOracle xsite csite g steps s0 o t) t =
        (prog xsite steps s0).run' o t ∨
      ∃ site, (merged csite f steps s0).run' (mergeOracle xsite csite g steps s0 o t) t =
        .error (.failed site) := by
  rw [run'_merged, run'_prog,
    runSteps_pure_ignores _ steps hacts s0 _ o t (agreeOff_mergeOracle _ _ _ _ _ _ _)]
  unfold mergeOracle
  cases hk : failingWitness (fun k => o.scalar (xsite k) w) o steps s0 t with
  | none =>
    exact runSteps_stable steps hone _ _ o s0 t (by intro k h; rw [hk] at h; cases h)
  | some k =>
    simp only [Oracle.scalar_setScalar]
    exact runSteps_stable steps hone _ _ o s0 t (by
      intro j h; rw [hk] at h; cases h; exact hfg _ _)

/-- **Witness merging keeps assert failures.** From any table `t`, the
merged program fails an assert iff the original does. Which assert fails
first is not kept.

Conditions: `hinj`, `hactsX` (of `prog_run_merged`), `hfg`, `hone` and
`hactsC` (of `merged_run_prog`). In a sea program, `hinj`, `hactsX` and
`hactsC` hold when the witness sites and `csite` are sites of the
witness ops only; `hone` is the one-witness-per-assert check. A
memory-safety error cannot come from a witness here: a witness reaches
only assert conditions, which are pure (module docstring). -/
theorem failsAt_merged_iff (xsite : Fin n → Nat) (csite : Nat) (f g : Fin n → BitVec w → BitVec w)
    (steps : List (Step St w n)) (s0 : St) (hinj : Function.Injective xsite)
    (hactsX : ∀ a ∈ steps, a.ActIgnores (Keys.sites xsite)) (hfg : ∀ k v, f k (g k v) = v)
    (hone : ∀ a ∈ steps, a.OneWitness) (hactsC : ∀ a ∈ steps, a.ActIgnores (Keys.site csite))
    (t : ObjTable) :
    Sea.FailsAt (merged csite f steps s0) t ↔ Sea.FailsAt (prog xsite steps s0) t := by
  constructor
  · rintro ⟨o, site, h⟩
    exact ⟨_, site, (prog_run_merged xsite csite f steps s0 hinj hactsX o t).trans h⟩
  · rintro ⟨o, site, h⟩
    rcases merged_run_prog xsite csite f g steps s0 hfg hone hactsC o t with h1 | ⟨s', h1⟩
    · exact ⟨_, site, h1.trans h⟩
    · exact ⟨_, s', h1⟩

/-- `failsAt_merged_iff` under any set of interpretations `A`: the
oracles of both directions keep the interpretation. -/
theorem failsAtUnder_merged_iff (A : FPInterp → Prop) (xsite : Fin n → Nat) (csite : Nat)
    (f g : Fin n → BitVec w → BitVec w)
    (steps : List (Step St w n)) (s0 : St) (hinj : Function.Injective xsite)
    (hactsX : ∀ a ∈ steps, a.ActIgnores (Keys.sites xsite)) (hfg : ∀ k v, f k (g k v) = v)
    (hone : ∀ a ∈ steps, a.OneWitness) (hactsC : ∀ a ∈ steps, a.ActIgnores (Keys.site csite))
    (t : ObjTable) :
    Sea.FailsAtUnder A (merged csite f steps s0) t ↔ Sea.FailsAtUnder A (prog xsite steps s0) t := by
  constructor
  · rintro ⟨o, site, hA, h⟩
    exact ⟨replayOracle xsite csite f o, site, hA,
      (prog_run_merged xsite csite f steps s0 hinj hactsX o t).trans h⟩
  · rintro ⟨o, site, hA, h⟩
    have hA' : A (mergeOracle xsite csite g steps s0 o t).fp :=
      (agreeOff_mergeOracle xsite csite g steps s0 o t).1 ▸ hA
    rcases merged_run_prog xsite csite f g steps s0 hfg hone hactsC o t with h1 | ⟨s', h1⟩
    · exact ⟨mergeOracle xsite csite g steps s0 o t, site, hA', h1.trans h⟩
    · exact ⟨mergeOracle xsite csite g steps s0 o t, s', hA', h1⟩

/-- Every run of the merged program is a run of the original
(`prog_run_merged`), as a refinement with witness keys at the witness
sites. -/
theorem refines_merged_prog (xsite : Fin n → Nat) (csite : Nat) (f : Fin n → BitVec w → BitVec w)
    (steps : List (Step St w n)) (s0 : St) (hinj : Function.Injective xsite)
    (hacts : ∀ a ∈ steps, a.ActIgnores (Keys.sites xsite)) :
    Refines (Keys.sites xsite) (merged csite f steps s0) (prog xsite steps s0) := by
  intro o t r h _
  refine ⟨replayOracle xsite csite f o, Oracle.agreeOff_setScalars _ _ _ _, Or.inl ?_⟩
  rw [prog_run_merged xsite csite f steps s0 hinj hacts o t, h]

/-- Every run of the original program is covered by a run of the merged
program (`merged_run_prog`), as a refinement with witness key `csite`. -/
theorem refines_prog_merged (xsite : Fin n → Nat) (csite : Nat)
    (f g : Fin n → BitVec w → BitVec w) (steps : List (Step St w n)) (s0 : St)
    (hfg : ∀ k v, f k (g k v) = v) (hone : ∀ a ∈ steps, a.OneWitness)
    (hacts : ∀ a ∈ steps, a.ActIgnores (Keys.site csite)) :
    Refines (Keys.site csite) (prog xsite steps s0) (merged csite f steps s0) := by
  intro o t r h _
  refine ⟨mergeOracle xsite csite g steps s0 o t, agreeOff_mergeOracle _ _ _ _ _ _ _, ?_⟩
  rcases merged_run_prog xsite csite f g steps s0 hfg hone hacts o t with h1 | ⟨s', h1⟩
  · exact Or.inl (h1.trans h)
  · exact Or.inr ⟨_, h1, nofun⟩

/-- **Witness merging keeps safety**: the merged program is safe iff the
original is. Conditions as `failsAt_merged_iff`. -/
theorem safe_merged_iff (xsite : Fin n → Nat) (csite : Nat) (f g : Fin n → BitVec w → BitVec w)
    (steps : List (Step St w n)) (s0 : St) (hinj : Function.Injective xsite)
    (hactsX : ∀ a ∈ steps, a.ActIgnores (Keys.sites xsite)) (hfg : ∀ k v, f k (g k v) = v)
    (hone : ∀ a ∈ steps, a.OneWitness) (hactsC : ∀ a ∈ steps, a.ActIgnores (Keys.site csite)) :
    Sea.Safe (merged csite f steps s0) ↔ Sea.Safe (prog xsite steps s0) :=
  ⟨(refines_prog_merged xsite csite f g steps s0 hfg hone hactsC).safe,
   (refines_merged_prog xsite csite f steps s0 hinj hactsX).safe⟩

/-- `safe_merged_iff` under any set of interpretations `A`. -/
theorem safeUnder_merged_iff (A : FPInterp → Prop) (xsite : Fin n → Nat) (csite : Nat)
    (f g : Fin n → BitVec w → BitVec w)
    (steps : List (Step St w n)) (s0 : St) (hinj : Function.Injective xsite)
    (hactsX : ∀ a ∈ steps, a.ActIgnores (Keys.sites xsite)) (hfg : ∀ k v, f k (g k v) = v)
    (hone : ∀ a ∈ steps, a.OneWitness) (hactsC : ∀ a ∈ steps, a.ActIgnores (Keys.site csite)) :
    Sea.SafeUnder A (merged csite f steps s0) ↔ Sea.SafeUnder A (prog xsite steps s0) :=
  ⟨(refines_prog_merged xsite csite f g steps s0 hfg hone hactsC).safeUnder,
   (refines_merged_prog xsite csite f steps s0 hinj hactsX).safeUnder⟩

/-! ## Nondets on exclusive paths -/

section Exclusive

variable {α β : Type}

/-- A branch whose two sides draw their own nondet: `x` of site `s1` on
the `then` side, `y` of site `s2` on the `else` side. -/
def twoNondets (w : Nat) (pre : Sea β) (b : β → Bool) (A B : β → BitVec w → Sea α)
    (s1 s2 : Nat) : Sea α := do
  let a ← pre
  if b a then do let x ← Sea.nondet w s1; A a x else do let y ← Sea.nondet w s2; B a y

/-- The same branch with one nondet `z` of site `s`, drawn before it and
used by both sides. -/
def oneNondet (w : Nat) (pre : Sea β) (b : β → Bool) (A B : β → BitVec w → Sea α) (s : Nat) :
    Sea α := do
  let z ← Sea.nondet w s
  let a ← pre
  if b a then A a z else B a z

/-- The oracle of `oneNondet` for the run of `twoNondets` on `o`: site
`s` gets the value of the side the run takes. -/
def shareOracle (w : Nat) (pre : Sea β) (b : β → Bool) (s1 s2 s : Nat) (o : Oracle)
    (t : ObjTable) : Oracle :=
  match pre.run' o t with
  | .ok (a, _) => o.setScalar s w (if b a then o.scalar s1 w else o.scalar s2 w)
  | .error _ => o

/-- The oracle of `twoNondets` for the run of `oneNondet` on `o`: sites
`s1` and `s2` both get the value of `s`. -/
def splitOracle (w : Nat) (s1 s2 s : Nat) (o : Oracle) : Oracle :=
  (o.setScalar s1 w (o.scalar s w)).setScalar s2 w (o.scalar s w)

/-- **Two nondets to one.** The run of `twoNondets` on `o` is the run of
`oneNondet` on `shareOracle`, which differs from `o` only at `s`.
Condition: `pre` and both sides do not read `s`. The uses of the
nondets are not restricted. -/
theorem oneNondet_run_twoNondets (w : Nat) (pre : Sea β) (b : β → Bool)
    (A B : β → BitVec w → Sea α) (s1 s2 s : Nat) (hpre : Ignores (Keys.site s) pre)
    (hA : ∀ a v, Ignores (Keys.site s) (A a v)) (hB : ∀ a v, Ignores (Keys.site s) (B a v))
    (o : Oracle) (t : ObjTable) :
    (oneNondet w pre b A B s).run' (shareOracle w pre b s1 s2 s o t) t =
      (twoNondets w pre b A B s1 s2).run' o t := by
  have ha : (shareOracle w pre b s1 s2 s o t).AgreeOff (Keys.site s) o := by
    unfold shareOracle; split
    · exact Oracle.agreeOff_setScalar _ _ _ _
    · exact Oracle.AgreeOff.refl _ _
  simp only [oneNondet, twoNondets, run'_bind, run'_nondet]
  rw [hpre _ _ t ha]
  cases hp : pre.run' o t with
  | error e => rfl
  | ok p =>
    obtain ⟨a, t₁⟩ := p
    simp only [shareOracle, hp, Oracle.scalar_setScalar]
    cases b a
    · simp only [Bool.false_eq_true, ite_false, run'_bind, run'_nondet]
      exact hB a _ _ o t₁ (Oracle.agreeOff_setScalar _ _ _ _)
    · simp only [ite_true, run'_bind, run'_nondet]
      exact hA a _ _ o t₁ (Oracle.agreeOff_setScalar _ _ _ _)

/-- **One nondet to two.** The run of `oneNondet` on `o` is the run of
`twoNondets` on `splitOracle`, which differs from `o` only at `s1` and
`s2`. Condition: `pre` and both sides read neither. -/
theorem twoNondets_run_oneNondet (w : Nat) (pre : Sea β) (b : β → Bool)
    (A B : β → BitVec w → Sea α) (s1 s2 s : Nat)
    (hpre : Ignores ((Keys.site s1).union (Keys.site s2)) pre)
    (hA : ∀ a v, Ignores ((Keys.site s1).union (Keys.site s2)) (A a v))
    (hB : ∀ a v, Ignores ((Keys.site s1).union (Keys.site s2)) (B a v))
    (o : Oracle) (t : ObjTable) :
    (twoNondets w pre b A B s1 s2).run' (splitOracle w s1 s2 s o) t =
      (oneNondet w pre b A B s).run' o t := by
  have ha : (splitOracle w s1 s2 s o).AgreeOff ((Keys.site s1).union (Keys.site s2)) o :=
    Oracle.AgreeOff.trans_union (Oracle.agreeOff_setScalar _ _ _ _)
      (Oracle.agreeOff_setScalar _ _ _ _)
  have h1 : (splitOracle w s1 s2 s o).scalar s1 w = o.scalar s w := by
    by_cases h : s1 = s2
    · subst h; exact Oracle.scalar_setScalar _ _ _ _
    · rw [splitOracle, Oracle.scalar_setScalar_of_ne _ _ _ h, Oracle.scalar_setScalar]
  have h2 : (splitOracle w s1 s2 s o).scalar s2 w = o.scalar s w :=
    Oracle.scalar_setScalar _ _ _ _
  simp only [oneNondet, twoNondets, run'_bind, run'_nondet]
  rw [hpre _ _ t ha]
  cases pre.run' o t with
  | error e => rfl
  | ok p =>
    obtain ⟨a, t₁⟩ := p
    cases hb : b a
    · simp only [hb, Bool.false_eq_true, ite_false, run'_bind, run'_nondet, h2]
      exact hB a _ _ o t₁ ha
    · simp only [hb, ite_true, run'_bind, run'_nondet, h1]
      exact hA a _ _ o t₁ ha

/-- **Sharing a nondet across exclusive paths keeps assert failures**:
from any table, `oneNondet` fails an assert iff `twoNondets` does.
Conditions of both directions. -/
theorem failsAt_oneNondet_iff (w : Nat) (pre : Sea β) (b : β → Bool)
    (A B : β → BitVec w → Sea α) (s1 s2 s : Nat)
    (hpre : Ignores (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) pre)
    (hA : ∀ a v, Ignores (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) (A a v))
    (hB : ∀ a v, Ignores (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) (B a v))
    (t : ObjTable) :
    Sea.FailsAt (oneNondet w pre b A B s) t ↔ Sea.FailsAt (twoNondets w pre b A B s1 s2) t := by
  have l : ∀ c x, (Keys.site s) c x → (((Keys.site s1).union (Keys.site s2)).union
      (Keys.site s)) c x := fun _ _ h => Or.inr h
  have r : ∀ c x, ((Keys.site s1).union (Keys.site s2)) c x →
      (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) c x := fun _ _ h => Or.inl h
  constructor
  · rintro ⟨o, site, h⟩
    refine ⟨splitOracle w s1 s2 s o, site, ?_⟩
    rw [twoNondets_run_oneNondet w pre b A B s1 s2 s (hpre.mono r) (fun a v => (hA a v).mono r)
      (fun a v => (hB a v).mono r), h]
  · rintro ⟨o, site, h⟩
    refine ⟨shareOracle w pre b s1 s2 s o t, site, ?_⟩
    rw [oneNondet_run_twoNondets w pre b A B s1 s2 s (hpre.mono l) (fun a v => (hA a v).mono l)
      (fun a v => (hB a v).mono l), h]

theorem shareOracle_fp (w : Nat) (pre : Sea β) (b : β → Bool) (s1 s2 s : Nat) (o : Oracle)
    (t : ObjTable) : (shareOracle w pre b s1 s2 s o t).fp = o.fp := by
  unfold shareOracle; split <;> rfl

theorem splitOracle_fp (w : Nat) (s1 s2 s : Nat) (o : Oracle) :
    (splitOracle w s1 s2 s o).fp = o.fp := rfl

/-- `failsAt_oneNondet_iff` under any set of interpretations `A`: the
oracles of both directions keep the interpretation. -/
theorem failsAtUnder_oneNondet_iff (A : FPInterp → Prop) (w : Nat) (pre : Sea β)
    (b : β → Bool) (A' B : β → BitVec w → Sea α) (s1 s2 s : Nat)
    (hpre : Ignores (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) pre)
    (hA : ∀ a v, Ignores (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) (A' a v))
    (hB : ∀ a v, Ignores (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) (B a v))
    (t : ObjTable) :
    Sea.FailsAtUnder A (oneNondet w pre b A' B s) t ↔
      Sea.FailsAtUnder A (twoNondets w pre b A' B s1 s2) t := by
  have l : ∀ c x, (Keys.site s) c x → (((Keys.site s1).union (Keys.site s2)).union
      (Keys.site s)) c x := fun _ _ h => Or.inr h
  have r : ∀ c x, ((Keys.site s1).union (Keys.site s2)) c x →
      (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) c x := fun _ _ h => Or.inl h
  constructor
  · rintro ⟨o, site, hI, h⟩
    refine ⟨splitOracle w s1 s2 s o, site, (splitOracle_fp w s1 s2 s o).symm ▸ hI, ?_⟩
    rw [twoNondets_run_oneNondet w pre b A' B s1 s2 s (hpre.mono r) (fun a v => (hA a v).mono r)
      (fun a v => (hB a v).mono r), h]
  · rintro ⟨o, site, hI, h⟩
    refine ⟨shareOracle w pre b s1 s2 s o t, site, (shareOracle_fp w pre b s1 s2 s o t).symm ▸ hI,
      ?_⟩
    rw [oneNondet_run_twoNondets w pre b A' B s1 s2 s (hpre.mono l) (fun a v => (hA a v).mono l)
      (fun a v => (hB a v).mono l), h]

/-- `safe_oneNondet_iff` under any set of interpretations `A`. -/
theorem safeUnder_oneNondet_iff (A : FPInterp → Prop) (w : Nat) (pre : Sea β) (b : β → Bool)
    (A' B : β → BitVec w → Sea α) (s1 s2 s : Nat)
    (hpre : Ignores (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) pre)
    (hA : ∀ a v, Ignores (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) (A' a v))
    (hB : ∀ a v, Ignores (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) (B a v)) :
    Sea.SafeUnder A (oneNondet w pre b A' B s) ↔ Sea.SafeUnder A (twoNondets w pre b A' B s1 s2) := by
  have l : ∀ c x, (Keys.site s) c x → (((Keys.site s1).union (Keys.site s2)).union
      (Keys.site s)) c x := fun _ _ h => Or.inr h
  have r : ∀ c x, ((Keys.site s1).union (Keys.site s2)) c x →
      (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) c x := fun _ _ h => Or.inl h
  constructor
  · intro h o t e hI he
    refine h (shareOracle w pre b s1 s2 s o t) t e ((shareOracle_fp w pre b s1 s2 s o t).symm ▸ hI) ?_
    rw [oneNondet_run_twoNondets w pre b A' B s1 s2 s (hpre.mono l) (fun a v => (hA a v).mono l)
      (fun a v => (hB a v).mono l), he]
  · intro h o t e hI he
    refine h (splitOracle w s1 s2 s o) t e hI ?_
    rw [twoNondets_run_oneNondet w pre b A' B s1 s2 s (hpre.mono r) (fun a v => (hA a v).mono r)
      (fun a v => (hB a v).mono r), he]

/-- **Sharing a nondet across exclusive paths keeps safety.** Conditions
as `failsAt_oneNondet_iff`. -/
theorem safe_oneNondet_iff (w : Nat) (pre : Sea β) (b : β → Bool)
    (A B : β → BitVec w → Sea α) (s1 s2 s : Nat)
    (hpre : Ignores (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) pre)
    (hA : ∀ a v, Ignores (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) (A a v))
    (hB : ∀ a v, Ignores (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) (B a v)) :
    Sea.Safe (oneNondet w pre b A B s) ↔ Sea.Safe (twoNondets w pre b A B s1 s2) := by
  have l : ∀ c x, (Keys.site s) c x → (((Keys.site s1).union (Keys.site s2)).union
      (Keys.site s)) c x := fun _ _ h => Or.inr h
  have r : ∀ c x, ((Keys.site s1).union (Keys.site s2)) c x →
      (((Keys.site s1).union (Keys.site s2)).union (Keys.site s)) c x := fun _ _ h => Or.inl h
  rw [safe_iff_run, safe_iff_run]
  constructor
  · intro h o t e he
    refine h (shareOracle w pre b s1 s2 s o t) t e ?_
    rw [oneNondet_run_twoNondets w pre b A B s1 s2 s (hpre.mono l) (fun a v => (hA a v).mono l)
      (fun a v => (hB a v).mono l), he]
  · intro h o t e he
    refine h (splitOracle w s1 s2 s o) t e ?_
    rw [twoNondets_run_oneNondet w pre b A B s1 s2 s (hpre.mono r) (fun a v => (hA a v).mono r)
      (fun a v => (hB a v).mono r), he]

end Exclusive

end WitnessMerge

end SeaBed
