-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.WitnessMerge

/-!
# Merging witness nondets

Checks of `SeaBed.Shallow.WitnessMerge`.

* A program in the style of two instantiated `sea.box.all`s over a shadow
  memory: two asserts, each reading one witness `t_k` at a cell of a pure
  shadow function, merged into one nondet `c` with `t_k = c - off_k`. Every
  hypothesis of `failsAt_merged_iff` and `safe_merged_iff` is discharged,
  and runs show the two oracles of the proof (`replayOracle`,
  `mergeOracle`) at work, including a failure of the second assert.
* Two counterexamples, for the two side conditions: an assert that reads
  two merged witnesses, and a witness that reaches an assume. In both the
  original program fails an assert and the merged one never does. The
  assume case is proved twice: by hand (`assume_counterexample`, the
  programs written out) and in the model (`assumeAct_counterexample`, where
  the original never fails and the merged program does).
* Sharing one nondet across the two sides of a branch, with every
  hypothesis of `failsAt_oneNondet_iff` discharged.
-/

namespace SeaBed.Tests.WitnessMerge

open SeaBed SeaBed.Sea SeaBed.WitnessMerge

/-! ## Two box checks on a shadow memory -/

/-- A shadow memory as a pure function from offsets to bytes: its loads
cannot fail. -/
abbrev Shadow := BitVec 64 → BitVec 8

/-- The shadow memory of zeros. -/
def sh0 : Shadow := fun _ => 0

/-- Write `v ← nondet [10] : i8`, with `assume (v <u 2)`, to cell `pos`. -/
def write (pos : BitVec 64) (sh : Shadow) : Sea Shadow := do
  let v ← Sea.nondet 8 10
  Sea.assume (v < 2)
  pure fun i => if i = pos then v else sh i

/-- `for all t <u 4: sh[t] == 0`, instantiated at witness 0: label 1. -/
def box0 : Step Shadow 64 2 :=
  .wassert 0 1 fun sh x => !(x 0 < 4) || sh (x 0) == 0

/-- `for all t <u 4: sh[t + 4] == 0`, instantiated at witness 1: label 2. -/
def box1 : Step Shadow 64 2 :=
  .wassert 1 2 fun sh x => !(x 1 < 4) || sh (x 1 + 4) == 0

/-- The program: a write to cell `pos`, then the two box checks. -/
def steps (pos : BitVec 64) : List (Step Shadow 64 2) := [.act (write pos), box0, box1]

/-- The witness sites, 20 and 21. -/
def xsite : Fin 2 → Nat := fun k => 20 + k.val

/-- The site of the merged nondet. -/
def csite : Nat := 30

/-- The offsets: `t_0 = c`, `t_1 = c - 4`. -/
def off : Fin 2 → BitVec 64 := fun k => BitVec.ofNat 64 (4 * k.val)

def f : Fin 2 → BitVec 64 → BitVec 64 := fun k c => c - off k
def g : Fin 2 → BitVec 64 → BitVec 64 := fun k v => v + off k

def P (pos : BitVec 64) : Sea Shadow := prog xsite (steps pos) sh0
def W (pos : BitVec 64) : Sea Shadow := merged csite f (steps pos) sh0

/-! ### The hypotheses -/

theorem hinj : Function.Injective xsite := by
  intro a b h
  simp only [xsite] at h
  exact Fin.ext (by omega)

theorem hfg : ∀ k v, f k (g k v) = v := fun k v => BitVec.add_sub_cancel v (off k)

theorem hone (pos : BitVec 64) : ∀ a ∈ steps pos, a.OneWitness := by
  intro a ha
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · trivial
  · intro s x x' h; simp only [h]
  · intro s x x' h; simp only [h]

/-- The act reads only site 10, so it ignores any keys without it. -/
theorem write_ignores {D : Keys} (h10 : ¬ D [] 10) (pos : BitVec 64) :
    ∀ a ∈ steps pos, a.ActIgnores D := by
  intro a ha
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · intro s
    exact Ignores.bind (Ignores.nondet 8 10 h10) fun _ =>
      Ignores.bind (Ignores.assume _ _) fun _ => Ignores.pure _ _
  · trivial
  · trivial

theorem hactsX (pos : BitVec 64) : ∀ a ∈ steps pos, a.ActIgnores (Keys.sites xsite) :=
  write_ignores (by rintro ⟨-, k, hk⟩; simp only [xsite] at hk; omega) pos

theorem hactsC (pos : BitVec 64) : ∀ a ∈ steps pos, a.ActIgnores (Keys.site csite) :=
  write_ignores (by rintro ⟨-, h⟩; simp [csite] at h) pos

/-- The theorem, every hypothesis discharged. -/
theorem box_failsAt_iff (pos : BitVec 64) (t : ObjTable) :
    FailsAt (W pos) t ↔ FailsAt (P pos) t :=
  failsAt_merged_iff xsite csite f g (steps pos) sh0 hinj (hactsX pos) hfg (hone pos)
    (hactsC pos) t

theorem box_safe_iff (pos : BitVec 64) : Sea.Safe (W pos) ↔ Sea.Safe (P pos) :=
  safe_merged_iff xsite csite f g (steps pos) sh0 hinj (hactsX pos) hfg (hone pos) (hactsC pos)

/-! ### Runs -/

/-- Write 1 at cell `pos`, witnesses `t_0 = a` and `t_1 = b`. -/
def oP (a b : BitVec 64) : Oracle :=
  ((Oracle.zero.setScalar 10 8 1).setScalar 20 64 a).setScalar 21 64 b

/-- Write 1 at cell `pos`, merged nondet `c`. -/
def oW (c : BitVec 64) : Oracle := (Oracle.zero.setScalar 10 8 1).setScalar 30 64 c

-- The first box fails in the original at `t_0 = 2`, the second at `t_1 = 2`
-- when the write is at cell 6.
#guard (P 2).status (oP 2 9) == "SeaBed.Outcome.failed 1"
#guard (P 6).status (oP 9 2) == "SeaBed.Outcome.failed 2"
#guard (P 6).status (oP 2 1) == "halted"

-- The oracle of the merged program steers `c` to the failing witness: for
-- the second box, `c = t_1 + 4`.
#guard (failingWitness (fun k => (oP 9 2).scalar (xsite k) 64) (oP 9 2) (steps 6) sh0 .empty)
  == some 1
#guard (mergeOracle xsite csite g (steps 6) sh0 (oP 9 2) .empty).scalar csite 64 == 6
#guard (W 2).status (mergeOracle xsite csite g (steps 2) sh0 (oP 2 9) .empty) ==
  "SeaBed.Outcome.failed 1"
#guard (W 6).status (mergeOracle xsite csite g (steps 6) sh0 (oP 9 2) .empty) ==
  "SeaBed.Outcome.failed 2"

-- A merged run, replayed by the original program on `replayOracle`.
#guard (W 6).status (oW 6) == "SeaBed.Outcome.failed 2"
#guard (P 6).status (replayOracle xsite csite f (oW 6)) == "SeaBed.Outcome.failed 2"
#guard (replayOracle xsite csite f (oW 6)).scalar 21 64 == 2
#guard (W 6).status (oW 0) == "halted"

/-- The instance is not vacuous: both programs fail. -/
theorem P_fails : FailsAt (P 2) .empty := ⟨oP 2 9, 1, rfl⟩

theorem W_fails : FailsAt (W 2) .empty := (box_failsAt_iff 2 .empty).mpr P_fails

/-! ## Counterexample: an assert that reads two merged witnesses -/

/-- `assert (x_0 == x_1)`: it reads both witnesses. -/
def eqStep : Step Unit 8 2 := .wassert 0 0 fun _ x => x 0 == x 1

def P2 : Sea Unit := prog xsite [eqStep] ()
/-- Both witnesses are `c`: `f_k = id`. -/
def idf : Fin 2 → BitVec 8 → BitVec 8 := fun _ c => c

def W2 : Sea Unit := merged csite idf [eqStep] ()

theorem eqStep_not_oneWitness : ¬ eqStep.OneWitness := by
  intro h
  have := h () (fun _ => 0) (fun k => if k = 0 then 0 else 1) rfl
  simp at this

/-- The original fails, at `x_0 = 0, x_1 = 1`; the merged program, where
both are `c`, never does. Every other hypothesis of `failsAt_merged_iff`
holds (`eqStep_other_hyps`), so `OneWitness` cannot be dropped. -/
theorem two_witness_counterexample : FailsAt P2 .empty ∧ ¬ FailsAt W2 .empty := by
  refine ⟨⟨(Oracle.zero.setScalar 20 8 0).setScalar 21 8 1, 0, rfl⟩, ?_⟩
  rintro ⟨o, site, h⟩
  simp [W2, idf, run'_merged, runSteps, Step.run, eqStep] at h

theorem eqStep_other_hyps :
    Function.Injective xsite ∧ (∀ a ∈ [eqStep], a.ActIgnores (Keys.sites xsite)) ∧
      (∀ k v, idf k (idf k v) = v) ∧
      (∀ a ∈ [eqStep], a.ActIgnores (Keys.site csite)) := by
  refine ⟨hinj, ?_, fun _ _ => rfl, ?_⟩ <;>
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst ha; trivial

/-! ## Counterexample: a witness that reaches an assume -/

/-- `assume (x_0 != 0); assert (x_1 != 0)`, with witnesses of sites 20 and
21. `x_0` reaches an assume, so it is not a witness. -/
def P3 : Sea Unit := do
  let x0 ← Sea.nondet 8 20
  let x1 ← Sea.nondet 8 21
  Sea.assume (x0 != 0)
  Sea.check 0 (x1 != 0)

/-- Both merged into `c`. -/
def W3 : Sea Unit := do
  let c ← Sea.nondet 8 30
  Sea.assume (c != 0)
  Sea.check 0 (c != 0)

theorem assume_counterexample : FailsAt P3 .empty ∧ ¬ FailsAt W3 .empty := by
  refine ⟨⟨(Oracle.zero.setScalar 20 8 1).setScalar 21 8 0, 0, rfl⟩, ?_⟩
  rintro ⟨o, site, h⟩
  simp only [W3, run'_bind, run'_nondet, run'_assume, run'_check] at h
  by_cases hc : o.scalar 30 8 = 0#8 <;> simp [hc] at h

/-- In the model, the assume is an act that reads the witness site, so it
breaks `ActIgnores`: two oracles that differ only at site 20 give
different runs. -/
def assumeAct : Step Unit 8 2 := .act fun _ => do
  let x0 ← Sea.nondet 8 20
  Sea.assume (x0 != 0)

theorem assumeAct_reads_witness : ¬ assumeAct.ActIgnores (Keys.sites xsite) := by
  intro h
  have := h () (Oracle.zero.setScalar 20 8 1) Oracle.zero .empty
    (Oracle.agreeOff_setScalar _ _ _ _ |>.mono fun c s hs => ⟨hs.1, 0, hs.2.symm⟩)
  have h' : (Except.ok ((), ObjTable.empty) : Except Outcome (Unit × ObjTable)) =
      .error .blocked := this
  cases h'

/-- The in-model counterexample for dropping `ActIgnores` (`hactsX`): an act
reads witness site 20 and assumes it is nonzero, then an assert reads the
witness. The original never fails, since the assume blocks `x_0 = 0`; the
merged program draws `c` at site 30, which the act does not read, and fails
at `c = 0`. -/
def asr : Step Unit 8 1 := .wassert 0 0 fun _ x => x 0 != 0

def idf1 : Fin 1 → BitVec 8 → BitVec 8 := fun _ c => c

def assumeAct1 : Step Unit 8 1 := .act fun _ => do
  let v ← Sea.nondet 8 20
  Sea.assume (v != 0)

theorem assumeAct_counterexample :
    ¬ FailsAt (prog (fun _ : Fin 1 => 20) [assumeAct1, asr] ()) .empty ∧
      FailsAt (merged 30 idf1 [assumeAct1, asr] ()) .empty := by
  refine ⟨?_, ⟨Oracle.zero.setScalar 20 8 1, 0, rfl⟩⟩
  rintro ⟨o, site, h⟩
  simp only [run'_prog, runSteps, assumeAct1, asr, Step.run, run'_bind, run'_nondet,
    run'_assume, run'_pure, run'_check] at h
  by_cases hc : o.scalar 20 8 = 0#8 <;> simp [hc] at h

/-! ## One nondet on exclusive paths -/

/-- `b ← nondet [5] : i1; if b then assert (x != 3) else assert (y != 4)`,
with `x` of site 6 and `y` of site 7, or one `z` of site 8 for both. -/
def pre : Sea (BitVec 1) := Sea.nondet 1 5
def bsel : BitVec 1 → Bool := fun v => v == 1
def A : BitVec 1 → BitVec 8 → Sea Unit := fun _ x => Sea.check 0 (x != 3)
def B : BitVec 1 → BitVec 8 → Sea Unit := fun _ y => Sea.check 1 (y != 4)

def keys678 : Keys := ((Keys.site 6).union (Keys.site 7)).union (Keys.site 8)

theorem pre_ignores : Ignores keys678 pre :=
  Ignores.nondet 1 5 (by simp [keys678, Keys.union, Keys.site])

theorem share_failsAt_iff (t : ObjTable) :
    FailsAt (oneNondet 8 pre bsel A B 8) t ↔ FailsAt (twoNondets 8 pre bsel A B 6 7) t :=
  failsAt_oneNondet_iff 8 pre bsel A B 6 7 8 pre_ignores (fun _ _ => Ignores.check _ _ _)
    (fun _ _ => Ignores.check _ _ _) t

theorem share_safe_iff :
    Sea.Safe (oneNondet 8 pre bsel A B 8) ↔ Sea.Safe (twoNondets 8 pre bsel A B 6 7) :=
  safe_oneNondet_iff 8 pre bsel A B 6 7 8 pre_ignores (fun _ _ => Ignores.check _ _ _)
    (fun _ _ => Ignores.check _ _ _)

/-- The `else` side fails at `y = 4`; the shared program fails there at
`z = 4`, on `shareOracle`. -/
def o2 : Oracle := (Oracle.zero.setScalar 5 1 0).setScalar 7 8 4

#guard (twoNondets 8 pre bsel A B 6 7).status o2 == "SeaBed.Outcome.failed 1"
#guard (oneNondet 8 pre bsel A B 8).status (shareOracle 8 pre bsel 6 7 8 o2 .empty) ==
  "SeaBed.Outcome.failed 1"
#guard (oneNondet 8 pre bsel A B 8).status o2 == "halted"

/-! ## Axioms -/

/--
info: 'SeaBed.Sea.nondet_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms SeaBed.Sea.nondet_comm
/--
info: 'SeaBed.Sea.nondet_dup' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms SeaBed.Sea.nondet_dup
/--
info: 'SeaBed.Tests.WitnessMerge.assumeAct_counterexample' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms assumeAct_counterexample
/--
info: 'SeaBed.Oracle.scalar_setScalars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms SeaBed.Oracle.scalar_setScalars
/--
info: 'SeaBed.Oracle.agreeOff_setScalars' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms SeaBed.Oracle.agreeOff_setScalars
/--
info: 'SeaBed.WitnessMerge.runSteps_stable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms SeaBed.WitnessMerge.runSteps_stable
/--
info: 'SeaBed.WitnessMerge.prog_run_merged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms SeaBed.WitnessMerge.prog_run_merged
/--
info: 'SeaBed.WitnessMerge.merged_run_prog' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms SeaBed.WitnessMerge.merged_run_prog
/--
info: 'SeaBed.WitnessMerge.failsAt_merged_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms SeaBed.WitnessMerge.failsAt_merged_iff
/--
info: 'SeaBed.WitnessMerge.refines_merged_prog' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms SeaBed.WitnessMerge.refines_merged_prog
/--
info: 'SeaBed.WitnessMerge.refines_prog_merged' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms SeaBed.WitnessMerge.refines_prog_merged
/--
info: 'SeaBed.WitnessMerge.safe_merged_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms SeaBed.WitnessMerge.safe_merged_iff
/--
info: 'SeaBed.WitnessMerge.oneNondet_run_twoNondets' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms SeaBed.WitnessMerge.oneNondet_run_twoNondets
/--
info: 'SeaBed.WitnessMerge.twoNondets_run_oneNondet' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms SeaBed.WitnessMerge.twoNondets_run_oneNondet
/--
info: 'SeaBed.WitnessMerge.failsAt_oneNondet_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms SeaBed.WitnessMerge.failsAt_oneNondet_iff
/--
info: 'SeaBed.WitnessMerge.safe_oneNondet_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms SeaBed.WitnessMerge.safe_oneNondet_iff
/--
info: 'SeaBed.Tests.WitnessMerge.box_failsAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms box_failsAt_iff
/--
info: 'SeaBed.Tests.WitnessMerge.box_safe_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms box_safe_iff
/--
info: 'SeaBed.Tests.WitnessMerge.W_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms W_fails
/--
info: 'SeaBed.Tests.WitnessMerge.two_witness_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms two_witness_counterexample
/--
info: 'SeaBed.Tests.WitnessMerge.eqStep_not_oneWitness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms eqStep_not_oneWitness
/--
info: 'SeaBed.Tests.WitnessMerge.eqStep_other_hyps' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms eqStep_other_hyps
/--
info: 'SeaBed.Tests.WitnessMerge.assume_counterexample' depends on axioms: [propext]
-/
#guard_msgs in #print axioms assume_counterexample
/--
info: 'SeaBed.Tests.WitnessMerge.assumeAct_reads_witness' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms assumeAct_reads_witness
/--
info: 'SeaBed.Tests.WitnessMerge.share_failsAt_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms share_failsAt_iff
/--
info: 'SeaBed.Tests.WitnessMerge.share_safe_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms share_safe_iff

end SeaBed.Tests.WitnessMerge
