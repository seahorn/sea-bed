-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Loop
import SeaBed.Deep.Inputs
import SeaBed.Examples.CountLoop
import SeaBed.Examples.MemsetLoop

/-!
# Loops: contexts, fuel, and the summary

Checks of `SeaBed.Shallow.Loop`: iteration `n` reads its inputs at
context `[.iter n]` and a nested loop at `[.iter n, .iter m]`; the
summarized iteration reads at `[.summary]`; a loop out of fuel is
`blocked`; an input file gives the keys of context `[]` only. A loop with
a bug fails in the original and in its summary, on the oracle the
simulation theorem builds. The main theorems use only the standard
axioms.
-/

namespace SeaBed.Tests.Loop

open SeaBed SeaBed.Sea

/-- A number for each context: `iter n` is the digit pair `n + 1`,
`summary` is 99, outermost first. -/
def ctxCode (c : Ctx) : Nat :=
  c.foldl (fun acc e => acc * 100 + match e with | .iter n => n + 1 | .summary => 99) 0

/-- Every scalar site reads the code of its context. -/
def ctxOracle : Oracle :=
  ⟨fun c _ w => BitVec.ofNat w (ctxCode c), fun _ _ _ _ => 0, fun _ _ w _ _ => 0#w, .zero⟩

/-- Read site 0 in each of `k` iterations and collect the values. -/
def collect (k : Nat) (acc : List Nat) (i : Nat) : Sea (LoopStep (List Nat × Nat) (List Nat)) := do
  if i < k then
    let v ← Sea.nondet 16 0
    pure (.next (acc ++ [v.toNat], i + 1))
  else pure (.exit acc)

def collectBody (k : Nat) (s : List Nat × Nat) : Sea (LoopStep (List Nat × Nat) (List Nat)) :=
  collect k s.1 s.2

-- Iteration n reads at [.iter n]; the loop's own context is [].
#guard ((loop 10 collectBody 3 ([], 0)).run' ctxOracle).toOption.map (·.1) == some [1, 2, 3]

/-- A loop of two iterations whose body runs an inner loop of two. -/
def outerBody (_ : Unit) (s : List Nat × Nat) : Sea (LoopStep (List Nat × Nat) (List Nat)) := do
  if s.2 < 2 then
    let inner ← loop 10 collectBody 2 ([], 0)
    pure (.next (s.1 ++ inner, s.2 + 1))
  else pure (.exit s.1)

-- The inner loop reads at [.iter outer, .iter inner].
#guard ((loop 10 outerBody () ([], 0)).run' ctxOracle).toOption.map (·.1) ==
  some [101, 102, 201, 202]

-- Out of fuel: the cut is `blocked`, not `stuck`.
#guard (loop 2 collectBody 3 ([], 0)).run' ctxOracle matches .error .blocked

/-- Read site 0 and exit with the state and the value. -/
def readExit (_ : Unit) (s : List Nat × Nat) : Sea (LoopStep (List Nat × Nat) (List Nat)) := do
  let v ← Sea.nondet 16 0
  pure (.exit (s.1 ++ [v.toNat]))

-- The summarized iteration havocs and runs the body under [.summary]: the
-- havoc (site 5) and the body's read (site 0) both read 99.
#guard ((summary (fun _ _ => True) 7 (fun _ => do let v ← Sea.nondet 16 5; pure ([v.toNat], 0))
    readExit () ([], 0)).run' ctxOracle).toOption.map (·.1) == some [99, 99]
-- The original reads at [.iter 0].
#guard ((loop 1 readExit () ([], 0)).run' ctxOracle).toOption.map (·.1) == some [1]

-- A key without a context holds in every context; one with a context
-- holds there only, and wins over the other.
#guard match Inputs.parse "1=7\n1@[1]=9\n" with
  | .ok i => (Oracle.ofInputs i).scalar 1 8 == 7#8 && (Oracle.ofInputs i).scalarAt [.iter 0] 1 8 == 7
      && (Oracle.ofInputs i).scalarAt [.iter 1] 1 8 == 9
  | .error _ => false

/-! ## A loop with a bug, and its summary

The counting loop with the assert `i + 1 < n` instead of `i < n` fails in
its last iteration. On `n = 5` that is iteration 4. The summary fails the
same assert on the oracle that reads, under `[.summary]`, iteration 4's
view with the havoc site set to the state of iteration 4. -/

def bugBody (n i : BitVec 64) : Sea (LoopStep (BitVec 64) (BitVec 64)) :=
  if i < n then do
    Sea.check 1 (decide (i + 1 < n))
    pure (.next (i + 1))
  else pure (.exit i)

def five : Oracle := .ofFlat (fun _ w => BitVec.ofNat w 5) (fun _ _ _ => 0)

#guard (loop 10 bugBody 5 0).run' five matches .error (.failed 1)

/-- The oracle of the simulation: `five` outside `[.summary]`, and under it
iteration 4's view with the havoc site 1 set to 4. -/
def five' : Oracle := five.graftAt [.summary] ((five.shift [.iter 4]).setScalar 1 64 4)

#guard (summary Examples.CountLoop.inv 3 (Examples.CountLoop.havoc 1) bugBody 5 0).run' five'
  matches .error (.failed 1)

/-! ## Exit postconditions

The counting loop on `n = 5` exits with 5. A postcondition that says the
exit is `n + 1` is wrong: the summary asserts it of the exit the
summarized iteration computes, and that assert, the Exit obligation,
fails with its own label (10; Init is 3, Step 9), so the summary is not
safe. With a postcondition that holds, the summary continues with the
fresh exit value read at site 8 under `[.summary]`, not with the
computed one. -/

#guard (loop 10 (Examples.CountLoop.body 4) 5 0).run' five matches .ok (5, _)

/-- The counting loop summarized with the postcondition `post`. -/
def countPost (post : BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    [∀ n s0 i, Decidable (post n s0 i)] (n : BitVec 64) : Sea (BitVec 64) :=
  summaryPost Examples.CountLoop.inv 3 9 10 (Examples.CountLoop.havoc 1) (fun _ => true) post
    (Examples.CountLoop.exitHavoc 8) (Examples.CountLoop.body 4) n 0

#guard (countPost (fun n _ i => i = n + 1) 5).run' five matches .error (.failed 10)

theorem countPost_wrong_unsafe : ¬ Sea.Safe (countPost (fun n _ i => i = n + 1) 5) := by
  intro h
  have := safe_iff_run.mp h five .empty (.failed 10) rfl
  cases this

/-- `five`, but site 8 under `[.summary]` reads 7. -/
def fiveExit7 : Oracle := five.graftAt [.summary] ((five.shift [.summary]).setScalar 8 64 7)

#guard ((countPost (fun _ s0 i => s0 ≤ i) 5).run' fiveExit7).toOption.map (·.1) == some 7
-- The fresh exit value must satisfy the postcondition: 7 is not 5.
#guard (countPost Examples.CountLoop.post 5).run' fiveExit7 matches .error .blocked
-- Post reads the initial state s0, not the havocked state.
#guard (countPost (fun _ s0 _ => s0 = 0) 5).run' five matches .ok (5, _)

/-- `five`, but the havoc site 1 under `[.summary]` reads 0. -/
def fiveState0 : Oracle := five.graftAt [.summary] ((five.shift [.summary]).setScalar 1 64 0)

-- The invariant `i = 0` is not inductive: from the havocked state 0 the
-- body (bit 1) goes to 1, and the Step assert fails with its own label.
#guard (summaryPost (fun _ i => i = 0) 3 9 10 (Examples.CountLoop.havoc 1) (fun _ => true)
    Examples.CountLoop.post (Examples.CountLoop.exitHavoc 8) (Examples.CountLoop.body 4) 5 0).run'
    fiveState0 matches .error (.failed 9)

/-! ## Axioms -/

/-- info: 'SeaBed.Sea.summary_refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms summary_refines
/-- info: 'SeaBed.Sea.summaryPost_refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms summaryPost_refines
/--
info: 'SeaBed.Sea.loopSafe_of_summaryPost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms loopSafe_of_summaryPost
/--
info: 'SeaBed.Sea.havocsFromPost_of_footprints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms havocsFromPost_of_footprints
/--
info: 'SeaBed.Examples.CountLoop.count_safe_post' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Examples.CountLoop.count_safe_post
/-- info: 'SeaBed.Sea.Refines.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Refines.bind
/-- info: 'SeaBed.Sea.Refines.trans' does not depend on any axioms -/
#guard_msgs in #print axioms Refines.trans
/-- info: 'SeaBed.Sea.Refines.atCtx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refines.atCtx
/-- info: 'SeaBed.Sea.Refines.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Refines.loop
/--
info: 'SeaBed.Sea.loopSafe_of_inductive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms loopSafe_of_inductive
/--
info: 'SeaBed.Sea.loopSafe_of_summary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms loopSafe_of_summary
/--
info: 'SeaBed.Examples.CountLoop.count_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Examples.CountLoop.count_safe
/--
info: 'SeaBed.Examples.CountLoop.count2_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Examples.CountLoop.count2_safe
/--
info: 'SeaBed.Examples.CountLoop.nest_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Examples.CountLoop.nest_safe
/--
info: 'SeaBed.Examples.MemsetLoop.fill_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Examples.MemsetLoop.fill_safe

end SeaBed.Tests.Loop
