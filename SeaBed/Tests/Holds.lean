-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Loop

/-!
# The program logic: `Holds`, the loop rule, and `Reach`

Checks of `SeaBed.Shallow.Holds` and of the loop rule of
`SeaBed.Shallow.Loop`. A counting loop asserts its bound in every
iteration and exits at `k`: the loop rule proves, with an invariant that
uses the head index, that every normal end is `k` and every other end is
the fuel cut (`count_holds`); `Reach.head` gives the invariant at every
head the loop reaches; `Reach.loopFrom` gives the exit from the strongest
invariant alone. Safety and a `Std.WP` triple are read as `Holds`. A loop
whose assert is wrong does not satisfy the rule's conclusion, on a run
that fails it. The main theorems use no axioms; the bridges to `Std.WP`
use the standard ones.
-/

namespace SeaBed.Tests.Holds

open SeaBed SeaBed.Sea

/-- Iteration `i` of a loop that counts to `k`, asserting `i ≤ k` at
site 1. -/
def countBody (k : Nat) (_ : Unit) (i : Nat) : Sea (LoopStep Nat Nat) := do
  Sea.check 1 (decide (i ≤ k))
  if i < k then pure (.next (i + 1)) else pure (.exit i)

/-- The counting loop's obligation: from head `n` with `i = n ≤ k`, an
iteration passes its assert, continues to head `n + 1` with `i + 1 = n + 1
≤ k`, or exits with `k`. -/
theorem countBody_step (k n i : Nat) (o : Oracle) (t : ObjTable) (h : i = n ∧ i ≤ k) :
    Holds (countBody k () i) (StepPost (fun n i _ => i = n ∧ i ≤ k) (fun e _ => e = k) n)
      (fun e => e = .blocked) o t := by
  refine Holds.bind (Holds.check (fun _ => ?_) (fun hf => by simp [h.2] at hf))
  by_cases hlt : i < k
  · simp only [hlt, ↓reduceIte]
    exact ⟨by omega, by omega⟩
  · simp only [hlt, ↓reduceIte]
    show i = k
    omega

/-- **Every end of the counting loop is `k` or the fuel cut**, by the loop
rule with an invariant indexed by the head. -/
theorem count_holds (k fuel : Nat) (o : Oracle) (t : ObjTable) :
    Holds (loop fuel (countBody k) () 0) (fun e _ => e = k) (fun e => e = .blocked) o t :=
  Holds.loop (inv := fun n i _ => i = n ∧ i ≤ k) (fun n i t h => countBody_step k n i _ t h) rfl
    ⟨rfl, Nat.zero_le k⟩

/-- The loop is safe at every fuel: `count_holds` read as a triple. -/
theorem count_safe (k fuel : Nat) : Sea.Safe (loop fuel (countBody k) () 0) :=
  safe_iff_holds.mpr fun o t =>
    (count_holds k fuel o t).mono (fun _ _ _ => trivial) fun _ he => by rw [he]; trivial

/-- **At every head the loop reaches, the counter is the head index.** -/
theorem count_head (k : Nat) (o : Oracle) (t : ObjTable) {n i : Nat} {t' : ObjTable}
    (h : Reach (countBody k) () o 0 0 t n i t') : i = n ∧ i ≤ k :=
  Reach.head ⟨rfl, Nat.zero_le k⟩
    (fun n i t h => countBody_step k n i _ t h) h

/-- The exit, from the strongest invariant: a normal end is an exit of an
iteration from a reached head, whose counter is `k` there. -/
theorem count_exit (k fuel : Nat) (o : Oracle) (t : ObjTable) {e : Nat} {t' : ObjTable}
    (hr : (loop fuel (countBody k) () 0).run' o t = .ok (e, t')) : e = k := by
  obtain ⟨n, i, t₁, hreach, hb⟩ := (Reach.loopFrom (o := o) fuel 0 0 t).ok hr
  exact (countBody_step k n i _ t₁ (count_head k o t hreach)).ok hb

/-- A `Std.WP` triple, read as `Holds`: `sea.nondet` returns the oracle's
value. -/
theorem nondet_holds (w site : Nat) (o : Oracle) (t : ObjTable) :
    Holds (Sea.nondet w site) (fun v _ => v = o.scalar site w) (fun _ => False) o t :=
  triple_iff_holds.mp (Sea.nondet_spec w site (post := fun v o' _ => v = o'.scalar site w)
    (epost := fun _ => False)) o t rfl

/-- `Holds.and` and `Holds.nondet`: the nondet value satisfies both facts. -/
example (w site : Nat) (o : Oracle) (t : ObjTable) :
    Holds (Sea.nondet w site) (fun v _ => v = o.scalar site w ∧ v = o.scalar site w)
      (fun e => e = .blocked ∧ e = .blocked) o t :=
  Holds.and (Holds.nondet rfl) (Holds.nondet rfl)

/-- `Holds.loopFrom_anyOracle`: the counting loop from head `n`, on any oracle. -/
example (k fuel n i : Nat) (o : Oracle) (t : ObjTable) (h : i = n ∧ i ≤ k) :
    Holds (Sea.loopFrom (countBody k) () fuel n i) (fun e _ => e = k) (fun e => e = .blocked)
      o t :=
  Holds.loopFrom_anyOracle (fun n i v t h => countBody_step k n i v t h) rfl fuel n i t h

/-- The fuel cut after the obligation: with no expected type to fix `Qe`,
`rfl` is checked against the `Qe` of the obligation (`e = .blocked`)
instead of making `Qe` the predicate `Eq .blocked`. -/
example (k fuel : Nat) (o : Oracle) (t : ObjTable) {e : Nat} {t' : ObjTable}
    (hr : (Sea.loopFrom (countBody k) () fuel 0 0).run' o t = .ok (e, t')) : e = k :=
  (Holds.loopFrom (fun n i t h => countBody_step k n i _ t h) rfl fuel 0 0 t
    ⟨rfl, Nat.zero_le k⟩).ok hr

/-- A loop that asserts `i < k`, which its last iteration breaks. -/
def badBody (k : Nat) (_ : Unit) (i : Nat) : Sea (LoopStep Nat Nat) := do
  Sea.check 1 (decide (i < k))
  if i < k then pure (.next (i + 1)) else pure (.exit i)

#guard (loop 10 (badBody 3) () 0).run' Oracle.zero matches .error (.failed 1)

/-- The wrong assert fails, so no invariant proves the loop safe. -/
theorem bad_not_holds :
    ¬ Holds (loop 10 (badBody 3) () 0) (fun _ _ => True) (fun e => e = .blocked) Oracle.zero
      .empty :=
  fun h => nomatch h.error (e := .failed 1) rfl

/-- info: 'SeaBed.Sea.Holds.loopFrom' does not depend on any axioms -/
#guard_msgs in #print axioms Holds.loopFrom
/-- info: 'SeaBed.Sea.Reach.loopFrom' does not depend on any axioms -/
#guard_msgs in #print axioms Reach.loopFrom
/-- info: 'SeaBed.Sea.Reach.head' does not depend on any axioms -/
#guard_msgs in #print axioms Reach.head
/-- info: 'SeaBed.Sea.holds_bind' does not depend on any axioms -/
#guard_msgs in #print axioms holds_bind
/-- info: 'SeaBed.Sea.holds_iff_run' does not depend on any axioms -/
#guard_msgs in #print axioms holds_iff_run
/--
info: 'SeaBed.Sea.triple_iff_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms triple_iff_holds
/--
info: 'SeaBed.Sea.safe_iff_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms safe_iff_holds
/-- info: 'SeaBed.Tests.Holds.count_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_holds

end SeaBed.Tests.Holds
