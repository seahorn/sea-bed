-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Loop

/-!
# A counting loop, proved safe through its summary

The program, in C terms:

    n := nondet();  i := 0;
    while (i < n) { assert(i < n); i := i + 1; }
    assert(i == n);

and in the planned `sea.loop` form (PureLoops.md, section 1; sea-mlir does
not implement the op yet):

```mlir
  %n = sea.nondet [0] : i64
  %c0 = sea.const 0 : i64
  sea.loop iter(%c0 : i64) ins(%n : i64) exits [^done] {
  ^head(%i: i64, %n_: i64):
    %lt = sea.icmp ult, %i, %n_ : i64
    sea.cond_br %lt, ^body, ^out
  ^body:
    sea.assert %lt
    %c1 = sea.const 1 : i64
    %i1 = sea.add %i, %c1 : i64
    sea.loop.next %i1 : i64
  ^out:
    sea.loop.exit 0 (%i : i64)
  }
^done(%i2: i64):
  %eq = sea.icmp eq, %i2, %n : i64
  sea.assert %eq
  sea.halt
```

The state is `i`, the input is `n`, and the loop has one exit, so the
exit value is the final `i`. The invariant is `i ≤ n`. The summary
havocs `i` by a nondet read at site 1 under `[.summary]`.

`count_safe` proves the program safe at every fuel, which is partial
correctness of the unbounded loop: it proves the summarized program safe
(`countSum_safe`, a few lines of bit-vector reasoning, no induction) and
applies `Sea.safe_of_summary_in`.
-/

namespace SeaBed.Examples.CountLoop

open SeaBed.Sea

/-- One iteration: `i < n` continues with `i + 1` after the assert, and
otherwise the loop exits with `i`. -/
def body (n i : BitVec 64) : Sea (LoopStep (BitVec 64) (BitVec 64)) :=
  if i < n then do
    Sea.check 1 (decide (i < n))
    pure (.next (i + 1))
  else pure (.exit i)

/-- The program with the loop, cut after `fuel` iterations. -/
def count (fuel : Nat) : Sea Unit := do
  let n ← Sea.nondet 64 0
  let i ← Sea.loop fuel body n 0
  Sea.check 2 (i == n)

/-- The invariant. -/
def inv (n i : BitVec 64) : Prop := i ≤ n

instance (n i : BitVec 64) : Decidable (inv n i) := inferInstanceAs (Decidable (i ≤ n))

/-- The havoc of the state: a nondet read at site 1. -/
def havoc : Sea (BitVec 64) := Sea.nondet 64 1

/-- The program with the loop summarized; the summary's asserts are
labelled 3. -/
def countSum : Sea Unit := do
  let n ← Sea.nondet 64 0
  let i ← Sea.summary inv 3 havoc body n 0
  Sea.check 2 (i == n)

/-! ## Runs

On `n = 5` the loop halts after five iterations; with fuel 3 it is cut,
which is `blocked`. -/

/-- Every scalar is 5. -/
def oracle5 : Oracle := .ofFlat (fun _ w => BitVec.ofNat w 5) (fun _ _ _ => 0)

/-- info: "halted" -/
#guard_msgs in #eval (count 10).status oracle5
/-- info: "SeaBed.Outcome.blocked" -/
#guard_msgs in #eval (count 3).status oracle5

/-! ## The proof -/

/-- The body reads no input, so every oracle runs it the same way. -/
theorem body_run' (n i : BitVec 64) (v v' : Oracle) (t : ObjTable) :
    (body n i).run' v' t = (body n i).run' v t := by
  unfold body; split <;> rfl

theorem body_keepsTable (n i : BitVec 64) : KeepsTable (body n i) := by
  intro o t a t' h
  unfold body at h
  split at h
  · simp only [run'_bind, run'_check, *, decide_true, ↓reduceIte, run'_pure] at h
    cases h; rfl
  · cases h; rfl

theorem havocs : Havocs havoc body :=
  fun v _ s => ⟨v.setScalar 1 64 s, by simp [havoc, Sea.nondet, Sea.run', ReaderT.run,
    StateT.run, Oracle.scalar_setScalar], fun n i t => body_run' n i v _ t⟩

theorem body_run'_eq (n i : BitVec 64) (v : Oracle) (t : ObjTable) :
    (body n i).run' v t = if i < n then .ok (.next (i + 1), t) else .ok (.exit i, t) := by
  unfold body
  by_cases h : i < n <;> simp [h] <;> rfl

theorem countSum_safe : Sea.Safe countSum := by
  rw [safe_iff_run]
  intro o t e he
  simp only [countSum, summary, summaryIter, havoc, run'_bind, run'_check, run'_assume,
    run'_atCtx, body_run'_eq] at he
  simp only [Sea.nondet, Sea.run', ReaderT.run, StateT.run] at he
  generalize o.scalar 0 64 = n at he
  generalize (o.shift [.summary]).scalar 1 64 = i at he
  have h0 : (0 : BitVec 64) ≤ n := by bv_omega
  simp only [inv, h0, decide_true, ↓reduceIte] at he
  by_cases hi : i ≤ n <;> simp only [hi, decide_true, decide_false, ↓reduceIte] at he
  · by_cases hlt : i < n <;> simp only [hlt, ↓reduceIte] at he
    · have : i + 1 ≤ n := by bv_omega
      simp only [this, decide_true] at he
      cases he; rfl
    · have : i = n := by bv_omega
      simp [this, pure, ReaderT.pure, StateT.pure, Except.pure] at he
  · cases he; rfl

/-- The counting loop is safe at every fuel: partial correctness. -/
theorem count_safe (fuel : Nat) : Sea.Safe (count fuel) :=
  safe_of_summary_in (inv := inv) (site := 3) (havoc := havoc) (Sea.nondet 64 0)
    (fun n i => Sea.check 2 (i == n)) id (fun _ => 0) body_keepsTable havocs
    (fun o' o t h => by
      have := (h [] (by simp)).1
      simp only [Sea.nondet, Sea.run', ReaderT.run, StateT.run, Oracle.scalar, this])
    (fun _ _ _ _ _ _ => rfl) countSum_safe fuel

end SeaBed.Examples.CountLoop
