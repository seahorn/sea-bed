-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Loop

/-!
# Counting loops, proved safe through their summaries

The program, in C terms:

    n := nondet();  i := 0;
    while (i < n) { b := nondet(); assert(i < n); if (b) i := i + 1; }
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
    %b = sea.nondet [4] : i1
    sea.assert %lt
    %c1 = sea.const 1 : i64
    %i1 = sea.add %i, %c1 : i64
    %i2 = sea.select %b, %i1, %i : i64
    sea.loop.next %i2 : i64
  ^out:
    sea.loop.exit 0 (%i : i64)
  }
^done(%i3: i64):
  %eq = sea.icmp eq, %i3, %n : i64
  sea.assert %eq
  sea.halt
```

The state is `i`, the input is `n`, and the loop has one exit, so the
exit value is the final `i`. Each iteration reads its own bit `b`: site 4
at the context `[.iter k]` in iteration `k`. A run where `b` stays 0 does
not terminate, which safety allows. The invariant is `i ≤ n`. The summary
havocs `i` by a nondet read at site 1 under `[.summary]`; its one
iteration reads `b` at site 4 under `[.summary]`. The summary reads only
those two keys (`keys 4 1`), which is what lets it compose.

Three programs, each safe at every fuel (partial correctness):

* `count`: the loop alone. `count_safe` proves the summarized program safe
  (`countSum_safe`: case analysis, no induction) and moves safety back
  along `count_refines`, built from `Sea.summary_refines` and
  `Sea.Refines.bind`.
* `count` again, through a summary whose exit has the postcondition
  `s0 ≤ i ∧ i = n` (`count_safe_post`): the summary continues with a fresh
  exit value read at site 8 under `[.summary]`, and the assert after the
  loop follows from the postcondition, which the summary asserts of the
  exit the iteration computes.
* `count2`: two such loops in sequence, the second counting to the
  first's result, each summarized with havoc and body sites of its own.
* `nest`: the loop nested in an outer loop of three iterations. The inner
  loop is summarized inside the outer body (at `[.iter j, .summary]`),
  `Sea.Refines.loop` lifts the refinement through the outer loop, and the
  outer loop is proved safe with the invariant `True`
  (`Sea.loopSafe_of_inductive`).
-/

namespace SeaBed.Examples.CountLoop

open SeaBed.Sea

/-! ## The loop and its summary -/

/-- One iteration: `i < n` reads a bit at site `bs`, asserts `i < n` and
continues with `i + 1` if the bit is 1, `i` otherwise; else the loop
exits with `i`. -/
def body (bs : Nat) (n i : BitVec 64) : Sea (LoopStep (BitVec 64) (BitVec 64)) :=
  if i < n then do
    let b ← Sea.nondet 1 bs
    Sea.check 1 (decide (i < n))
    pure (.next (if b = 1 then i + 1 else i))
  else pure (.exit i)

/-- The invariant. -/
def inv (n i : BitVec 64) : Prop := i ≤ n

instance (n i : BitVec 64) : Decidable (inv n i) := inferInstanceAs (Decidable (i ≤ n))

/-- The havoc of the state: a nondet read at site `hs`. -/
def havoc (hs : Nat) (_ : BitVec 64) : Sea (BitVec 64) := Sea.nondet 64 hs

/-- The keys one summarized iteration reads, relative to `[.summary]`. -/
def keys (bs hs : Nat) : Keys := (Keys.site bs).union (Keys.site hs)

theorem body_run'_eq (bs : Nat) (n i : BitVec 64) (v : Oracle) (t : ObjTable) :
    (body bs n i).run' v t =
      if i < n then .ok (.next (if v.scalar bs 1 = 1 then i + 1 else i), t)
      else .ok (.exit i, t) := by
  unfold body
  by_cases h : i < n <;> simp [h, run'_bind] <;> rfl

theorem body_keepsTable (bs : Nat) (n i : BitVec 64) : KeepsTable (body bs n i) := by
  intro o t a t' h
  rw [body_run'_eq] at h
  split at h <;> cases h <;> rfl

theorem body_dependsOn (bs : Nat) (n i : BitVec 64) : DependsOn (Keys.site bs) (body bs n i) := by
  intro o' o t ha
  have := (ha.2 [] bs fun h => h ⟨rfl, rfl⟩).1
  rw [body_run'_eq, body_run'_eq, Oracle.scalar, Oracle.scalar, this]

theorem havoc_dependsOn (hs : Nat) (n : BitVec 64) : DependsOn (Keys.site hs) (havoc hs n) := by
  intro o' o t ha
  have := (ha.2 [] hs fun h => h ⟨rfl, rfl⟩).1
  simp only [havoc, run'_nondet, Oracle.scalar, this]

theorem havocs (bs hs : Nat) (h : bs ≠ hs) :
    HavocsFrom inv (havoc hs) (body bs) (keys bs hs) :=
  havocsFrom_of_footprints (fun n i => body_dependsOn bs n i) (fun n => havoc_dependsOn hs n)
    (fun _ _ h1 h2 => h (h1.2.symm.trans h2.2))
    (fun _ s _ I _ => ⟨({ Oracle.zero with fp := I }).setScalar hs 64 s, rfl, by simp [havoc]⟩)

theorem summary_dependsOn' (bs hs : Nat) (site : Nat) (n : BitVec 64) :
    DependsOn ((keys bs hs).under [.summary]) (summary inv site (havoc hs) (body bs) n 0) :=
  summary_dependsOn
    (fun n i => (body_dependsOn bs n i).mono fun _ _ h h' => h (Or.inl h'))
    (fun n => (havoc_dependsOn hs n).mono fun _ _ h h' => h (Or.inr h')) n 0

/-- What the summary can do, on every oracle: exit with `n`, or block. -/
theorem summary_run (bs hs site : Nat) (n : BitVec 64) (v : Oracle) (t : ObjTable) :
    (summary inv site (havoc hs) (body bs) n 0).run' v t = .ok (n, t) ∨
      (summary inv site (havoc hs) (body bs) n 0).run' v t = .error .blocked := by
  have h0 : (0 : BitVec 64) ≤ n := by bv_omega
  simp only [summary, summaryIter, havoc, run'_bind, run'_check, run'_assume, run'_atCtx,
    run'_nondet, body_run'_eq, inv, h0, decide_true, ↓reduceIte]
  generalize (v.shift [.summary]).scalar hs 64 = i
  generalize (v.shift [.summary]).scalar bs 1 = b
  by_cases hi : i ≤ n <;> simp only [hi, decide_true, decide_false, ↓reduceIte]
  · by_cases hlt : i < n <;> simp only [hlt, ↓reduceIte]
    · have : (if b = 1 then i + 1 else i) ≤ n := by split <;> bv_omega
      simp only [this, decide_true]
      exact Or.inr rfl
    · have : i = n := by bv_omega
      subst this
      exact Or.inl rfl
  · exact Or.inr rfl

/-- The summary followed by the assert after the loop has no violation. -/
theorem summary_check_run (bs hs site site' : Nat) (n : BitVec 64) (v : Oracle) (t : ObjTable)
    (e : Outcome)
    (h : (summary inv site (havoc hs) (body bs) n 0 >>= fun i => Sea.check site' (i == n)).run' v t
      = .error e) : e = .blocked := by
  rw [run'_bind] at h
  rcases summary_run bs hs site n v t with hs' | hs' <;> rw [hs'] at h
  · simp at h
  · cases h; rfl

/-! ## One loop -/

/-- The program with the loop, cut after `fuel` iterations. -/
def count (fuel : Nat) : Sea Unit := do
  let n ← Sea.nondet 64 0
  let i ← Sea.loop fuel (body 4) n 0
  Sea.check 2 (i == n)

/-- The program with the loop summarized; the summary's asserts are
labelled 3. -/
def countSum : Sea Unit := do
  let n ← Sea.nondet 64 0
  let i ← Sea.summary inv 3 (havoc 1) (body 4) n 0
  Sea.check 2 (i == n)

/-- Every scalar is 5. -/
def oracle5 : Oracle := .ofFlat (fun _ w => BitVec.ofNat w 5) (fun _ _ _ => 0)

-- On `n = 5`, with every bit 1, the loop halts after five iterations; with
-- fuel 3 it is cut, which is `blocked`.
/-- info: "halted" -/
#guard_msgs in #eval (count 10).status oracle5
/-- info: "SeaBed.Outcome.blocked" -/
#guard_msgs in #eval (count 3).status oracle5

theorem countSum_safe : Sea.Safe countSum := by
  rw [safe_iff_run]
  intro o t e he
  simp only [countSum, run'_bind, run'_nondet] at he
  exact summary_check_run 4 1 3 2 _ o t e (by rw [run'_bind]; exact he)

theorem count_refines (fuel : Nat) :
    Refines (Keys.none.union (((keys 4 1).under [.summary]).union Keys.none))
      (count fuel) countSum :=
  (Refines.refl _).bind
    (fun n => (summary_refines (body_keepsTable 4) (havocs 4 1 (by decide)) fuel n 0).bind
      (fun _ => Refines.refl _) (Ignores.none _) (fun _ => Ignores.check _ _ _))
    (Ignores.nondet 64 0 (by simp [Keys.union, Keys.under, Keys.none]))
    (fun _ => Ignores.none _)

/-- The counting loop is safe at every fuel: partial correctness. -/
theorem count_safe (fuel : Nat) : Sea.Safe (count fuel) :=
  (count_refines fuel).safe countSum_safe

/-! ## One loop, with an exit postcondition

The same program, proved through a summary whose exit has the
postcondition `Post_0(n, s0, i) := s0 ≤ i ∧ i = n`. The summary asserts it
of the exit the summarized iteration computes, takes a fresh exit value
(a nondet read at site 8 under `[.summary]`) and assumes it, so the
assert after the loop follows from the postcondition alone. -/

/-- The exit postcondition: the loop leaves at `n`, not below `s0`. -/
def post (n s0 i : BitVec 64) : Prop := s0 ≤ i ∧ i = n

instance (n s0 i : BitVec 64) : Decidable (post n s0 i) :=
  inferInstanceAs (Decidable (s0 ≤ i ∧ i = n))

/-- The havoc of the exit value: a nondet read at site `es`. -/
def exitHavoc (es : Nat) (_ _ : BitVec 64) : Sea (BitVec 64) := Sea.nondet 64 es

/-- The keys one summarized iteration with the exit postcondition reads,
relative to `[.summary]`. -/
def keysPost (bs hs es : Nat) : Keys := (keys bs hs).union (Keys.site es)

theorem exitHavoc_dependsOn (es : Nat) (n i : BitVec 64) :
    DependsOn (Keys.site es) (exitHavoc es n i) :=
  havoc_dependsOn es n

theorem havocsPost (bs hs es : Nat) (h1 : bs ≠ hs) (h2 : bs ≠ es) (h3 : hs ≠ es) :
    HavocsFromPost inv (havoc hs) (fun _ => true) post (exitHavoc es) (body bs)
      (keysPost bs hs es) :=
  havocsFromPost_of_footprints (fun n i => body_dependsOn bs n i)
    (fun n => havoc_dependsOn hs n) (fun n i => exitHavoc_dependsOn es n i)
    (fun _ _ a b => h1 (a.2.symm.trans b.2)) (fun _ _ a b => h2 (a.2.symm.trans b.2))
    (fun _ _ a b => h3 (a.2.symm.trans b.2))
    (fun _ s _ I _ => ⟨({ Oracle.zero with fp := I }).setScalar hs 64 s, rfl, by simp [havoc]⟩)
    (fun _ _ e _ I _ _ => ⟨({ Oracle.zero with fp := I }).setScalar es 64 e, rfl,
      by simp [exitHavoc]⟩)

/-- What the summary with the postcondition can do, on every oracle:
exit with `n`, or block. Its exit value is the fresh one, and only the
postcondition says that it is `n`. -/
theorem summaryPost_run (bs hs es si ss se : Nat) (n : BitVec 64) (v : Oracle) (t : ObjTable) :
    (summaryPost inv si ss se (havoc hs) (fun _ => true) post (exitHavoc es) (body bs) n 0).run'
        v t = .ok (n, t) ∨
      (summaryPost inv si ss se (havoc hs) (fun _ => true) post (exitHavoc es) (body bs) n 0).run'
        v t = .error .blocked := by
  have h0 : (0 : BitVec 64) ≤ n := by bv_omega
  simp only [summaryPost, summaryIterPost, summaryExit, havoc, exitHavoc, run'_bind, run'_check,
    run'_assume, run'_atCtx, run'_nondet, body_run'_eq, inv, h0, decide_true, ↓reduceIte]
  generalize (v.shift [.summary]).scalar hs 64 = i
  generalize (v.shift [.summary]).scalar bs 1 = b
  by_cases hi : i ≤ n <;> simp only [hi, decide_true, decide_false, ↓reduceIte]
  · by_cases hlt : i < n <;> simp only [hlt, ↓reduceIte]
    · have : (if b = 1 then i + 1 else i) ≤ n := by split <;> bv_omega
      simp only [this, decide_true]
      exact Or.inr rfl
    · have : i = n := by bv_omega
      subst this
      have hp : post i 0 i := ⟨h0, rfl⟩
      simp only [run'_bind, run'_check, run'_nondet, run'_assume, hp, decide_true, ↓reduceIte]
      generalize (v.shift [.summary]).scalar es 64 = j
      by_cases hj : post i 0 j
      · simp only [hj, decide_true, ↓reduceIte]
        rw [hj.2]
        exact Or.inl rfl
      · simp only [hj, decide_false]
        exact Or.inr rfl
  · exact Or.inr rfl

/-- The program with the loop summarized with the exit postcondition; the
summary's asserts of Init, Step and Exit are labelled 3, 9 and 10. -/
def countPostSum : Sea Unit := do
  let n ← Sea.nondet 64 0
  let i ← Sea.summaryPost inv 3 9 10 (havoc 1) (fun _ => true) post (exitHavoc 8) (body 4) n 0
  Sea.check 2 (i == n)

theorem countPostSum_safe : Sea.Safe countPostSum := by
  rw [safe_iff_run]
  intro o t e he
  simp only [countPostSum, run'_bind, run'_nondet] at he
  rcases summaryPost_run 4 1 8 3 9 10 (o.scalar 0 64) o t with h | h <;> rw [h] at he
  · simp at he
  · cases he; rfl

theorem countPost_refines (fuel : Nat) :
    Refines (Keys.none.union (((keysPost 4 1 8).under [.summary]).union Keys.none))
      (count fuel) countPostSum :=
  (Refines.refl _).bind
    (fun n => (summaryPost_refines (body_keepsTable 4) (havocsPost 4 1 8 (by decide)
        (by decide) (by decide)) fuel n 0).bind
      (fun _ => Refines.refl _) (Ignores.none _) (fun _ => Ignores.check _ _ _))
    (Ignores.nondet 64 0 (by simp [Keys.union, Keys.under, Keys.none]))
    (fun _ => Ignores.none _)

/-- The counting loop is safe at every fuel, through the summary with the
exit postcondition. -/
theorem count_safe_post (fuel : Nat) : Sea.Safe (count fuel) :=
  (countPost_refines fuel).safe countPostSum_safe

/-! ## Two loops in sequence -/

/-- Two loops: the second counts to the first's result. The first reads
its bit at site 4, the second at site 5. -/
def count2 (fuel : Nat) : Sea Unit := do
  let n ← Sea.nondet 64 0
  let i ← Sea.loop fuel (body 4) n 0
  Sea.check 2 (i == n)
  let j ← Sea.loop fuel (body 5) i 0
  Sea.check 6 (j == i)

/-- Both loops summarized: the first havocs at site 1, the second at site
2, both under `[.summary]`. -/
def count2Sum : Sea Unit := do
  let n ← Sea.nondet 64 0
  let i ← Sea.summary inv 3 (havoc 1) (body 4) n 0
  Sea.check 2 (i == n)
  let j ← Sea.summary inv 7 (havoc 2) (body 5) i 0
  Sea.check 6 (j == i)

theorem count2Sum_safe : Sea.Safe count2Sum := by
  rw [safe_iff_run]
  intro o t e he
  simp only [count2Sum, run'_bind, run'_nondet] at he
  rcases summary_run 4 1 3 (o.scalar 0 64) o t with h | h <;> rw [h] at he
  · simp only [run'_check, beq_self_eq_true, ↓reduceIte] at he
    exact summary_check_run 5 2 7 6 _ o t e (by rw [run'_bind]; exact he)
  · cases he; rfl

/-- The witness keys of the two summaries are disjoint: sites 4 and 1 for
the first, 5 and 2 for the second. -/
theorem keys_disjoint {c : Ctx} {s : Nat} (h₁ : ((keys 4 1).under [.summary]) c s)
    (h₂ : ((keys 5 2).under [.summary]) c s) : False := by
  obtain ⟨_, -, h₁⟩ := h₁
  obtain ⟨_, -, h₂⟩ := h₂
  simp only [keys, Keys.union, Keys.site] at h₁ h₂
  omega

theorem count2_refines (fuel : Nat) :
    Refines (Keys.none.union (((keys 4 1).under [.summary]).union
        (Keys.none.union (((keys 5 2).under [.summary]).union Keys.none))))
      (count2 fuel) count2Sum := by
  refine (Refines.refl _).bind (fun n =>
    (summary_refines (body_keepsTable 4) (havocs 4 1 (by decide)) fuel n 0).bind (fun i =>
      (Refines.refl _).bind (fun _ =>
        (summary_refines (body_keepsTable 5) (havocs 5 2 (by decide)) fuel i 0).bind
          (fun _ => Refines.refl _) (Ignores.none _) (fun _ => Ignores.check _ _ _))
        (Ignores.check _ _ _) (fun _ => Ignores.none _))
      ?_ ?_)
    (Ignores.nondet 64 0 ?_) (fun _ => Ignores.none _)
  · -- The first summary ignores the second's witness keys.
    refine (summary_dependsOn' 4 1 3 n).mono ?_
    rintro c s (h | h | h) hk
    · exact h
    · exact keys_disjoint hk h
    · exact h
  · -- What follows the first summary ignores its witness keys.
    intro i
    refine Ignores.bind (Ignores.check _ _ _) fun _ =>
      Ignores.bind ((summary_dependsOn' 5 2 7 i).mono ?_) fun _ => Ignores.check _ _ _
    intro c s h hk
    exact keys_disjoint h hk
  · simp [Keys.union, Keys.under, Keys.none]

theorem count2_safe (fuel : Nat) : Sea.Safe (count2 fuel) :=
  (count2_refines fuel).safe count2Sum_safe

/-! ## A loop in a loop -/

/-- The outer body: three iterations, each running the counting loop and
asserting its result. The inner loop gets the outer loop's fuel. That is
enough: safety holds at every fuel, and a run whose loops terminate is
reached by any fuel at least as large as each loop needs, since more fuel
does not change an outcome other than `blocked`
(`Sea.loopFrom_fuel_mono`). -/
def outerBody (fuel : Nat) (n j : BitVec 64) : Sea (LoopStep (BitVec 64) (BitVec 64)) :=
  if j < 3 then do
    let i ← Sea.loop fuel (body 4) n 0
    Sea.check 2 (i == n)
    pure (.next (j + 1))
  else pure (.exit j)

/-- The outer body with the inner loop summarized. -/
def outerBodySum (n j : BitVec 64) : Sea (LoopStep (BitVec 64) (BitVec 64)) :=
  if j < 3 then do
    let i ← Sea.summary inv 3 (havoc 1) (body 4) n 0
    Sea.check 2 (i == n)
    pure (.next (j + 1))
  else pure (.exit j)

def nest (fuel : Nat) : Sea (BitVec 64) := do
  let n ← Sea.nondet 64 0
  Sea.loop fuel (outerBody fuel) n 0

def nestSum (fuel : Nat) : Sea (BitVec 64) := do
  let n ← Sea.nondet 64 0
  Sea.loop fuel outerBodySum n 0

-- The inner loop of outer iteration `j` reads its bits at
-- `[.iter j, .iter k]`: with every bit 1 the program halts.
/-- info: "halted" -/
#guard_msgs in #eval (nest 10).status oracle5

theorem outerBody_refines (fuel : Nat) (n j : BitVec 64) :
    Refines ((keys 4 1).under [.summary]) (outerBody fuel n j) (outerBodySum n j) := by
  unfold outerBody outerBodySum
  split
  · refine ((summary_refines (body_keepsTable 4) (havocs 4 1 (by decide)) fuel n 0).bind
      (fun _ => Refines.refl _) (Ignores.none _)
      (fun _ => Ignores.bind (Ignores.check _ _ _) fun _ => Ignores.pure _ _)).mono ?_
    rintro c s (h | h)
    · exact h
    · exact h.elim
  · exact (Refines.refl _).mono fun _ _ h => h.elim

theorem outerBodySum_inductive (n : BitVec 64) : Inductive (fun _ _ => True) outerBodySum n := by
  intro v t j _
  refine ⟨fun e h => ?_, fun _ _ _ => trivial⟩
  unfold outerBodySum at h
  split at h
  · rw [run'_bind] at h
    rcases summary_run 4 1 3 n v t with hs | hs <;> rw [hs] at h
    · simp only [beq_self_eq_true] at h
      cases h
    · cases h; rfl
  · cases h

theorem nestSum_safe (fuel : Nat) : Sea.Safe (nestSum fuel) := by
  rw [safe_iff_run]
  intro o t e he
  simp only [nestSum, run'_bind, run'_nondet] at he
  exact (safe_iff_run.mp (loopSafe_of_inductive trivial (outerBodySum_inductive _) fuel)) o t e he

theorem nest_safe (fuel : Nat) : Sea.Safe (nest fuel) :=
  ((Refines.refl _).bind
    (fun n => Refines.loop (fun j => outerBody_refines fuel n j) fuel 0)
    (Ignores.nondet 64 0 (by simp [Keys.iters]))
    (fun _ => Ignores.none _)).safe (nestSum_safe fuel)

end SeaBed.Examples.CountLoop
