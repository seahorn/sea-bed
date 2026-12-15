-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Holds

/-!
# Claims over an index box: `sea.box.all`

sea-mlir's `sea.box.all` (docs/design/BoxAll.md at sea-mlir 067e18ac) is
the conjunction of a body over a box of one or two `i64` indices:

    %ok = sea.box.all (%i, %j) = (lo1, lo2) to (%ub1, %ub2) step (s1, s2) { ... }

Dimension `d` ranges over `k = lo + step * t` for `t = 0, …, N - 1`, with
the trip count

    N = 0                              if ub <=u lo
    N = (ub - lo - 1) /u step + 1      otherwise

(`Sea.boxTrips`): unsigned, the upper bound exclusive, no wrap. `lo` is a
constant in `[0, 2^63)`, `step` a constant in `[1, 2^63)`, `ub` an `i64`
value. The box is the product of the dimensions; the result is `true`
iff the body yields `true` at every index, and an empty box gives `true`.

## How sea-run evaluates it

sea-run's interpreter (`execBoxAll`, lib/Interp/Interpreter.cpp at
067e18ac) evaluates the body at every index of the box, row-major (the
last dimension fastest), with no short cut at a false index: an error of
the body at any index ends the run with that error, also after an index
that yielded `false`. `Sea.boxFrom` is this loop over the trip numbers
`t = 0, …, n - 1` of the flattened box, with the conjunction so far.

## The cut

sea-run counts one step per index and one per body op, and stops a run
after `--max-steps` steps (`status: step-limit`, a cut-off, not a
verdict). A box whose upper bound is a nondet can have up to `2^64`
indices (`2^128` in two dimensions), which no run can evaluate. Like a
`sea.loop` (`SeaBed.Shallow.Loop`), a box is therefore cut by a fuel:
`Sea.boxFrom body n fuel` evaluates at most `fuel` indices, and a box that
needs more ends the run `blocked` when it reaches the first index beyond
the fuel, not before: the indices before it run, and their errors are
reported as sea-run reports them. The deep embedding passes the loop
fuel (`sea-bed-run --loop-fuel`, default 1,000,000, sea-run's default
step limit); an index takes sea-run at least one step, so a box that
sea-run completes is not cut. The fuel does not matter once it covers
the box (`Sea.boxFrom_fuel_enough`): at every fuel of at least the
number of indices left, the box is the conjunction above.

Compiled, `boxFrom` runs as the tail-recursive `Sea.boxFromTR` (the
`csimp` lemma `Sea.boxFrom_eq_boxFromRun`).

## The box rule

`Sea.Holds.boxFrom` is the rule of the program logic
(`SeaBed.Shallow.Holds`) for a box, as `Sea.Holds.loopFrom` is for a
loop: an invariant over the trip number, the conjunction so far and the
table, an obligation on one trip stated as `Sea.Holds`, and the fuel cut
as the outcome `blocked`. `Sea.BoxReach` is its strongest invariant, the
trips the box reaches, and `Sea.BoxReach.head` puts the invariant at each
of them. A box is not a loop: its fuel runs out only before a trip that
exists, and its trips all run in the context of the box, so it has a
rule of its own and is not defined through `Sea.loopFrom`.
-/

namespace SeaBed

namespace Sea

/-- The trip count of one dimension of a box: `0` if `ub ≤ lo`
(unsigned), else `(ub - lo - 1) / step + 1` (sea-mlir's `boxTripCount`,
include/sea/Dialect/Sea/Semantics.h at 067e18ac). -/
def boxTrips (lo step ub : BitVec 64) : Nat :=
  if ub.ule lo then 0 else (ub - lo - 1).toNat / step.toNat + 1

/-- The index of trip `t` of a dimension: `lo + step * t`. Below the trip
count it does not wrap. -/
def boxIndex (lo step : BitVec 64) (t : Nat) : BitVec 64 :=
  lo + step * BitVec.ofNat 64 t

/-- The box from trip `k` of `n`, with the conjunction `acc` of the trips
before: `body k`, then the trips after it, at most `fuel` of them. A box
that needs more than `fuel` trips ends `blocked` at the first trip beyond
the fuel. -/
def boxFrom (body : Nat → Sea Bool) (n : Nat) : (fuel k : Nat) → Bool → Sea Bool
  | 0, k, acc => if k < n then fun _ _ => .error .blocked else pure acc
  | fuel + 1, k, acc =>
    if k < n then body k >>= fun b => boxFrom body n fuel (k + 1) (acc && b) else pure acc

/-- `sea.box.all` of one dimension, at most `fuel` indices. -/
def boxAll1 (fuel : Nat) (lo step ub : BitVec 64) (f : BitVec 64 → Sea Bool) : Sea Bool :=
  boxFrom (fun t => f (boxIndex lo step t)) (boxTrips lo step ub) fuel 0 true

/-- `sea.box.all` of two dimensions, row-major (the second dimension
fastest), at most `fuel` indices. -/
def boxAll2 (fuel : Nat) (lo1 step1 ub1 lo2 step2 ub2 : BitVec 64)
    (f : BitVec 64 → BitVec 64 → Sea Bool) : Sea Bool :=
  boxFrom (fun t => f (boxIndex lo1 step1 (t / boxTrips lo2 step2 ub2))
      (boxIndex lo2 step2 (t % boxTrips lo2 step2 ub2)))
    (boxTrips lo1 step1 ub1 * boxTrips lo2 step2 ub2) fuel 0 true

/-! ## Lemmas -/

/-- Past the last trip, the box is the conjunction so far. -/
theorem boxFrom_done (body : Nat → Sea Bool) {n k : Nat} (h : n ≤ k) (fuel : Nat)
    (acc : Bool) : boxFrom body n fuel k acc = pure acc := by
  cases fuel <;> simp [boxFrom, Nat.not_lt.mpr h]

/-- One trip: the body at trip `k`, then the trips after it. -/
theorem boxFrom_step (body : Nat → Sea Bool) {n k : Nat} (h : k < n) (fuel : Nat)
    (acc : Bool) : boxFrom body n (fuel + 1) k acc =
      (body k >>= fun b => boxFrom body n fuel (k + 1) (acc && b)) := by
  simp [boxFrom, h]

/-- Out of fuel before the last trip, the box is cut. -/
theorem boxFrom_cut (body : Nat → Sea Bool) {n k : Nat} (h : k < n) (acc : Bool) :
    boxFrom body n 0 k acc = fun _ _ => .error .blocked := by
  simp [boxFrom, h]

/-- The fuel does not matter once it covers the trips left: the box is then
the conjunction over all of them, never cut. It relates the runs at two
fuels, so it does its own induction on the fuel; a box has no rule of
its own yet. -/
theorem boxFrom_fuel_enough (body : Nat → Sea Bool) (n : Nat) :
    ∀ (fuel fuel' k : Nat) (acc : Bool), n - k ≤ fuel → n - k ≤ fuel' →
      boxFrom body n fuel k acc = boxFrom body n fuel' k acc := by
  intro fuel
  induction fuel with
  | zero =>
    intro fuel' k acc h _
    rw [boxFrom_done body (by omega), boxFrom_done body (by omega)]
  | succ fuel ih =>
    intro fuel' k acc h h'
    by_cases hk : k < n
    · obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
      rw [boxFrom_step body hk, boxFrom_step body hk]
      congr 1
      funext b
      exact ih f' (k + 1) (acc && b) (by omega) (by omega)
    · rw [boxFrom_done body (by omega), boxFrom_done body (by omega)]

/-- An empty box is `true`. -/
theorem boxAll1_empty {lo step ub : BitVec 64} (h : boxTrips lo step ub = 0) (fuel : Nat)
    (f : BitVec 64 → Sea Bool) : boxAll1 fuel lo step ub f = pure true := by
  simp only [boxAll1]
  exact boxFrom_done _ (by omega) fuel true

/-- A box of two dimensions is empty, and `true`, when one of them is. -/
theorem boxAll2_empty {lo1 step1 ub1 lo2 step2 ub2 : BitVec 64}
    (h : boxTrips lo1 step1 ub1 = 0 ∨ boxTrips lo2 step2 ub2 = 0) (fuel : Nat)
    (f : BitVec 64 → BitVec 64 → Sea Bool) :
    boxAll2 fuel lo1 step1 ub1 lo2 step2 ub2 f = pure true := by
  simp only [boxAll2]
  apply boxFrom_done
  rcases h with h | h <;> simp [h]

/-- The first index of a non-empty box of one dimension: the body at
`lo`, then the box from the next trip. -/
theorem boxAll1_first {lo step ub : BitVec 64} (h : 0 < boxTrips lo step ub) (fuel : Nat)
    (f : BitVec 64 → Sea Bool) : boxAll1 (fuel + 1) lo step ub f =
      (f lo >>= fun b => boxFrom (fun t => f (boxIndex lo step t)) (boxTrips lo step ub)
        fuel 1 b) := by
  simp only [boxAll1, boxFrom_step _ h, Bool.true_and]
  simp [boxIndex]

/-- No trip, no box: `ub ≤ lo` (unsigned) is an empty dimension. -/
theorem boxTrips_eq_zero {lo step ub : BitVec 64} (h : ub.ule lo = true) :
    boxTrips lo step ub = 0 := by
  simp [boxTrips, h]

/-! ## The box rule -/

/-- **The box rule.** If every trip `k < n` from a point with the
invariant ends with the invariant at trip `k + 1` and the conjunction with
its value, or with an outcome in `Qe`, past the last trip the invariant
gives `Q` of the conjunction, and the fuel cut is allowed (`Qe .blocked`),
then the box from any point with the invariant ends with `Q` or `Qe`.
This is the one fuel induction over `Sea.boxFrom` for unary facts. -/
theorem Holds.boxFrom {body : Nat → Sea Bool} {n : Nat} {o : Oracle}
    {inv : Nat → Bool → ObjTable → Prop} {Q : Bool → ObjTable → Prop} {Qe : Outcome → Prop}
    (hstep : ∀ k acc t, inv k acc t → k < n →
      Holds (body k) (fun b t' => inv (k + 1) (acc && b) t') Qe o t)
    (hdone : ∀ k acc t, inv k acc t → n ≤ k → Q acc t)
    (hcut : Qe .blocked) :
    ∀ fuel k acc t, inv k acc t → Holds (Sea.boxFrom body n fuel k acc) Q Qe o t
  | 0, k, acc, t, h => by
    by_cases hk : k < n
    · rw [boxFrom_cut body hk]; exact hcut
    · rw [boxFrom_done body (by omega)]; exact Holds.pure (hdone k acc t h (by omega))
  | fuel + 1, k, acc, t, h => by
    by_cases hk : k < n
    · rw [boxFrom_step body hk]
      exact Holds.bind ((hstep k acc t h hk).mono
        (fun b t' hb => Holds.boxFrom hstep hdone hcut fuel (k + 1) (acc && b) t' hb)
        (fun _ he => he))
    · rw [boxFrom_done body (by omega)]; exact Holds.pure (hdone k acc t h (by omega))

/-- The trips a box reaches from trip `k0` with the conjunction `acc0`
and table `t0`, on oracle `o`: the start, and the next trip, conjunction
and table after a trip `k < n` from a reached one that ends normally.
The strongest invariant of the box; it does not depend on the fuel. -/
inductive BoxReach (body : Nat → Sea Bool) (n : Nat) (o : Oracle) (k0 : Nat) (acc0 : Bool)
    (t0 : ObjTable) : Nat → Bool → ObjTable → Prop
  /-- The start is reached. -/
  | start : BoxReach body n o k0 acc0 t0 k0 acc0 t0
  /-- A trip from a reached point that ends normally reaches the next. -/
  | next {k : Nat} {acc b : Bool} {t t' : ObjTable} : BoxReach body n o k0 acc0 t0 k acc t →
      k < n → (body k).run' o t = .ok (b, t') → BoxReach body n o k0 acc0 t0 (k + 1) (acc && b) t'

/-- **The invariant holds at every trip the box reaches**, when it holds
at the start and its obligation of the box rule holds. -/
theorem BoxReach.head {body : Nat → Sea Bool} {n : Nat} {o : Oracle} {k0 : Nat} {acc0 : Bool}
    {t0 : ObjTable} {inv : Nat → Bool → ObjTable → Prop} {Qe : Outcome → Prop}
    (hinit : inv k0 acc0 t0)
    (hstep : ∀ k acc t, inv k acc t → k < n →
      Holds (body k) (fun b t' => inv (k + 1) (acc && b) t') Qe o t)
    {k : Nat} {acc : Bool} {t : ObjTable} (h : BoxReach body n o k0 acc0 t0 k acc t) :
    inv k acc t := by
  induction h with
  | start => exact hinit
  | next _ hk hb ih => exact (hstep _ _ _ ih hk).ok hb

/-! ## The compiled loop -/

/-- `boxFrom` with the oracle and the object table as arguments, so that
the next trip is a tail call. -/
def boxFromTR (body : Nat → Sea Bool) (n : Nat) :
    (fuel k : Nat) → Bool → Oracle → ObjTable → Except Outcome (Bool × ObjTable)
  | 0, k, acc, _, t => if k < n then .error .blocked else .ok (acc, t)
  | fuel + 1, k, acc, o, t =>
    if k < n then
      match body k o t with
      | .ok (b, t') => boxFromTR body n fuel (k + 1) (acc && b) o t'
      | .error e => .error e
    else .ok (acc, t)

/-- `Sea`'s bind, applied. -/
theorem bind_apply {α β : Type} (x : Sea α) (f : α → Sea β) (o : Oracle) (t : ObjTable) :
    (x >>= f) o t = (match x o t with
      | .ok (a, t') => f a o t'
      | .error e => .error e) := by
  rcases h : x o t with e | ⟨a, t'⟩ <;>
    simp [h, bind, ReaderT.bind, StateT.bind, Except.bind]

/-- `boxFromTR` runs as `boxFrom`. It relates two implementations of the
box, so it does its own induction on the fuel. -/
theorem boxFromTR_eq (body : Nat → Sea Bool) (n : Nat) :
    ∀ (fuel k : Nat) (acc : Bool) (o : Oracle) (t : ObjTable),
      boxFromTR body n fuel k acc o t = boxFrom body n fuel k acc o t := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc o t
    by_cases hk : k < n <;> simp [boxFromTR, boxFrom, hk] <;> rfl
  | succ fuel ih =>
    intro k acc o t
    by_cases hk : k < n
    · simp only [boxFromTR, boxFrom, hk, ite_true, bind_apply]
      cases body k o t with
      | error e => rfl
      | ok r => obtain ⟨b, t'⟩ := r; exact ih ..
    · simp [boxFromTR, boxFrom, hk]; rfl

/-- `boxFromTR` as a computation of `Sea`. -/
def boxFromRun (body : Nat → Sea Bool) (n fuel k : Nat) (acc : Bool) : Sea Bool :=
  fun o t => boxFromTR body n fuel k acc o t

/-- The compiled code of `boxFrom` is the tail-recursive `boxFromTR`. -/
@[csimp] theorem boxFrom_eq_boxFromRun : @boxFrom = @boxFromRun := by
  funext body n fuel k acc o t
  exact (boxFromTR_eq body n fuel k acc o t).symm

end Sea

end SeaBed
