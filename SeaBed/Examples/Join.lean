-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Blocks

/-!
# A join reached with different arguments

A join block reached from two blocks that pass it different arguments,
proved with a join contract (`SeaBed.Shallow.Blocks`): first with the
default contract, then with the join's weakest precondition to show why
that is not the default, then a variant whose join needs a stronger
contract than the default.

```mlir
sea.program @join {
^entry:
  %x = sea.nondet "nd_u8" [0] : i8
  %c100 = sea.const 100 : i8
  %lt = sea.icmp ult, %x, %c100 : i8
  sea.cond_br %lt, ^a, ^b
^a:
  %c1 = sea.const 1 : i8
  %x1 = sea.add %x, %c1 : i8
  sea.br ^join(%x1 : i8)
^b:
  %c150 = sea.const 150 : i8
  %lt150 = sea.icmp ult, %x, %c150 : i8
  sea.assume %lt150
  %x2 = sea.sub %x, %c100 : i8
  sea.br ^join(%x2 : i8)
^join(%v : i8):
  %le = sea.icmp ule, %v, %c100 : i8
  sea.assert %le
  %c5 = sea.const 5 : i8
  %w = sea.add %v, %c5 : i8
  %c50 = sea.const 50 : i8
  %small = sea.icmp ult, %w, %c50 : i8
  sea.cond_br %small, ^c, ^exit
^c:
  %c106 = sea.const 106 : i8
  %ok = sea.icmp ult, %w, %c106 : i8
  sea.assert %ok
  sea.halt
^exit:
  sea.halt
}
```

`^join` is reached from `^a` with `x + 1` and from `^b` with `x - 100`.
Its first op is the assert `v ≤ 100`, so its default contract requires
`v ≤ 100`; `^c` and `^exit` have one predecessor each and belong to the
join's region.
-/

set_option experimental.vcgen true

namespace SeaBed.Examples.Join

open Std.WP Lean.Order

/-- `^c`: assert `w < 106`, then halt. -/
def c (w : BitVec 8) : Sea Unit := Sea.check 1 (w < 106)

/-- `^exit`: halt. -/
def exit : Sea Unit := pure ()

/-- `^join(%v)`: assert `v ≤ 100`, then branch on `v + 5 < 50`. -/
def join (v : BitVec 8) : Sea Unit := do
  Sea.check 0 (v ≤ 100)
  let w := v + 5
  if w < 50 then c w else exit

/-- The contract of `^join`: the default precondition, its leading
assert. The region is `^join`, `^c` and `^exit`. -/
theorem join_spec (v : BitVec 8) : Sea.SafeFrom ⌜v ≤ 100⌝ (join v) := by
  vcgen [join, c, exit]
  all_goals grind

/-- `^a`: go to `^join` with `x + 1`. -/
def a (x : BitVec 8) : Sea Unit := join (x + 1)

/-- `^b`: assume `x < 150`, go to `^join` with `x - 100`. -/
def b (x : BitVec 8) : Sea Unit := do
  Sea.assume (x < 150)
  join (x - 100)

/-- `^entry`: choose `x`, branch on `x < 100`. -/
def entry : Sea Unit := do
  let x ← Sea.nondet 8 0
  if x < 100 then a x else b x

/-- Every scalar is `n`. -/
def oracleN (n : Nat) : Oracle := .ofFlat (fun _ w => BitVec.ofNat w n) (fun _ _ _ => 0)

/-- info: "halted" -/
#guard_msgs in #eval entry.status (oracleN 7)
/-- info: "halted" -/
#guard_msgs in #eval entry.status (oracleN 120)
/-- info: "SeaBed.Outcome.blocked" -/
#guard_msgs in #eval entry.status (oracleN 200)

/-- Safety. The entry's region (`^entry`, `^a`, `^b`) gives three VCs:
`^a` and `^b` each establish the join's precondition for the argument
they pass, and `^b`'s assume may block. -/
theorem entry_safe : Sea.Safe entry := by
  vcgen [entry, a, b, join_spec]
  all_goals grind

/-! ## The weakest precondition as the contract

`Sea.safeFrom_wpSafe` gives `^join` a contract for free. The entry's
proof then asks for `Sea.wpSafe (join v)` at the argument each
predecessor passes, and proving that means unfolding `join` there: the
join is verified once per predecessor, as if it had been inlined. -/

/-- The free contract of `^join`. -/
theorem join_spec_wp (v : BitVec 8) : Sea.SafeFrom (Sea.wpSafe (join v)) (join v) :=
  Sea.safeFrom_wpSafe _

theorem entry_safe_wp : Sea.Safe entry := by
  vcgen [entry, a, b, join_spec_wp]
  all_goals first
    | (simp only [Sea.wpSafe]; vcgen [join, c, exit]; all_goals grind)
    | grind

/-! ## A join that needs a stronger contract

In this variant `^join` chooses a nondet value before it asserts
`v ≤ 100`. The default precondition stops at the nondet, so it is `True`,
and with it the join's region cannot be proved: `^join` with `v = 200` is
not safe. The contract is strengthened by hand to `v ≤ 100`, and the rest
of the proof is unchanged. -/

/-- `^join(%v)` of the variant: choose `n`, and assert `v ≤ 100` only
when `n < 3`. -/
def joinLate (v : BitVec 8) : Sea Unit := do
  let n ← Sea.nondet 8 1
  if n < 3 then Sea.check 0 (v ≤ 100) else pure ()

/-- The default contract `True` does not hold. -/
theorem joinLate_default_fails : ¬ Sea.SafeFrom (fun _ _ => True) (joinLate 200) :=
  fun h => Sea.no_failed_of_safe h (oracleN 0) .empty 0 rfl

/-- The strengthened contract. -/
theorem joinLate_spec (v : BitVec 8) : Sea.SafeFrom ⌜v ≤ 100⌝ (joinLate v) := by
  vcgen [joinLate]
  all_goals grind

/-- `^a` of the variant. -/
def aLate (x : BitVec 8) : Sea Unit := joinLate (x + 1)

/-- `^b` of the variant. -/
def bLate (x : BitVec 8) : Sea Unit := do
  Sea.assume (x < 150)
  joinLate (x - 100)

/-- `^entry` of the variant. -/
def entryLate : Sea Unit := do
  let x ← Sea.nondet 8 0
  if x < 100 then aLate x else bLate x

theorem entryLate_safe : Sea.Safe entryLate := by
  vcgen [entryLate, aLate, bLate, joinLate_spec]
  all_goals grind

/-! ## Axioms -/

/-- info: 'SeaBed.Examples.Join.entry_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entry_safe

/-- info: 'SeaBed.Examples.Join.entry_safe_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entry_safe_wp

/-- info: 'SeaBed.Examples.Join.entryLate_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entryLate_safe

end SeaBed.Examples.Join
