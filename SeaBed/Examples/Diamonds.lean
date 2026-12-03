-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Blocks

/-!
# A chain of diamonds, proved with join contracts

A chain of `k` diamonds has `2^k` paths. This file proves such chains safe
for `k = 4, 8, 12, 16` with one contract per join (`SeaBed.Shallow.Blocks`),
so that the proof of each block is done once and the number of
verification conditions (VCs) grows linearly in `k`.

The blocks are written as a generator would write them from the sea MLIR.
The diamonds are numbered from the end of the chain: diamond `i` is
followed by diamond `i - 1`, and diamond `1` halts. The chain of `k`
diamonds is the program that starts at diamond `k`, so the four programs
share their blocks and their contracts.

Diamond `i`, for `i > 1`:

```mlir
^head_i(%x : i16, %y : i16):
  %b = sea.nondet "nd_i16" [i] : i16
  %c10 = sea.const 10 : i16
  %c = sea.icmp ult, %b, %c10 : i16
  sea.cond_br %c, ^left_i, ^right_i
^left_i:
  %c1 = sea.const 1 : i16
  %x1 = sea.add %x, %c1 : i16
  %y1 = sea.sub %y, %c1 : i16
  sea.br ^join_i(%x1, %y1 : i16, i16)
^right_i:
  %x2 = sea.sub %x, %b : i16
  %y2 = sea.add %y, %b : i16
  sea.br ^join_i(%x2, %y2 : i16, i16)
^join_i(%u : i16, %v : i16):
  %s = sea.add %u, %v : i16
  %z = sea.const 0 : i16
  %e = sea.icmp eq, %s, %z : i16
  sea.assert %e
  sea.br ^head_{i-1}(%u, %v : i16, i16)
```

`^join_1` ends in `sea.halt` instead, and the program of `k` diamonds
has the entry block

```mlir
^entry:
  %z = sea.const 0 : i16
  sea.br ^head_k(%z, %z : i16, i16)
```

The two arms change `%x` and `%y` by opposite amounts, so their sum stays
`0`, and each join asserts it. The assert at a join is true only because
the assert at the join before it was: it depends on the whole history.

## How the generator writes it

* Each block is a `def`. `left_i` and `right_i` use `%x`, `%y` and `%b`
  from `^head_i`, which dominates them, so they take those values as
  parameters.
* Each join gets a contract `join_i_spec`, right after its definition.
  Its precondition is the default one: the join's leading assert,
  `u + v == 0`, copied from the block. Its proof covers the join's region:
  `join_i` itself and the diamond after it (`head`, `left`, `right` of
  `i - 1`), up to the next join, whose contract is used.
* The blocks come in an order where each block follows the blocks it
  branches to.

## Cost

Each join's region yields 3 VCs: its assert, and one edge into the next
join from each arm; the region of `^join_1` has only its assert. The
entry's region yields 2. Proving the chain of `k` diamonds therefore
takes `3k` VCs in `k + 1` proofs, where the
inlined proof takes `2^(k+1) - 2` VCs (one per assert on each branch of the unrolled tree of paths), for
example 510 at `k = 8`.
-/

set_option experimental.vcgen true

namespace SeaBed.Examples.Diamonds

open Std.WP Lean.Order

/-! ## Diamond 1 -/

/-- `^join_1(%u, %v)`: assert that `u + v = 0`, then halt. -/
def join1 (u v : BitVec 16) : Sea Unit := do
  Sea.check 1 (u + v == 0)
  pure ()

/-- The contract of `^join_1`: the default precondition, its own assert. -/
theorem join1_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join1 u v) := by
  vcgen [join1]
  all_goals grind

/-- `^left_1`: add 1 to `x`, subtract 1 from `y`. -/
def left1 (x y : BitVec 16) : Sea Unit := join1 (x + 1) (y - 1)

/-- `^right_1`: subtract `b` from `x`, add it to `y`. -/
def right1 (x y b : BitVec 16) : Sea Unit := join1 (x - b) (y + b)

/-- `^head_1(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head1 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 1
  if b < 10 then left1 x y else right1 x y b

/-! ## Diamond 2 -/

/-- `^join_2(%u, %v)`: assert that `u + v = 0`, then go to diamond 1. -/
def join2 (u v : BitVec 16) : Sea Unit := do
  Sea.check 2 (u + v == 0)
  head1 u v

/-- The contract of `^join_2`: the default precondition, its own assert. -/
theorem join2_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join2 u v) := by
  vcgen [join2, head1, left1, right1, join1_spec]
  all_goals grind

/-- `^left_2`: add 1 to `x`, subtract 1 from `y`. -/
def left2 (x y : BitVec 16) : Sea Unit := join2 (x + 1) (y - 1)

/-- `^right_2`: subtract `b` from `x`, add it to `y`. -/
def right2 (x y b : BitVec 16) : Sea Unit := join2 (x - b) (y + b)

/-- `^head_2(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head2 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 2
  if b < 10 then left2 x y else right2 x y b

/-! ## Diamond 3 -/

/-- `^join_3(%u, %v)`: assert that `u + v = 0`, then go to diamond 2. -/
def join3 (u v : BitVec 16) : Sea Unit := do
  Sea.check 3 (u + v == 0)
  head2 u v

/-- The contract of `^join_3`: the default precondition, its own assert. -/
theorem join3_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join3 u v) := by
  vcgen [join3, head2, left2, right2, join2_spec]
  all_goals grind

/-- `^left_3`: add 1 to `x`, subtract 1 from `y`. -/
def left3 (x y : BitVec 16) : Sea Unit := join3 (x + 1) (y - 1)

/-- `^right_3`: subtract `b` from `x`, add it to `y`. -/
def right3 (x y b : BitVec 16) : Sea Unit := join3 (x - b) (y + b)

/-- `^head_3(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head3 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 3
  if b < 10 then left3 x y else right3 x y b

/-! ## Diamond 4 -/

/-- `^join_4(%u, %v)`: assert that `u + v = 0`, then go to diamond 3. -/
def join4 (u v : BitVec 16) : Sea Unit := do
  Sea.check 4 (u + v == 0)
  head3 u v

/-- The contract of `^join_4`: the default precondition, its own assert. -/
theorem join4_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join4 u v) := by
  vcgen [join4, head3, left3, right3, join3_spec]
  all_goals grind

/-- `^left_4`: add 1 to `x`, subtract 1 from `y`. -/
def left4 (x y : BitVec 16) : Sea Unit := join4 (x + 1) (y - 1)

/-- `^right_4`: subtract `b` from `x`, add it to `y`. -/
def right4 (x y b : BitVec 16) : Sea Unit := join4 (x - b) (y + b)

/-- `^head_4(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head4 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 4
  if b < 10 then left4 x y else right4 x y b

/-! ## Diamond 5 -/

/-- `^join_5(%u, %v)`: assert that `u + v = 0`, then go to diamond 4. -/
def join5 (u v : BitVec 16) : Sea Unit := do
  Sea.check 5 (u + v == 0)
  head4 u v

/-- The contract of `^join_5`: the default precondition, its own assert. -/
theorem join5_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join5 u v) := by
  vcgen [join5, head4, left4, right4, join4_spec]
  all_goals grind

/-- `^left_5`: add 1 to `x`, subtract 1 from `y`. -/
def left5 (x y : BitVec 16) : Sea Unit := join5 (x + 1) (y - 1)

/-- `^right_5`: subtract `b` from `x`, add it to `y`. -/
def right5 (x y b : BitVec 16) : Sea Unit := join5 (x - b) (y + b)

/-- `^head_5(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head5 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 5
  if b < 10 then left5 x y else right5 x y b

/-! ## Diamond 6 -/

/-- `^join_6(%u, %v)`: assert that `u + v = 0`, then go to diamond 5. -/
def join6 (u v : BitVec 16) : Sea Unit := do
  Sea.check 6 (u + v == 0)
  head5 u v

/-- The contract of `^join_6`: the default precondition, its own assert. -/
theorem join6_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join6 u v) := by
  vcgen [join6, head5, left5, right5, join5_spec]
  all_goals grind

/-- `^left_6`: add 1 to `x`, subtract 1 from `y`. -/
def left6 (x y : BitVec 16) : Sea Unit := join6 (x + 1) (y - 1)

/-- `^right_6`: subtract `b` from `x`, add it to `y`. -/
def right6 (x y b : BitVec 16) : Sea Unit := join6 (x - b) (y + b)

/-- `^head_6(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head6 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 6
  if b < 10 then left6 x y else right6 x y b

/-! ## Diamond 7 -/

/-- `^join_7(%u, %v)`: assert that `u + v = 0`, then go to diamond 6. -/
def join7 (u v : BitVec 16) : Sea Unit := do
  Sea.check 7 (u + v == 0)
  head6 u v

/-- The contract of `^join_7`: the default precondition, its own assert. -/
theorem join7_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join7 u v) := by
  vcgen [join7, head6, left6, right6, join6_spec]
  all_goals grind

/-- `^left_7`: add 1 to `x`, subtract 1 from `y`. -/
def left7 (x y : BitVec 16) : Sea Unit := join7 (x + 1) (y - 1)

/-- `^right_7`: subtract `b` from `x`, add it to `y`. -/
def right7 (x y b : BitVec 16) : Sea Unit := join7 (x - b) (y + b)

/-- `^head_7(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head7 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 7
  if b < 10 then left7 x y else right7 x y b

/-! ## Diamond 8 -/

/-- `^join_8(%u, %v)`: assert that `u + v = 0`, then go to diamond 7. -/
def join8 (u v : BitVec 16) : Sea Unit := do
  Sea.check 8 (u + v == 0)
  head7 u v

/-- The contract of `^join_8`: the default precondition, its own assert. -/
theorem join8_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join8 u v) := by
  vcgen [join8, head7, left7, right7, join7_spec]
  all_goals grind

/-- `^left_8`: add 1 to `x`, subtract 1 from `y`. -/
def left8 (x y : BitVec 16) : Sea Unit := join8 (x + 1) (y - 1)

/-- `^right_8`: subtract `b` from `x`, add it to `y`. -/
def right8 (x y b : BitVec 16) : Sea Unit := join8 (x - b) (y + b)

/-- `^head_8(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head8 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 8
  if b < 10 then left8 x y else right8 x y b

/-! ## Diamond 9 -/

/-- `^join_9(%u, %v)`: assert that `u + v = 0`, then go to diamond 8. -/
def join9 (u v : BitVec 16) : Sea Unit := do
  Sea.check 9 (u + v == 0)
  head8 u v

/-- The contract of `^join_9`: the default precondition, its own assert. -/
theorem join9_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join9 u v) := by
  vcgen [join9, head8, left8, right8, join8_spec]
  all_goals grind

/-- `^left_9`: add 1 to `x`, subtract 1 from `y`. -/
def left9 (x y : BitVec 16) : Sea Unit := join9 (x + 1) (y - 1)

/-- `^right_9`: subtract `b` from `x`, add it to `y`. -/
def right9 (x y b : BitVec 16) : Sea Unit := join9 (x - b) (y + b)

/-- `^head_9(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head9 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 9
  if b < 10 then left9 x y else right9 x y b

/-! ## Diamond 10 -/

/-- `^join_10(%u, %v)`: assert that `u + v = 0`, then go to diamond 9. -/
def join10 (u v : BitVec 16) : Sea Unit := do
  Sea.check 10 (u + v == 0)
  head9 u v

/-- The contract of `^join_10`: the default precondition, its own assert. -/
theorem join10_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join10 u v) := by
  vcgen [join10, head9, left9, right9, join9_spec]
  all_goals grind

/-- `^left_10`: add 1 to `x`, subtract 1 from `y`. -/
def left10 (x y : BitVec 16) : Sea Unit := join10 (x + 1) (y - 1)

/-- `^right_10`: subtract `b` from `x`, add it to `y`. -/
def right10 (x y b : BitVec 16) : Sea Unit := join10 (x - b) (y + b)

/-- `^head_10(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head10 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 10
  if b < 10 then left10 x y else right10 x y b

/-! ## Diamond 11 -/

/-- `^join_11(%u, %v)`: assert that `u + v = 0`, then go to diamond 10. -/
def join11 (u v : BitVec 16) : Sea Unit := do
  Sea.check 11 (u + v == 0)
  head10 u v

/-- The contract of `^join_11`: the default precondition, its own assert. -/
theorem join11_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join11 u v) := by
  vcgen [join11, head10, left10, right10, join10_spec]
  all_goals grind

/-- `^left_11`: add 1 to `x`, subtract 1 from `y`. -/
def left11 (x y : BitVec 16) : Sea Unit := join11 (x + 1) (y - 1)

/-- `^right_11`: subtract `b` from `x`, add it to `y`. -/
def right11 (x y b : BitVec 16) : Sea Unit := join11 (x - b) (y + b)

/-- `^head_11(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head11 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 11
  if b < 10 then left11 x y else right11 x y b

/-! ## Diamond 12 -/

/-- `^join_12(%u, %v)`: assert that `u + v = 0`, then go to diamond 11. -/
def join12 (u v : BitVec 16) : Sea Unit := do
  Sea.check 12 (u + v == 0)
  head11 u v

/-- The contract of `^join_12`: the default precondition, its own assert. -/
theorem join12_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join12 u v) := by
  vcgen [join12, head11, left11, right11, join11_spec]
  all_goals grind

/-- `^left_12`: add 1 to `x`, subtract 1 from `y`. -/
def left12 (x y : BitVec 16) : Sea Unit := join12 (x + 1) (y - 1)

/-- `^right_12`: subtract `b` from `x`, add it to `y`. -/
def right12 (x y b : BitVec 16) : Sea Unit := join12 (x - b) (y + b)

/-- `^head_12(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head12 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 12
  if b < 10 then left12 x y else right12 x y b

/-! ## Diamond 13 -/

/-- `^join_13(%u, %v)`: assert that `u + v = 0`, then go to diamond 12. -/
def join13 (u v : BitVec 16) : Sea Unit := do
  Sea.check 13 (u + v == 0)
  head12 u v

/-- The contract of `^join_13`: the default precondition, its own assert. -/
theorem join13_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join13 u v) := by
  vcgen [join13, head12, left12, right12, join12_spec]
  all_goals grind

/-- `^left_13`: add 1 to `x`, subtract 1 from `y`. -/
def left13 (x y : BitVec 16) : Sea Unit := join13 (x + 1) (y - 1)

/-- `^right_13`: subtract `b` from `x`, add it to `y`. -/
def right13 (x y b : BitVec 16) : Sea Unit := join13 (x - b) (y + b)

/-- `^head_13(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head13 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 13
  if b < 10 then left13 x y else right13 x y b

/-! ## Diamond 14 -/

/-- `^join_14(%u, %v)`: assert that `u + v = 0`, then go to diamond 13. -/
def join14 (u v : BitVec 16) : Sea Unit := do
  Sea.check 14 (u + v == 0)
  head13 u v

/-- The contract of `^join_14`: the default precondition, its own assert. -/
theorem join14_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join14 u v) := by
  vcgen [join14, head13, left13, right13, join13_spec]
  all_goals grind

/-- `^left_14`: add 1 to `x`, subtract 1 from `y`. -/
def left14 (x y : BitVec 16) : Sea Unit := join14 (x + 1) (y - 1)

/-- `^right_14`: subtract `b` from `x`, add it to `y`. -/
def right14 (x y b : BitVec 16) : Sea Unit := join14 (x - b) (y + b)

/-- `^head_14(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head14 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 14
  if b < 10 then left14 x y else right14 x y b

/-! ## Diamond 15 -/

/-- `^join_15(%u, %v)`: assert that `u + v = 0`, then go to diamond 14. -/
def join15 (u v : BitVec 16) : Sea Unit := do
  Sea.check 15 (u + v == 0)
  head14 u v

/-- The contract of `^join_15`: the default precondition, its own assert. -/
theorem join15_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join15 u v) := by
  vcgen [join15, head14, left14, right14, join14_spec]
  all_goals grind

/-- `^left_15`: add 1 to `x`, subtract 1 from `y`. -/
def left15 (x y : BitVec 16) : Sea Unit := join15 (x + 1) (y - 1)

/-- `^right_15`: subtract `b` from `x`, add it to `y`. -/
def right15 (x y b : BitVec 16) : Sea Unit := join15 (x - b) (y + b)

/-- `^head_15(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head15 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 15
  if b < 10 then left15 x y else right15 x y b

/-! ## Diamond 16 -/

/-- `^join_16(%u, %v)`: assert that `u + v = 0`, then go to diamond 15. -/
def join16 (u v : BitVec 16) : Sea Unit := do
  Sea.check 16 (u + v == 0)
  head15 u v

/-- The contract of `^join_16`: the default precondition, its own assert. -/
theorem join16_spec (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join16 u v) := by
  vcgen [join16, head15, left15, right15, join15_spec]
  all_goals grind

/-- `^left_16`: add 1 to `x`, subtract 1 from `y`. -/
def left16 (x y : BitVec 16) : Sea Unit := join16 (x + 1) (y - 1)

/-- `^right_16`: subtract `b` from `x`, add it to `y`. -/
def right16 (x y b : BitVec 16) : Sea Unit := join16 (x - b) (y + b)

/-- `^head_16(%x, %y)`: choose `b` and branch on `b <u 10`. -/
def head16 (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 16
  if b < 10 then left16 x y else right16 x y b

/-! ## The programs and their safety -/

/-- The chain of 4 diamonds. -/
def chain4 : Sea Unit := head4 0 0

theorem chain4_safe : Sea.Safe chain4 := by
  vcgen [chain4, head4, left4, right4, join4_spec]
  all_goals grind

/-- The chain of 8 diamonds. -/
def chain8 : Sea Unit := head8 0 0

theorem chain8_safe : Sea.Safe chain8 := by
  vcgen [chain8, head8, left8, right8, join8_spec]
  all_goals grind

/-- The chain of 12 diamonds. -/
def chain12 : Sea Unit := head12 0 0

theorem chain12_safe : Sea.Safe chain12 := by
  vcgen [chain12, head12, left12, right12, join12_spec]
  all_goals grind

/-- The chain of 16 diamonds. -/
def chain16 : Sea Unit := head16 0 0

theorem chain16_safe : Sea.Safe chain16 := by
  vcgen [chain16, head16, left16, right16, join16_spec]
  all_goals grind

/-! ## Runs

`oracleAlt` takes the left arm at odd diamonds and the right arm, with
`b = 1000`, at even ones. The chain of 16 halts on it. A variant of the
chain of 2 diamonds whose right arm forgets to add `b` to `y` fails its
assert at `^join_2` on the same oracle. -/

/-- Left arm at odd sites, `b = 1000` at even sites. -/
def oracleAlt : Oracle :=
  .ofFlat (fun s w => if s % 2 = 1 then BitVec.ofNat w 3 else BitVec.ofNat w 1000)
    (fun _ _ _ => 0)

/-- info: "halted" -/
#guard_msgs in #eval chain16.status oracleAlt

/-- A wrong `^right_2` that does not add `b` to `y`. -/
def right2Bad (x y b : BitVec 16) : Sea Unit := join2 (x - b) y

/-- `^head_2` branching to the wrong right arm. -/
def head2Bad (x y : BitVec 16) : Sea Unit := do
  let b ← Sea.nondet 16 2
  if b < 10 then left2 x y else right2Bad x y b

/-- The chain of 2 diamonds, with the wrong right arm in diamond 2. -/
def chainBad : Sea Unit := head2Bad 0 0

/-- info: "SeaBed.Outcome.failed 2" -/
#guard_msgs in #eval chainBad.status oracleAlt

theorem chainBad_unsafe : ¬ Sea.Safe chainBad := fun h =>
  Sea.no_failed_of_safe h oracleAlt .empty 2 rfl

/-! ## VC counts

The proofs below pin the number of VCs: `iterate n grind` closes exactly
`n` goals and `done` fails if any is left. A join's region has 3, while
the inlined chain of 2 diamonds already has 6 and the count doubles with
each diamond. -/

example (u v : BitVec 16) : Sea.SafeFrom ⌜u + v == 0⌝ (join8 u v) := by
  vcgen [join8, head7, left7, right7, join7_spec]
  iterate 3 grind
  done

example : Sea.Safe chain16 := by
  vcgen [chain16, head16, left16, right16, join16_spec]
  iterate 2 grind
  done

example : Sea.Safe (head2 0 0) := by
  vcgen [head2, left2, right2, join2, head1, left1, right1, join1]
  iterate 6 grind
  done

/-! ## Axioms -/

/-- info: 'SeaBed.Examples.Diamonds.chain4_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain4_safe

/-- info: 'SeaBed.Examples.Diamonds.chain8_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain8_safe

/-- info: 'SeaBed.Examples.Diamonds.chain12_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain12_safe

/-- info: 'SeaBed.Examples.Diamonds.chain16_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain16_safe

end SeaBed.Examples.Diamonds
