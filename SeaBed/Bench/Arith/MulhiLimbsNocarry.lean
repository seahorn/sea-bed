-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# mulhi_limbs_nocarry: `mulhi_limbs` without the carry out of the middle word

Property: as `mulhi_limbs`, with `hi = hh + (lh >> 32) + (hl >> 32)`.

Ground truth: FALSE. `mid` can reach `2^32`, and its carry is dropped.

Counterexample: `a = b = 2^64 - 1`: `mid = (2^32 - 2) + 1 + 1 = 2^32`, so
the carry is 1; the high word is `2^64 - 2`, the sum without carry
`2^64 - 3`.
`sea-run --input=0=18446744073709551615 --input=1=18446744073709551615`
gives `assert-failed`.

Class: 128-bit product via zext; false (a dropped carry, only near the top
of the range).

MLIR: `bench/arith/mulhi_limbs_nocarry.mlir`.
-/

namespace SeaBed.Bench.Arith

def mulhiLimbsNocarry : Sea Unit := do
  let a ← Sea.nondet 64 0
  let b ← Sea.nondet 64 1
  let m : BitVec 64 := 0xFFFFFFFF
  let alo := a &&& m
  let ahi := a >>> 32
  let blo := b &&& m
  let bhi := b >>> 32
  let lh := alo * bhi
  let hl := ahi * blo
  let hh := ahi * bhi
  let hi := hh + (lh >>> 32) + (hl >>> 32)
  let ref := ((a.setWidth 128 * b.setWidth 128) >>> 64).setWidth 64
  Sea.check 0 (hi == ref)

/-- The benchmark statement (FALSE). -/
def mulhiLimbsNocarry_spec : Prop := Sea.Safe mulhiLimbsNocarry

def mulhiLimbsNocarry_cex : Oracle :=
  oracleOf [(0, 18446744073709551615), (1, 18446744073709551615)]

/-- info: "SeaBed.Outcome.failed 0" -/
#guard_msgs in #eval mulhiLimbsNocarry.status mulhiLimbsNocarry_cex

theorem mulhiLimbsNocarry_unsafe : ¬ Sea.Safe mulhiLimbsNocarry := fun h =>
  Sea.no_failed_of_safe h mulhiLimbsNocarry_cex .empty 0 rfl

end SeaBed.Bench.Arith
