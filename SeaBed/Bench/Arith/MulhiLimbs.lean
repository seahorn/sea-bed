-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# mulhi_limbs: the high word of a 64x64-bit product from 32-bit limbs

Property: `a, b : u64`; with `a = ahi*2^32 + alo`, `b = bhi*2^32 + blo`,
`ll = alo*blo`, `lh = alo*bhi`, `hl = ahi*blo`, `hh = ahi*bhi` (64-bit),
`mid = (ll >> 32) + (lh & M) + (hl & M)`, `M = 2^32 - 1`,
`hi = hh + (lh >> 32) + (hl >> 32) + (mid >> 32)` ⟹
`hi = trunc64((zext128(a) * zext128(b)) >> 64)`.

Ground truth: TRUE (schoolbook multiplication, Hacker's Delight `mulhu`).
Each limb product is `< 2^64`; `mid < 3 * 2^32`;
`a*b = hh*2^64 + (lh + hl)*2^32 + ll`, and collecting the bits above
`2^64` gives `hi`, which is `< 2^64`, so no 64-bit sum wraps.

Class: 128-bit product via zext against its limb decomposition (mixes
mul with shifts and masks).

MLIR: `bench/arith/mulhi_limbs.mlir`.
-/

namespace SeaBed.Bench.Arith

def mulhiLimbs : Sea Unit := do
  let a ← Sea.nondet 64 0
  let b ← Sea.nondet 64 1
  let m : BitVec 64 := 0xFFFFFFFF
  let alo := a &&& m
  let ahi := a >>> 32
  let blo := b &&& m
  let bhi := b >>> 32
  let ll := alo * blo
  let lh := alo * bhi
  let hl := ahi * blo
  let hh := ahi * bhi
  let mid := (ll >>> 32) + (lh &&& m) + (hl &&& m)
  let hi := hh + (lh >>> 32) + (hl >>> 32) + (mid >>> 32)
  let ref := ((a.setWidth 128 * b.setWidth 128) >>> 64).setWidth 64
  Sea.check 0 (hi == ref)

/-- The benchmark statement (TRUE; open). -/
def mulhiLimbs_spec : Prop := Sea.Safe mulhiLimbs

/-- info: "halted" -/
#guard_msgs in #eval mulhiLimbs.status (oracleOf [(0, -1), (1, -1)])

end SeaBed.Bench.Arith
