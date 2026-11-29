-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# diff_squares: difference of squares in wrapping arithmetic

Property: `x, y : bv64` ⟹ `x*x - y*y = (x + y) * (x - y)` (mod `2^64`).

Ground truth: TRUE. Both sides are the same polynomial, and `bv64` with
`+`, `-`, `*` is the commutative ring `ℤ/2^64`.

Class: ring identity under wrap-around; control (easy by ring
normalisation, three 64-bit multipliers for bit-blasting).

MLIR: `bench/arith/diff_squares.mlir`.
-/

namespace SeaBed.Bench.Arith

def diffSquares : Sea Unit := do
  let x ← Sea.nondet 64 0
  let y ← Sea.nondet 64 1
  let l := x * x - y * y
  let r := (x + y) * (x - y)
  Sea.check 0 (l == r)

/-- The benchmark statement (TRUE; proved in `SeaBed.Bench.Arith.Reference`, the easy reference). -/
def diffSquares_spec : Prop := Sea.Safe diffSquares

/-- info: "halted" -/
#guard_msgs in #eval diffSquares.status (oracleOf [(0, 0xDEADBEEFCAFEF00D), (1, -3)])

end SeaBed.Bench.Arith
