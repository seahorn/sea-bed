-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# muldiv_superadd: same-denominator floor mul-div is superadditive

Property: `x, y, p, q : u64`, `x + y` does not wrap, `q ≠ 0` ⟹
`⌊x*p/q⌋ + ⌊y*p/q⌋ ≤ ⌊(x+y)*p/q⌋`, in 128 bits.

Ground truth: TRUE. With `s = x + y < 2^64` every product is `< 2^128`.
`⌊u⌋ + ⌊v⌋ ≤ ⌊u + v⌋` for reals `u, v ≥ 0`, with `u = x*p/q`,
`v = y*p/q`. The left sum is at most the right side, which is `< 2^128`,
so it does not wrap either.

Class: mul-div rounding, 128-bit via zext.

MLIR: `bench/arith/muldiv_superadd.mlir`.
-/

namespace SeaBed.Bench.Arith

def mulDivSuperadd : Sea Unit := do
  let x ← Sea.nondet 64 0
  let y ← Sea.nondet 64 1
  let p ← Sea.nondet 64 2
  let q ← Sea.nondet 64 3
  Sea.assume (q != 0)
  let s := x + y
  Sea.assume (x.ule s)
  let wp := p.setWidth 128
  let wq := q.setWidth 128
  let fx := (x.setWidth 128 * wp).smtUDiv wq
  let fy := (y.setWidth 128 * wp).smtUDiv wq
  let fs := (s.setWidth 128 * wp).smtUDiv wq
  Sea.check 0 ((fx + fy).ule fs)

/-- The benchmark statement (TRUE; open). -/
def mulDivSuperadd_spec : Prop := Sea.Safe mulDivSuperadd

/-- info: "halted" -/
#guard_msgs in #eval mulDivSuperadd.status (oracleOf [(0, 1), (1, 1), (2, 1), (3, 2)])

end SeaBed.Bench.Arith
