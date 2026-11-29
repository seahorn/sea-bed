-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# muldiv_monotone: floor mul-div is monotone in the numerator

Property: `sa, sb, p, q : u64`, `sa ≤ sb`, `q ≠ 0` ⟹
`⌊sa * p / q⌋ ≤ ⌊sb * p / q⌋`, products and quotients in 128 bits.

Ground truth: TRUE. The operands are zero-extended to 128 bits, so
`sa * p, sb * p < 2^128` do not wrap; `sa*p ≤ sb*p`, and floor division
by `q ≥ 1` is monotone.

Class: mul-div monotonicity (the share/asset conversion core), 128-bit
via zext.

MLIR: `bench/arith/muldiv_monotone.mlir`.
-/

namespace SeaBed.Bench.Arith

def mulDivMonotone : Sea Unit := do
  let sa ← Sea.nondet 64 0
  let sb ← Sea.nondet 64 1
  let p ← Sea.nondet 64 2
  let q ← Sea.nondet 64 3
  Sea.assume (sa.ule sb)
  Sea.assume (q != 0)
  let wp := p.setWidth 128
  let wq := q.setWidth 128
  let fa := (sa.setWidth 128 * wp).smtUDiv wq
  let fb := (sb.setWidth 128 * wp).smtUDiv wq
  Sea.check 0 (fa.ule fb)

/-- The benchmark statement (TRUE; proved in `SeaBed.Bench.Arith.Reference`, the hard reference). -/
def mulDivMonotone_spec : Prop := Sea.Safe mulDivMonotone

/-- info: "halted" -/
#guard_msgs in #eval mulDivMonotone.status (oracleOf [(0, 5), (1, -1), (2, -1), (3, 7)])

end SeaBed.Bench.Arith
