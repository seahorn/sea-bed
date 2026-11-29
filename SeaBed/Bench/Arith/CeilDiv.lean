-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# ceil_div: the `(a + b - 1) / b` idiom is floor division plus a remainder bit

Property: `a, b : u64`, `b ≠ 0`, `a + (b - 1)` does not wrap ⟹
`(a + b - 1) udiv b = a udiv b + (a urem b ≠ 0 ? 1 : 0)`.

Ground truth: TRUE. Write `a = q*b + r` with `0 ≤ r < b`. Then
`a + b - 1 = q*b + (r + b - 1)`; if `r = 0` the second term is in
`[0, b)`, so the quotient is `q`; if `r ≥ 1` it is in `[b, 2b - 1)`, so
it is `q + 1`.

Class: ceiling division under a no-overflow assumption.

MLIR: `bench/arith/ceil_div.mlir`.
-/

namespace SeaBed.Bench.Arith

def ceilDiv : Sea Unit := do
  let a ← Sea.nondet 64 0
  let b ← Sea.nondet 64 1
  Sea.assume (b != 0)
  let t := a + (b - 1)
  Sea.assume (a.ule t)
  let l := t.smtUDiv b
  let rhs := a.smtUDiv b + (BitVec.ofBool (a.umod b != 0)).setWidth 64
  Sea.check 0 (l == rhs)

/-- The benchmark statement (TRUE; open). -/
def ceilDiv_spec : Prop := Sea.Safe ceilDiv

/-- info: "halted" -/
#guard_msgs in #eval ceilDiv.status (oracleOf [(0, 7), (1, 3)])

end SeaBed.Bench.Arith
