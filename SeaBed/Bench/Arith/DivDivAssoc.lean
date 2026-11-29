-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# div_div_assoc: two floor divisions equal one division by the product

Property: `a, b, c : u64`, `b ≠ 0`, `c ≠ 0`, `b * c` does not wrap ⟹
`(a udiv b) udiv c = a udiv (b * c)`.

Ground truth: TRUE. `⌊⌊a / b⌋ / c⌋ = ⌊a / (b*c)⌋` for naturals with
`b, c ≥ 1` (write `a = q*b + r`, `q = s*c + t`; then
`a = s*(b*c) + (t*b + r)` with `0 ≤ t*b + r ≤ (c-1)*b + b - 1 < b*c`).

Class: chained division under a no-overflow assumption.

MLIR: `bench/arith/div_div_assoc.mlir`.
-/

namespace SeaBed.Bench.Arith

def divDivAssoc : Sea Unit := do
  let a ← Sea.nondet 64 0
  let b ← Sea.nondet 64 1
  let c ← Sea.nondet 64 2
  Sea.assume (b != 0)
  Sea.assume (c != 0)
  Sea.assume (!b.umulOverflow c)
  let l := (a.smtUDiv b).smtUDiv c
  let r := a.smtUDiv (b * c)
  Sea.check 0 (l == r)

/-- The benchmark statement (TRUE; open). -/
def divDivAssoc_spec : Prop := Sea.Safe divDivAssoc

/-- info: "halted" -/
#guard_msgs in #eval divDivAssoc.status (oracleOf [(0, -1), (1, 4294967295), (2, 4294967297)])

end SeaBed.Bench.Arith
