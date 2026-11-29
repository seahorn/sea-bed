-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# sdiv_udiv_nonneg: on non-negative operands, signed and unsigned division agree

Property: `a, b : bv64`, `0 ≤s a`, `0 <s b` ⟹
`a sdiv b = a udiv b` and `a srem b = a urem b`.

Ground truth: TRUE. Both operands have sign bit 0, so their signed and
unsigned readings are the same natural numbers, and SMT-LIB defines
`bvsdiv` / `bvsrem` on two non-negative operands as `bvudiv` / `bvurem`.

Class: mixed signed and unsigned division and remainder.

MLIR: `bench/arith/sdiv_udiv_nonneg.mlir`.
-/

namespace SeaBed.Bench.Arith

def sdivUdivNonneg : Sea Unit := do
  let a ← Sea.nondet 64 0
  let b ← Sea.nondet 64 1
  Sea.assume ((0#64).sle a)
  Sea.assume ((0#64).slt b)
  let eq := a.smtSDiv b == a.smtUDiv b
  let er := a.srem b == a.umod b
  Sea.check 0 (eq && er)

/-- The benchmark statement (TRUE; open). -/
def sdivUdivNonneg_spec : Prop := Sea.Safe sdivUdivNonneg

/-- info: "halted" -/
#guard_msgs in #eval sdivUdivNonneg.status (oracleOf [(0, 0x7FFFFFFFFFFFFFFF), (1, 3)])

end SeaBed.Bench.Arith
