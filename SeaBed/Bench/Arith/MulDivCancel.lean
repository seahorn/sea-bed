-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# mul_div_cancel: multiplication then division by the same factor

Property: `a, b : u64`, `0 < b`, `a < 2^32`, `b < 2^32` ⟹
`(a * b) udiv b = a`.

Ground truth: TRUE. `a * b < 2^64`, so the product does not wrap and
`⌊a * b / b⌋ = a`.

Class: no-overflow assumption; control (one mul, one div, 64-bit).

MLIR: `bench/arith/mul_div_cancel.mlir`.
-/

namespace SeaBed.Bench.Arith

def mulDivCancel : Sea Unit := do
  let a ← Sea.nondet 64 0
  let b ← Sea.nondet 64 1
  Sea.assume (b != 0)
  Sea.assume (a.ult 4294967296)
  Sea.assume (b.ult 4294967296)
  let p := a * b
  let q := p.smtUDiv b
  Sea.check 0 (q == a)

/-- The benchmark statement (TRUE; open). -/
def mulDivCancel_spec : Prop := Sea.Safe mulDivCancel

/-- info: "halted" -/
#guard_msgs in #eval mulDivCancel.status (oracleOf [(0, 4294967295), (1, 4294967295)])

end SeaBed.Bench.Arith
