-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# sdiv_srem_recompose: signed quotient and remainder recompose the dividend

Property: `a, b : s64`, `b ≠ 0` ⟹ `(a sdiv b) * b + (a srem b) = a`
(mod `2^64`).

Ground truth: TRUE. For `b ≠ 0`, SMT-LIB `bvsdiv` truncates toward zero
and `bvsrem` takes the sign of the dividend, so `a = q*b + r` over the
integers, except at `a = -2^63`, `b = -1`, where `q` wraps to `-2^63` and
`r = 0`; there `q*b = -2^63 * -1` wraps to `-2^63 = a`.

Class: signed division and remainder identity; control.

MLIR: `bench/arith/sdiv_srem_recompose.mlir`.
-/

namespace SeaBed.Bench.Arith

def sdivSremRecompose : Sea Unit := do
  let a ← Sea.nondet 64 0
  let b ← Sea.nondet 64 1
  Sea.assume (b != 0)
  let q := a.smtSDiv b
  let r := a.srem b
  Sea.check 0 (q * b + r == a)

/-- The benchmark statement (TRUE; open). -/
def sdivSremRecompose_spec : Prop := Sea.Safe sdivSremRecompose

/-- info: "halted" -/
#guard_msgs in #eval sdivSremRecompose.status (oracleOf [(0, -0x8000000000000000), (1, -1)])

end SeaBed.Bench.Arith
