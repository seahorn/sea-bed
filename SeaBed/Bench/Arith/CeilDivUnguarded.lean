-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# ceil_div_unguarded: `ceil_div` without the no-overflow assumption

Property: `a, b : u64`, `b ≠ 0` ⟹
`(a + b - 1) udiv b = a udiv b + (a urem b ≠ 0 ? 1 : 0)`.

Ground truth: FALSE. `a + b - 1` can wrap.

Counterexample: `a = 2^64 - 1`, `b = 2`: `a + 1` wraps to 0, so the left
side is 0; the right side is `(2^63 - 1) + 1 = 2^63`.
`sea-run --input=0=18446744073709551615 --input=1=2` gives `assert-failed`.

Class: ceiling division; false (overflow at the top of the range).

MLIR: `bench/arith/ceil_div_unguarded.mlir`.
-/

namespace SeaBed.Bench.Arith

def ceilDivUnguarded : Sea Unit := do
  let a ← Sea.nondet 64 0
  let b ← Sea.nondet 64 1
  Sea.assume (b != 0)
  let t := a + (b - 1)
  let l := t.smtUDiv b
  let rhs := a.smtUDiv b + (BitVec.ofBool (a.umod b != 0)).setWidth 64
  Sea.check 0 (l == rhs)

/-- The benchmark statement (FALSE). -/
def ceilDivUnguarded_spec : Prop := Sea.Safe ceilDivUnguarded

def ceilDivUnguarded_cex : Oracle := oracleOf [(0, 18446744073709551615), (1, 2)]

/-- info: "SeaBed.Outcome.failed 0" -/
#guard_msgs in #eval ceilDivUnguarded.status ceilDivUnguarded_cex

theorem ceilDivUnguarded_unsafe : ¬ Sea.Safe ceilDivUnguarded := fun h =>
  Sea.no_failed_of_safe h ceilDivUnguarded_cex .empty 0 rfl

end SeaBed.Bench.Arith
