-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# muldiv_subadd: `muldiv_superadd` with the inequality reversed

Property: `x, y, p, q : u64`, `x + y` does not wrap, `q ≠ 0` ⟹
`⌊(x+y)*p/q⌋ ≤ ⌊x*p/q⌋ + ⌊y*p/q⌋`, in 128 bits.

Ground truth: FALSE. The two roundings can each lose a fraction that
together make a whole unit.

Counterexample: `x = y = p = 1`, `q = 2`: `⌊2/2⌋ = 1`, `⌊1/2⌋ * 2 = 0`.
`sea-run --input=0=1 --input=1=1 --input=2=1 --input=3=2` gives
`assert-failed`.

Class: mul-div rounding, 128-bit via zext; false (rounding direction).

MLIR: `bench/arith/muldiv_subadd.mlir`.
-/

namespace SeaBed.Bench.Arith

def mulDivSubadd : Sea Unit := do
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
  Sea.check 0 (fs.ule (fx + fy))

/-- The benchmark statement (FALSE). -/
def mulDivSubadd_spec : Prop := Sea.Safe mulDivSubadd

def mulDivSubadd_cex : Oracle := oracleOf [(0, 1), (1, 1), (2, 1), (3, 2)]

/-- info: "SeaBed.Outcome.failed 0" -/
#guard_msgs in #eval mulDivSubadd.status mulDivSubadd_cex

theorem mulDivSubadd_unsafe : ¬ Sea.Safe mulDivSubadd := fun h =>
  Sea.no_failed_of_safe h mulDivSubadd_cex .empty 0 rfl

end SeaBed.Bench.Arith
