-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# muldiv_monotone_wrap: `muldiv_monotone` computed in 64 bits

Property: `sa, sb, p, q : u64`, `sa ≤ sb`, `q ≠ 0` ⟹
`(sa * p) udiv q ≤ (sb * p) udiv q`, all in 64 bits.

Ground truth: FALSE. `sb * p` can wrap below `sa * p`.

Counterexample: `sa = 1`, `sb = 2^63`, `p = 2`, `q = 1`: `sa*p = 2`,
`sb*p` wraps to 0.
`sea-run --input=0=1 --input=1=9223372036854775808 --input=2=2 --input=3=1`
gives `assert-failed`.

Class: mul-div monotonicity; false (missing widening).

MLIR: `bench/arith/muldiv_monotone_wrap.mlir`.
-/

namespace SeaBed.Bench.Arith

def mulDivMonotoneWrap : Sea Unit := do
  let sa ← Sea.nondet 64 0
  let sb ← Sea.nondet 64 1
  let p ← Sea.nondet 64 2
  let q ← Sea.nondet 64 3
  Sea.assume (sa.ule sb)
  Sea.assume (q != 0)
  let fa := (sa * p).smtUDiv q
  let fb := (sb * p).smtUDiv q
  Sea.check 0 (fa.ule fb)

/-- The benchmark statement (FALSE). -/
def mulDivMonotoneWrap_spec : Prop := Sea.Safe mulDivMonotoneWrap

def mulDivMonotoneWrap_cex : Oracle :=
  oracleOf [(0, 1), (1, 9223372036854775808), (2, 2), (3, 1)]

/-- info: "SeaBed.Outcome.failed 0" -/
#guard_msgs in #eval mulDivMonotoneWrap.status mulDivMonotoneWrap_cex

theorem mulDivMonotoneWrap_unsafe : ¬ Sea.Safe mulDivMonotoneWrap := fun h =>
  Sea.no_failed_of_safe h mulDivMonotoneWrap_cex .empty 0 rfl

end SeaBed.Bench.Arith
