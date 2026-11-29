-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# div_div_assoc_unguarded: `div_div_assoc` without the no-overflow assumption

Property: `a, b, c : u64`, `b ≠ 0`, `c ≠ 0` ⟹
`(a udiv b) udiv c = a udiv (b * c)`.

Ground truth: FALSE. `b * c` can wrap, to 0 among other values, and
`x udiv 0 = 2^64 - 1` (SMT-LIB).

Counterexample: `a = 0`, `b = c = 2^32`: `b * c` wraps to 0, the right
side is `2^64 - 1`, the left side is 0.
`sea-run --input=0=0 --input=1=4294967296 --input=2=4294967296` gives
`assert-failed`.

Class: chained division; false (wrap of the divisor).

MLIR: `bench/arith/div_div_assoc_unguarded.mlir`.
-/

namespace SeaBed.Bench.Arith

def divDivAssocUnguarded : Sea Unit := do
  let a ← Sea.nondet 64 0
  let b ← Sea.nondet 64 1
  let c ← Sea.nondet 64 2
  Sea.assume (b != 0)
  Sea.assume (c != 0)
  let l := (a.smtUDiv b).smtUDiv c
  let r := a.smtUDiv (b * c)
  Sea.check 0 (l == r)

/-- The benchmark statement (FALSE). -/
def divDivAssocUnguarded_spec : Prop := Sea.Safe divDivAssocUnguarded

def divDivAssocUnguarded_cex : Oracle := oracleOf [(0, 0), (1, 4294967296), (2, 4294967296)]

/-- info: "SeaBed.Outcome.failed 0" -/
#guard_msgs in #eval divDivAssocUnguarded.status divDivAssocUnguarded_cex

theorem divDivAssocUnguarded_unsafe : ¬ Sea.Safe divDivAssocUnguarded := fun h =>
  Sea.no_failed_of_safe h divDivAssocUnguarded_cex .empty 0 rfl

end SeaBed.Bench.Arith
