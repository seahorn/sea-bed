-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# sdiv_neg: negating the dividend negates the signed quotient

Property: `a, b : s64`, `b ≠ 0` ⟹ `(-a) sdiv b = -(a sdiv b)`.

Ground truth: FALSE. Truncating division is odd in the dividend over the
integers, but `-a` wraps at `a = -2^63`: `-(-2^63) = -2^63` in `s64`.

Counterexample: `a = -2^63` (`0x8000000000000000`), `b = 2`:
`(-a) sdiv 2 = -2^62`, `-(a sdiv 2) = 2^62`.
`sea-run --input=0=9223372036854775808 --input=1=2` gives `assert-failed`.

Class: signed division; false (one corner input).

MLIR: `bench/arith/sdiv_neg.mlir`.
-/

namespace SeaBed.Bench.Arith

def sdivNeg : Sea Unit := do
  let a ← Sea.nondet 64 0
  let b ← Sea.nondet 64 1
  Sea.assume (b != 0)
  let l := (0 - a).smtSDiv b
  let r := 0 - a.smtSDiv b
  Sea.check 0 (l == r)

/-- The benchmark statement (FALSE). -/
def sdivNeg_spec : Prop := Sea.Safe sdivNeg

def sdivNeg_cex : Oracle := oracleOf [(0, 9223372036854775808), (1, 2)]

/-- info: "SeaBed.Outcome.failed 0" -/
#guard_msgs in #eval sdivNeg.status sdivNeg_cex

theorem sdivNeg_unsafe : ¬ Sea.Safe sdivNeg := fun h =>
  Sea.no_failed_of_safe h sdivNeg_cex .empty 0 rfl

end SeaBed.Bench.Arith
