-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.FeeChain3

/-!
# fee_chain3_exact: the chained fees claimed to be at least the fee on the summed rate

Property: as `fee_chain3`, but ⟹ `v3 + g ≤ v0`.

Ground truth: FALSE. Each stage rounds its fee down, so the three fees
together can be smaller than the single fee `g`.

Counterexample: `v0 = 1`, `S = 2`, `r1 = r2 = r3 = 1`: every `f_i = 0`,
`v3 = 1`, `g = ⌊3/2⌋ = 1`, and `1 + 1 > 1`.
`sea-run --input=0=1 --input=1=2 --input=2=1 --input=3=1 --input=4=1`
gives `assert-failed`.

Class: chain of three mul-divs, 256-bit via zext; false (rounding).

MLIR: `bench/arith/fee_chain3_exact.mlir`.
-/

namespace SeaBed.Bench.Arith

def feeChain3Exact : Sea Unit := do
  let (v0, _, vg) ← feeChain3Core
  Sea.check 0 (vg.ule v0)

/-- The benchmark statement (FALSE). -/
def feeChain3Exact_spec : Prop := Sea.Safe feeChain3Exact

def feeChain3Exact_cex : Oracle := oracleOf [(0, 1), (1, 2), (2, 1), (3, 1), (4, 1)]

/-- info: "SeaBed.Outcome.failed 0" -/
#guard_msgs in #eval feeChain3Exact.status feeChain3Exact_cex

theorem feeChain3Exact_unsafe : ¬ Sea.Safe feeChain3Exact := fun h =>
  Sea.no_failed_of_safe h feeChain3Exact_cex .empty 0 rfl

end SeaBed.Bench.Arith
