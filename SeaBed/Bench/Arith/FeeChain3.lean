-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# fee_chain3: three proportional fees, each rounded down, taken in a row

Property: `v0, S, r1, r2, r3 : u64`, `S ≠ 0`, `r1, r2, r3 ≤ S`; in 256
bits `f_i = ⌊v_{i-1} * r_i / S⌋`, `v_i = v_{i-1} - f_i`, and
`g = ⌊v0 * (r1 + r2 + r3) / S⌋` ⟹ `v3 ≤ v0` and `v0 ≤ v3 + g`.

Ground truth: TRUE. `r_i ≤ S` gives `f_i ≤ v_{i-1}`, so no subtraction
wraps and `v3 ≤ v2 ≤ v1 ≤ v0`. Each `f_i ≤ v_{i-1} * r_i / S ≤ v0 * r_i / S`,
so `f1 + f2 + f3 ≤ v0 * (r1+r2+r3) / S`; the left side is an integer, so
it is `≤ g`, and `v3 = v0 - (f1+f2+f3) ≥ v0 - g`. No wrap: every product
is `< 3 * 2^128 < 2^256`.

Class: chain of three mul-divs (fee waterfall), 256-bit via zext.

MLIR: `bench/arith/fee_chain3.mlir`.
-/

namespace SeaBed.Bench.Arith

/-- The fee chain shared by `feeChain3` and `feeChain3Exact`: read the
inputs, assume the bounds, and return `(v0, v3, v3 + g)` in 256 bits. -/
def feeChain3Core : Sea (BitVec 256 × BitVec 256 × BitVec 256) := do
  let v ← Sea.nondet 64 0
  let s ← Sea.nondet 64 1
  let r1 ← Sea.nondet 64 2
  let r2 ← Sea.nondet 64 3
  let r3 ← Sea.nondet 64 4
  Sea.assume (s != 0)
  Sea.assume (r1.ule s)
  Sea.assume (r2.ule s)
  Sea.assume (r3.ule s)
  let v0 := v.setWidth 256
  let ws := s.setWidth 256
  let w1 := r1.setWidth 256
  let w2 := r2.setWidth 256
  let w3 := r3.setWidth 256
  let v1 := v0 - (v0 * w1).smtUDiv ws
  let v2 := v1 - (v1 * w2).smtUDiv ws
  let v3 := v2 - (v2 * w3).smtUDiv ws
  let g := (v0 * (w1 + w2 + w3)).smtUDiv ws
  return (v0, v3, v3 + g)

def feeChain3 : Sea Unit := do
  let (v0, v3, vg) ← feeChain3Core
  Sea.check 0 (v3.ule v0 && v0.ule vg)

/-- The benchmark statement (TRUE; open). -/
def feeChain3_spec : Prop := Sea.Safe feeChain3

/-- info: "halted" -/
#guard_msgs in #eval feeChain3.status (oracleOf [(0, -1), (1, 1000), (2, 3), (3, 999), (4, 1000)])

end SeaBed.Bench.Arith
