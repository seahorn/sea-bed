-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# muldiv_roundtrip: a floor mul-div then a ceiling mul-div back never gains

Property: `a, b, c : u64`, `b ≠ 0`, `c ≠ 0`, in 128 bits:
`q = ⌊a * b / c⌋`, `r = ⌊(q * c + b - 1) / b⌋ = ⌈q * c / b⌉` ⟹ `r ≤ a`.

Ground truth: TRUE. `q * c ≤ a * b`, so `⌈q*c / b⌉ ≤ ⌈a*b / b⌉ = a`.
No wrap: `q*c ≤ a*b ≤ (2^64-1)^2`, and adding `b - 1 < 2^64` stays below
`2^128`.

Class: mul-div round trip (shares to assets and back), chain of two
mul-divs, 128-bit via zext.

MLIR: `bench/arith/muldiv_roundtrip.mlir`.
-/

namespace SeaBed.Bench.Arith

def mulDivRoundtrip : Sea Unit := do
  let a ← Sea.nondet 64 0
  let b ← Sea.nondet 64 1
  let c ← Sea.nondet 64 2
  Sea.assume (b != 0)
  Sea.assume (c != 0)
  let wa := a.setWidth 128
  let wb := b.setWidth 128
  let wc := c.setWidth 128
  let q := (wa * wb).smtUDiv wc
  let r := (q * wc + (wb - 1)).smtUDiv wb
  Sea.check 0 (r.ule wa)

/-- The benchmark statement (TRUE; open). -/
def mulDivRoundtrip_spec : Prop := Sea.Safe mulDivRoundtrip

/-- info: "halted" -/
#guard_msgs in #eval mulDivRoundtrip.status (oracleOf [(0, 10), (1, 3), (2, 7)])

end SeaBed.Bench.Arith
