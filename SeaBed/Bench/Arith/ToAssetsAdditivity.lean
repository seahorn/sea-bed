-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# toassets_additivity: share-to-asset conversion is additive from below

ERC4626-style, with the totals adjusted after the first conversion.

Property: `x, y, TA, TS : u64`, `TS ≠ 0`; in 256 bits, with
`conv(s, A, S) = ⌊s * A / S⌋`: `ax = conv(x, TA, TS)`,
`ay = conv(y, TA + ax, TS + x)`, `axy = conv(x + y, TA, TS)` ⟹
`ax + ay ≤ axy`.

Ground truth: TRUE. `ax ≤ x*TA/TS`, so
`(TA + ax) / (TS + x) ≤ (TA + x*TA/TS) / (TS + x) = TA/TS`, hence
`ay ≤ y*TA/TS`. Then `ax + ay ≤ ax + y*TA/TS ≤ (x + y)*TA/TS`, and
`ax + ay` is an integer, so it is `≤ axy`. No wrap: every operand is
`< 2^130`, every product `< 2^194`.

Class: nested mul-divs, the second denominator depends on the first
result (chain of three), 256-bit via zext.

MLIR: `bench/arith/toassets_additivity.mlir`.
-/

namespace SeaBed.Bench.Arith

def toAssetsAdditivity : Sea Unit := do
  let x ← Sea.nondet 64 0
  let y ← Sea.nondet 64 1
  let ta ← Sea.nondet 64 2
  let ts ← Sea.nondet 64 3
  Sea.assume (ts != 0)
  let wx := x.setWidth 256
  let wy := y.setWidth 256
  let wta := ta.setWidth 256
  let wts := ts.setWidth 256
  let ax := (wx * wta).smtUDiv wts
  let ay := (wy * (wta + ax)).smtUDiv (wts + wx)
  let axy := ((wx + wy) * wta).smtUDiv wts
  Sea.check 0 ((ax + ay).ule axy)

/-- The benchmark statement (TRUE; open). -/
def toAssetsAdditivity_spec : Prop := Sea.Safe toAssetsAdditivity

/-- info: "halted" -/
#guard_msgs in #eval toAssetsAdditivity.status (oracleOf [(0, 7), (1, 11), (2, 1000003), (3, 13)])

end SeaBed.Bench.Arith
