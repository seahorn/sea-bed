-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# muldiv_up_down: rounding-up and rounding-down mul-div differ by at most one

Property: `x, y, d : u64`, `d ≠ 0`, `n = x * y` in 128 bits ⟹ with
`down = ⌊n / d⌋` and `up = ⌊(n + d - 1) / d⌋`: `down ≤ up` and
`up - down ≤ 1`.

Ground truth: TRUE. `n ≤ (2^64-1)^2`, so `n + d - 1 < 2^128` does not
wrap; `up` is the ceiling of `n / d`, and `floor ≤ ceil ≤ floor + 1`.

Class: DeFi fixed-point mulDiv rounding (mulDivDown / mulDivUp), 128-bit
via zext.

MLIR: `bench/arith/muldiv_up_down.mlir`.
-/

namespace SeaBed.Bench.Arith

def mulDivUpDown : Sea Unit := do
  let x ← Sea.nondet 64 0
  let y ← Sea.nondet 64 1
  let d ← Sea.nondet 64 2
  Sea.assume (d != 0)
  let wd := d.setWidth 128
  let n := x.setWidth 128 * y.setWidth 128
  let down := n.smtUDiv wd
  let up := (n + (wd - 1)).smtUDiv wd
  Sea.check 0 (down.ule up && (up - down).ule 1)

/-- The benchmark statement (TRUE; open). -/
def mulDivUpDown_spec : Prop := Sea.Safe mulDivUpDown

/-- info: "halted" -/
#guard_msgs in #eval mulDivUpDown.status (oracleOf [(0, -1), (1, -1), (2, -1)])

end SeaBed.Bench.Arith
