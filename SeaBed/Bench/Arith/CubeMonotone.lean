-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common

/-!
# cube_monotone: the cube is monotone below the overflow bound

Property: `a, b : u64`, `a ≤ b`, `b < 2^21` ⟹ `a*a*a ≤ b*b*b`.

Ground truth: TRUE. `b^3 < 2^63`, so neither cube wraps, and `x ↦ x^3` is
monotone on the naturals.

Class: high degree (3) under a no-overflow assumption.

MLIR: `bench/arith/cube_monotone.mlir`.
-/

namespace SeaBed.Bench.Arith

def cubeMonotone : Sea Unit := do
  let a ← Sea.nondet 64 0
  let b ← Sea.nondet 64 1
  Sea.assume (a.ule b)
  Sea.assume (b.ult 2097152)
  let a3 := a * a * a
  let b3 := b * b * b
  Sea.check 0 (a3.ule b3)

/-- The benchmark statement (TRUE; open). -/
def cubeMonotone_spec : Prop := Sea.Safe cubeMonotone

/-- info: "halted" -/
#guard_msgs in #eval cubeMonotone.status (oracleOf [(0, 2097150), (1, 2097151)])

end SeaBed.Bench.Arith
