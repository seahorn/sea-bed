-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.MulDivCancel
import Std.Tactic.BVDecide

/-! The `bv_decide` baseline for `mulDivCancel`: generate the VC with `vcgen` and
bit-blast it. Not part of the default build; run by `bench/arith/run.py`. -/

set_option experimental.vcgen true
set_option maxHeartbeats 0

namespace SeaBed.Bench.Arith

open Std.WP Lean.Order

theorem mulDivCancel_bv : Sea.Safe mulDivCancel := by
  vcgen [mulDivCancel]
  all_goals sea_norm
  all_goals bv_decide (config := { timeout := 60 })

end SeaBed.Bench.Arith
