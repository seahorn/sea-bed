-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.DivDivAssocUnguarded
import Std.Tactic.BVDecide

/-! The `bv_decide` baseline for `divDivAssocUnguarded`: generate the VC with `vcgen` and
bit-blast it. Not part of the default build; run by `bench/arith/run.py`. -/

set_option experimental.vcgen true
set_option maxHeartbeats 0

namespace SeaBed.Bench.Arith

open Std.WP Lean.Order

theorem divDivAssocUnguarded_bv : Sea.Safe divDivAssocUnguarded := by
  vcgen [divDivAssocUnguarded]
  all_goals sea_norm
  all_goals bv_decide (config := { timeout := 60 })

end SeaBed.Bench.Arith
