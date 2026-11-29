-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.Common
import SeaBed.Bench.Arith.CeilDiv
import SeaBed.Bench.Arith.CeilDivUnguarded
import SeaBed.Bench.Arith.CubeMonotone
import SeaBed.Bench.Arith.DiffSquares
import SeaBed.Bench.Arith.DivDivAssoc
import SeaBed.Bench.Arith.DivDivAssocUnguarded
import SeaBed.Bench.Arith.FeeChain3Exact
import SeaBed.Bench.Arith.FeeChain3
import SeaBed.Bench.Arith.MulDivCancel
import SeaBed.Bench.Arith.MulDivMonotone
import SeaBed.Bench.Arith.MulDivMonotoneWrap
import SeaBed.Bench.Arith.MulDivRoundtrip
import SeaBed.Bench.Arith.MulDivSubadd
import SeaBed.Bench.Arith.MulDivSuperadd
import SeaBed.Bench.Arith.MulDivUpDown
import SeaBed.Bench.Arith.MulhiLimbs
import SeaBed.Bench.Arith.MulhiLimbsNocarry
import SeaBed.Bench.Arith.SdivNeg
import SeaBed.Bench.Arith.SdivSremRecompose
import SeaBed.Bench.Arith.SdivUdivNonneg
import SeaBed.Bench.Arith.ToAssetsAdditivity
import SeaBed.Bench.Arith.Reference

/-!
# Arithmetic benchmarks

Wide multiplication and division properties, each a sea program in two
forms: the MLIR file in `bench/arith` and the shallow Lean program here.
The ground truth of each, and how to run the baselines, are in
`bench/arith/README.md`.

Each module states its property as `<name>_spec : Prop`. The default
build proves no `_spec` except the two reference proofs in
`SeaBed.Bench.Arith.Reference`; each false property has a theorem
`<name>_unsafe` from its counterexample. The `bv_decide` attempts are in
`SeaBed/Bench/Arith/BvDecide`, outside the default target.
-/
