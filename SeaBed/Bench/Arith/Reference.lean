-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Bench.Arith.DiffSquares
import SeaBed.Bench.Arith.MulDivMonotone

/-!
# Two reference proofs

The shape of a hand proof of a benchmark, once easy and once hard. Both
start the same way: `vcgen` turns `Sea.Safe` into one goal per `Sea.check`
and per failing `Sea.assume`, and `sea_norm` closes the `assume` goals and
unlifts the hypotheses. What remains is `False` from the negated assert
and the path's assumptions, over the oracle values `o.scalar site w`.

* `diffSquares_safe` (easy): the assert is a ring identity in `BitVec 64`,
  which `grind` closes by commutative-ring normalisation.
* `mulDivMonotone_safe` (hard): leave bit-vectors for naturals. The
  divisor is non-zero, so `smtUDiv` is `udiv`; the zero-extended products
  do not wrap (`toNat_mul_setWidth128`), so the assert is
  `sa*p/q ≤ sb*p/q` on `Nat`, which follows from `sa ≤ sb` by
  monotonicity of `*` and `/`.

The other benchmarks are left open: proving them is the experiment.
-/

set_option experimental.vcgen true

namespace SeaBed.Bench.Arith

open Std.WP Lean.Order

theorem diffSquares_safe : Sea.Safe diffSquares := by
  vcgen [diffSquares]
  all_goals sea_norm
  case vc1 h =>
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    exact h (by grind)

/-- The product of two zero-extended 64-bit values does not wrap in 128
bits. -/
theorem toNat_mul_setWidth128 (x y : BitVec 64) :
    (x.setWidth 128 * y.setWidth 128).toNat = x.toNat * y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 128),
    Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 128)]
  apply Nat.mod_eq_of_lt
  calc x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
    _ = 2 ^ 128 := by decide

theorem mulDivMonotone_safe : Sea.Safe mulDivMonotone := by
  vcgen [mulDivMonotone]
  all_goals sea_norm
  case vc1 =>
    rename_i o _ hassert hle hq
    generalize o.scalar 0 64 = sa at *
    generalize o.scalar 1 64 = sb at *
    generalize o.scalar 2 64 = p at *
    generalize o.scalar 3 64 = q at *
    have hq' : q.setWidth 128 ≠ 0 := by
      intro h0
      have h1 := congrArg BitVec.toNat h0
      have := q.isLt
      simp only [BitVec.toNat_setWidth] at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      simp_all [← BitVec.toNat_inj]
    simp only [BitVec.smtUDiv, hq', ite_false, BitVec.ule, decide_eq_false_iff_not,
      decide_eq_true_eq] at hassert hle
    rw [BitVec.udiv_eq, BitVec.udiv_eq, BitVec.toNat_udiv, BitVec.toNat_udiv,
      toNat_mul_setWidth128, toNat_mul_setWidth128] at hassert
    exact hassert (Nat.div_le_div_right (Nat.mul_le_mul_right _ hle))

/-- info: 'SeaBed.Bench.Arith.diffSquares_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms diffSquares_safe

/-- info: 'SeaBed.Bench.Arith.mulDivMonotone_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mulDivMonotone_safe

end SeaBed.Bench.Arith
