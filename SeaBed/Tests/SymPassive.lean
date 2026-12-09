-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.CertMultiElab
import SeaBed.Sym.PassiveTactic

/-!
# Passive `Sym` + `Grind` VCGen tests over `sea_cert_multi`

Verifies `sea_passive_vcgen` on:
1. A safe diamond join program (`sea_cert_multi_prog`) and `SeaBed/Tests/cert_join.mlir`;
2. `SeaBed/Tests/sym_deposit.mlir` (64-bit vault non-dilution, 3 join specs);
3. `SeaBed/Tests/sym_inflation.mlir` (64-bit vault inflation bound, 6 join specs).
-/

namespace SeaBed.Tests.SymPassive

open SeaBed

/-! ## 1. Diamond join program and `cert_join.mlir` -/

namespace MaxJoin

open SeaBed.Deep

/-- Compute `max v0 v1` via a diamond join `bb3(m)` asserting `v0 ≤ m ∧ v1 ≤ m`. -/
def maxProg : Prog :=
  { slots := 7
    blocks := #[
      ⟨[], [],
        [.eff (some 0) (.nondet 64 0) [] true "1:1",
         .eff (some 1) (.nondet 64 1) [] true "2:1",
         .pure 2 (.icmp .ult 64) [0, 1] true "3:1"],
        .condBr 2 1 [1] 2 [0]⟩,
      ⟨[3], [], [], .br 3 [3]⟩,
      ⟨[4], [], [], .br 3 [4]⟩,
      ⟨[5], [],
        [.pure 6 (.icmp .ule 64) [0, 5] true "4:1",
         .eff none (.check 0) [6] false "5:1"],
        .halt "6:1"⟩] }

sea_cert_multi_prog SeaBed.Tests.SymPassive.MaxJoinCert maxProg

theorem bb3_safe (o : Oracle) (t : ObjTable) (v0 v5 : BitVec 64)
    (h : v0.ule v5 = true) :
    Sym.SafeOutcome (MaxJoinCert.bb3 o t v0 v5) := by
  sea_passive_vcgen

theorem bb0_safe (o : Oracle) (t : ObjTable) :
    Sym.SafeOutcome (MaxJoinCert.bb0 o t) := by
  sea_passive_vcgen [bb3_safe]
  · simp_all [BitVec.ult, BitVec.ule]
    omega
  · simp [BitVec.ule]

theorem safe : Sea.Safe maxProg.denote :=
  Sym.safe_of_cert maxProg MaxJoinCert.bb0 MaxJoinCert.cert bb0_safe

/-- info: 'SeaBed.Tests.SymPassive.MaxJoin.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms safe

end MaxJoin

namespace FileJoin

sea_cert_multi_file SeaBed.Tests.SymPassive.FileJoinCert "./cert_join.mlir"

theorem bb3_safe (o : Oracle) (t : ObjTable) (v0 v6 : BitVec 32)
    (h : v6 = v0) :
    Sym.SafeOutcome (FileJoinCert.bb3 o t v0 v6) := by
  sea_passive_vcgen

end FileJoin

/-! ## 2. `SeaBed/Tests/sym_deposit.mlir` -/

namespace Deposit

sea_cert_multi_file SeaBed.Tests.SymPassive.DepositCert
  "./sym_deposit.mlir"

private theorem toNat_mul_setWidth128 (x y : BitVec 64) :
    (x.setWidth 128 * y.setWidth 128).toNat = x.toNat * y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 128),
    Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 128)]
  apply Nat.mod_eq_of_lt
  calc x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
    _ = 2 ^ 128 := by decide

private theorem toNat_setWidth128_eq (x : BitVec 64) : (x.setWidth 128).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

private theorem setWidth128_ne_zero {x : BitVec 64} (hx : x ≠ 0#64) : x.setWidth 128 ≠ 0#128 := by
  intro h
  apply hx
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat h
  rw [toNat_setWidth128_eq, BitVec.toNat_ofNat] at h1
  simpa using h1

private theorem floor_mul_le (deposit supply assets : BitVec 64) (ha : assets ≠ 0#64)
    (hle : ¬ (18446744073709551615#128).ult
      ((deposit.setWidth 128 * supply.setWidth 128).smtUDiv (assets.setWidth 128))) :
    (((deposit.setWidth 128 * supply.setWidth 128).smtUDiv (assets.setWidth 128)).setWidth 64).toNat *
      assets.toNat ≤ deposit.toNat * supply.toNat := by
  have ha128 : assets.setWidth 128 ≠ 0#128 := setWidth128_ne_zero ha
  let q := (deposit.setWidth 128 * supply.setWidth 128).smtUDiv (assets.setWidth 128)
  change (q.setWidth 64).toNat * assets.toNat ≤ deposit.toNat * supply.toNat
  have hq_eq : q = (deposit.setWidth 128 * supply.setWidth 128) / (assets.setWidth 128) := by
    simp [q, BitVec.smtUDiv, ha128, BitVec.udiv_eq]
  have hq_bound : q.toNat ≤ 18446744073709551615 := by
    simp only [BitVec.ult, decide_eq_true_eq, Nat.not_lt] at hle
    simpa [q] using hle
  have hq_trunc : (q.setWidth 64).toNat = q.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hq_nat : q.toNat = (deposit.toNat * supply.toNat) / assets.toNat := by
    rw [hq_eq, BitVec.toNat_udiv, toNat_mul_setWidth128, toNat_setWidth128_eq]
  rw [hq_trunc, hq_nat]
  exact Nat.div_mul_le_self _ _

theorem bb9_safe (o : Oracle) (t : ObjTable) (v0 v1 v57 v58 : BitVec 64) (v59 : Bool)
    (h : v59 = true → v57.toNat * v0.toNat ≤ v58.toNat * v1.toNat) :
    Sym.SafeOutcome (DepositCert.bb9 o t v0 v1 v57 v58 v59) := by
  sea_passive_vcgen
  have hle := h a
  have hlt : (v58.setWidth 128 * v1.setWidth 128).ult (v57.setWidth 128 * v0.setWidth 128) = true := by
    rw [← h_v60, ← h_v61, ← h_v62, ← h_v63, ← h_v64, ← h_v65, ← h_v66]
    exact a_1
  simp only [BitVec.ult, decide_eq_true_eq] at hlt
  rw [toNat_mul_setWidth128, toNat_mul_setWidth128] at hlt
  omega

theorem bb4_safe (o : Oracle) (t : ObjTable) (v0 v1 v3 v4 v21 v44 : BitVec 64)
    (h : v44.toNat * v0.toNat ≤ v21.toNat * v1.toNat) :
    Sym.SafeOutcome (DepositCert.bb4 o t v0 v1 v3 v4 v21 v44) := by
  sea_passive_vcgen [bb9_safe]
  intro _
  have hov0 : BitVec.uaddOverflow v0 v21 = false := by grind
  have hov1 : BitVec.uaddOverflow v1 v44 = false := by grind
  have hadd0 : (v0 + v21).toNat = v0.toNat + v21.toNat :=
    BitVec.toNat_add_of_not_uaddOverflow (by simp [hov0])
  have hadd1 : (v1 + v44).toNat = v1.toNat + v44.toNat :=
    BitVec.toNat_add_of_not_uaddOverflow (by simp [hov1])
  subst_vars
  rw [hadd1, hadd0, Nat.add_mul, Nat.add_mul, Nat.mul_comm v1.toNat v0.toNat]
  exact Nat.add_le_add_left h _

theorem bb3_safe (o : Oracle) (t : ObjTable) (v0 v1 v3 v4 v21 : BitVec 64)
    (hv0 : v0 ≠ 0#64) :
    Sym.SafeOutcome (DepositCert.bb3 o t v0 v1 v3 v4 v21) := by
  sea_passive_vcgen [bb9_safe, bb4_safe]
  have hle : ¬ (18446744073709551615#128).ult
      ((v21.setWidth 128 * v1.setWidth 128).smtUDiv (v0.setWidth 128)) = true := by
    grind
  subst_vars
  exact floor_mul_le v21 v1 v0 hv0 hle

theorem bb0_safe (o : Oracle) (t : ObjTable) :
    Sym.SafeOutcome (DepositCert.bb0 o t) := by
  sea_passive_vcgen [bb9_safe, bb4_safe, bb3_safe]

theorem safe : Sea.Safe DepositCert.A.denote :=
  Sym.safe_of_cert DepositCert.A DepositCert.bb0 DepositCert.cert bb0_safe

/-- info: 'SeaBed.Tests.SymPassive.Deposit.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms safe

end Deposit

/-! ## 3. `SeaBed/Tests/sym_inflation.mlir` -/

namespace Inflation

sea_cert_multi_file SeaBed.Tests.SymPassive.InflationCert
  "./sym_inflation.mlir"

private theorem toNat_setWidth128_eq (x : BitVec 64) : (x.setWidth 128).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

private theorem toNat_mul_lt64 {a b : BitVec 128}
    (ha : a.toNat < 2 ^ 64) (hb : b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul]
  apply Nat.mod_eq_of_lt
  calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    _ = 2 ^ 128 := by decide

private theorem toNat_mul_setWidth128 (x y : BitVec 64) :
    (x.setWidth 128 * y.setWidth 128).toNat = x.toNat * y.toNat :=
  toNat_mul_lt64 (by rw [toNat_setWidth128_eq]; exact x.isLt)
    (by rw [toNat_setWidth128_eq]; exact y.isLt)

private theorem setWidth128_ne_zero {x : BitVec 64} (hx : x ≠ 0#64) : x.setWidth 128 ≠ 0#128 := by
  intro h
  apply hx
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat h
  rw [toNat_setWidth128_eq, BitVec.toNat_ofNat] at h1
  simpa using h1

private theorem add_max_ult_bounds {x y : BitVec 64}
    (h : (x + 18446744073709551615#64).ult y = true) :
    1 ≤ x.toNat ∧ x.toNat ≤ y.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq] at h
  have hx := x.isLt
  have hy := y.isLt
  have h184 : (18446744073709551615#64).toNat = 2 ^ 64 - 1 := by decide
  rw [BitVec.toNat_add, h184] at h
  by_cases hx0 : x.toNat = 0
  · simp only [hx0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 < 2 ^ 64)] at h
    omega
  · have hmod : (x.toNat + (2 ^ 64 - 1)) % 2 ^ 64 = x.toNat - 1 := by
      have hsub : x.toNat + (2 ^ 64 - 1) = (x.toNat - 1) + 2 ^ 64 := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at h
    omega

private theorem eq_mint_in_of_sum_eq {S A s_mint a_in : Nat}
    (hSA : S ≤ A) (hsm : s_mint * A ≤ a_in * S) (heq : S + s_mint = A + a_in) :
    s_mint = a_in := by
  by_cases hlt : S < A
  · have hlt2 : a_in < s_mint := by omega
    have hApos : 0 < A := by omega
    have hmul : a_in * S < s_mint * A := by
      calc a_in * S ≤ a_in * A := Nat.mul_le_mul_left a_in hSA
        _ < (a_in + 1) * A := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.lt_add_of_pos_right hApos
        _ ≤ s_mint * A := Nat.mul_le_mul_right A hlt2
    exact absurd hmul (Nat.not_lt.mpr hsm)
  · omega

theorem bb22_safe (o : Oracle) (t : ObjTable) (v15 v144 : BitVec 64)
    (h_lo : v15.toNat ≤ v144.toNat + 1) :
    Sym.SafeOutcome (InflationCert.bb22 o t v15 v144) := by
  sea_passive_vcgen
  exfalso
  have hlt : (v144.setWidth 128 + 1#128).ult (v15.setWidth 128) = true := by
    rw [← h_v148, ← h_v149, ← h_v150, ← h_v151, ← h_v152]
    exact a
  simp only [BitVec.ult, decide_eq_true_eq] at hlt
  have h15 : (v15.setWidth 128).toNat = v15.toNat := toNat_setWidth128_eq v15
  have h144 : (v144.setWidth 128).toNat = v144.toNat := toNat_setWidth128_eq v144
  have hsum : (v144.setWidth 128 + 1#128).toNat = v144.toNat + 1 := by
    rw [BitVec.toNat_add, h144, BitVec.toNat_ofNat]
    have hv := v144.isLt
    exact Nat.mod_eq_of_lt (by omega)
  rw [hsum, h15] at hlt
  omega

theorem bb21_safe (o : Oracle) (t : ObjTable) (v15 v102 v140 : BitVec 64) (v141 : Bool)
    (h_hi : v141 = true → v102.toNat + v140.toNat ≤ v15.toNat)
    (h_lo : v141 = true → v15.toNat ≤ v102.toNat + v140.toNat + 1) :
    Sym.SafeOutcome (InflationCert.bb21 o t v15 v102 v140 v141) := by
  sea_passive_vcgen [bb22_safe]
  exfalso
  have h1 := h_hi a
  have hov : BitVec.uaddOverflow v102 v140 = false := by grind
  have hgt : v15.ult (v102 + v140) = true := by
    have ha2 : v147 = true := by assumption
    have hv144 : v144 = v102 + v140 := by simp [h_v144, h_v143, hov, h_v142]
    rwa [h_v147, hv144] at ha2
  have hadd : (v102 + v140).toNat = v102.toNat + v140.toNat :=
    BitVec.toNat_add_of_not_uaddOverflow (by simp [hov])
  simp only [BitVec.ult, decide_eq_true_eq] at hgt
  omega

theorem bb18_safe (o : Oracle) (t : ObjTable) (v15 v95 v96 v97 v98 v99 v102 v119 : BitVec 64)
    (h_hi : v102.toNat + v119.toNat ≤ v15.toNat)
    (h_lo : v15.toNat ≤ v102.toNat + v119.toNat + 1) :
    Sym.SafeOutcome (InflationCert.bb18 o t v15 v95 v96 v97 v98 v99 v102 v119) := by
  sea_passive_vcgen [bb21_safe]

theorem bb15_safe (o : Oracle) (t : ObjTable) (v15 v95 v96 v97 v98 v99 v100 : BitVec 64)
    (v101 : Bool)
    (h100_le : v101 = true → v100.toNat ≤ v15.toNat)
    (h_ub : v101 = true → v99.toNat * v96.toNat ≤ v100.toNat * v95.toNat)
    (h_lb : v101 = true → (v100.toNat - 1) * v95.toNat ≤ v99.toNat * v96.toNat)
    (h_eq : v101 = true → v95 = v96 → v99 = v100) :
    Sym.SafeOutcome (InflationCert.bb15 o t v15 v95 v96 v97 v98 v99 v100 v101) := by
  sea_passive_vcgen [bb18_safe, bb21_safe]
  · have hle := h100_le a
    have hub := h_ub a
    have hcond : (v99 + 18446744073709551615#64).ult v95 = true := by
      have : v105 = true := by assumption
      rwa [h_v105, h_v104, h_v103] at this
    have ⟨_, h99_le⟩ := add_max_ult_bounds hcond
    have hv95 : v95 ≠ 0#64 := fun h0 => by rw [h0, BitVec.toNat_ofNat] at h99_le; omega
    have hv95_128 : v95.setWidth 128 ≠ 0#128 := setWidth128_ne_zero hv95
    have hq_lt : v113.toNat < 2 ^ 64 := by
      have : v115 = true := by assumption
      rw [h_v115, h_v114] at this
      simp only [BitVec.ult, decide_eq_true_eq] at this
      exact this
    have hq_trunc : (v113.setWidth 64).toNat = v113.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hq_lt]
    have hq_eq : v113 = v111 / v112 := by
      rw [h_v113, h_v112]; simp [BitVec.smtUDiv, hv95_128, BitVec.udiv_eq]
    have hq_nat : v113.toNat = (v99.toNat * v96.toNat) / v95.toNat := by
      rw [hq_eq, h_v111, h_v112, h_v109, h_v110, BitVec.toNat_udiv,
        toNat_mul_setWidth128, toNat_setWidth128_eq]
    have h_div_le : (v99.toNat * v96.toNat) / v95.toNat ≤ v100.toNat :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm v95.toNat v100.toNat]; exact hub)
    have h102_eq : (v15 - v100).toNat + v100.toNat = v15.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]; omega
    rw [h_v102, h_v116, hq_trunc, hq_nat]
    omega
  · have hle := h100_le a
    have hlb := h_lb a
    have hcond : (v99 + 18446744073709551615#64).ult v95 = true := by
      have : v105 = true := by assumption
      rwa [h_v105, h_v104, h_v103] at this
    have ⟨_, h99_le⟩ := add_max_ult_bounds hcond
    have hv95 : v95 ≠ 0#64 := fun h0 => by rw [h0, BitVec.toNat_ofNat] at h99_le; omega
    have hv95_128 : v95.setWidth 128 ≠ 0#128 := setWidth128_ne_zero hv95
    have hq_lt : v113.toNat < 2 ^ 64 := by
      have : v115 = true := by assumption
      rw [h_v115, h_v114] at this
      simp only [BitVec.ult, decide_eq_true_eq] at this
      exact this
    have hq_trunc : (v113.setWidth 64).toNat = v113.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hq_lt]
    have hq_eq : v113 = v111 / v112 := by
      rw [h_v113, h_v112]; simp [BitVec.smtUDiv, hv95_128, BitVec.udiv_eq]
    have hq_nat : v113.toNat = (v99.toNat * v96.toNat) / v95.toNat := by
      rw [hq_eq, h_v111, h_v112, h_v109, h_v110, BitVec.toNat_udiv,
        toNat_mul_setWidth128, toNat_setWidth128_eq]
    have hv95_pos : 0 < v95.toNat := by
      by_cases h0 : v95.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hv95
      · omega
    have h_le_div : v100.toNat - 1 ≤ (v99.toNat * v96.toNat) / v95.toNat :=
      (Nat.le_div_iff_mul_le hv95_pos).mpr hlb
    have h102_eq : (v15 - v100).toNat + v100.toNat = v15.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]; omega
    rw [h_v102, h_v116, hq_trunc, hq_nat]
    omega

theorem bb9_safe (o : Oracle) (t : ObjTable) (v0 v1 v3 v4 v15 v16 v69 v70 : BitVec 64)
    (h16_le : v16.toNat ≤ v15.toNat)
    (hSA : v1.toNat ≤ v0.toNat)
    (h_ub : v69.toNat * v0.toNat ≤ v70.toNat * v1.toNat)
    (h_lb : (v70.toNat - 1) * v1.toNat ≤ v69.toNat * v0.toNat) :
    Sym.SafeOutcome (InflationCert.bb9 o t v0 v1 v3 v4 v15 v16 v69 v70) := by
  sea_passive_vcgen [bb15_safe]
  · intro _
    have hcond : (v70 + 18446744073709551615#64).ult v16 = true := by
      have : v73 = true := by assumption
      rwa [h_v73, h_v72, h_v71] at this
    have ⟨_, h70_16⟩ := add_max_ult_bounds hcond
    omega
  · intro _
    have hov0 : BitVec.uaddOverflow v0 v70 = false := by
      have : v78 = false := by assumption
      rwa [h_v78] at this
    have hov1 : BitVec.uaddOverflow v1 v69 = false := by
      have : v83 = false := by assumption
      rwa [h_v83] at this
    have h77_eq : v77.toNat = v0.toNat + v70.toNat := by
      rw [h_v77]; exact BitVec.toNat_add_of_not_uaddOverflow (by simp [hov0])
    have h82_eq : v82.toNat = v1.toNat + v69.toNat := by
      rw [h_v82]; exact BitVec.toNat_add_of_not_uaddOverflow (by simp [hov1])
    rw [h77_eq, h82_eq, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add h_ub (by rw [Nat.mul_comm]; exact Nat.le_refl _)
  · intro _
    have hov0 : BitVec.uaddOverflow v0 v70 = false := by grind
    have hov1 : BitVec.uaddOverflow v1 v69 = false := by grind
    have h77_eq : v77.toNat = v0.toNat + v70.toNat := by
      rw [h_v77]; exact BitVec.toNat_add_of_not_uaddOverflow (by simp [hov0])
    have h82_eq : v82.toNat = v1.toNat + v69.toNat := by
      rw [h_v82]; exact BitVec.toNat_add_of_not_uaddOverflow (by simp [hov1])
    rw [h77_eq, h82_eq, Nat.mul_add, Nat.mul_add]
    have h1 : (v70.toNat - 1) * v69.toNat ≤ v70.toNat * v69.toNat :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    rw [Nat.mul_comm v69.toNat v70.toNat]
    exact Nat.add_le_add h_lb h1
  · intro _ heq
    have hov0 : BitVec.uaddOverflow v0 v70 = false := by grind
    have hov1 : BitVec.uaddOverflow v1 v69 = false := by grind
    have h77_eq : v77.toNat = v0.toNat + v70.toNat := by
      rw [h_v77]; exact BitVec.toNat_add_of_not_uaddOverflow (by simp [hov0])
    have h82_eq : v82.toNat = v1.toNat + v69.toNat := by
      rw [h_v82]; exact BitVec.toNat_add_of_not_uaddOverflow (by simp [hov1])
    have heq' : v82.toNat = v77.toNat := congrArg BitVec.toNat heq
    rw [h82_eq, h77_eq] at heq'
    exact BitVec.eq_of_toNat_eq (eq_mint_in_of_sum_eq hSA h_ub heq')

theorem bb6_safe (o : Oracle) (t : ObjTable) (v0 v1 v3 v4 v15 v16 : BitVec 64)
    (v33 : BitVec 128) (v39 : BitVec 64) (v52 v53 : BitVec 128)
    (h16_le : v16.toNat ≤ v15.toNat)
    (hSA : v1.toNat ≤ v0.toNat)
    (hv1 : v1 ≠ 0#64)
    (hv33 : v33 = v1.setWidth 128)
    (hv52 : v52.toNat = v39.toNat * v0.toNat)
    (hv53 : v53 = v52.smtUDiv v33)
    (hv53_lt : v53.toNat < 2 ^ 64) :
    Sym.SafeOutcome (InflationCert.bb6 o t v0 v1 v3 v4 v15 v16 v33 v39 v52 v53) := by
  have hv1_128 : v33 ≠ 0#128 := by rw [hv33]; exact setWidth128_ne_zero hv1
  have hv53_eq : v53 = v52 / v33 := by
    rw [hv53]; simp [BitVec.smtUDiv, hv1_128, BitVec.udiv_eq]
  have hv59_toNat : (v53.setWidth 64).toNat = v53.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hv53_lt]
  have hv53_nat : v53.toNat = (v39.toNat * v0.toNat) / v1.toNat := by
    rw [hv53_eq, BitVec.toNat_udiv, hv52, hv33, toNat_setWidth128_eq]
  have hv1_pos : 0 < v1.toNat := by
    by_cases h0 : v1.toNat = 0
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hv1
    · omega
  have h60_nat : (v53 * v33).toNat = v53.toNat * v1.toNat := by
    rw [hv33, toNat_mul_lt64 hv53_lt (by rw [toNat_setWidth128_eq]; exact v1.isLt),
      toNat_setWidth128_eq]
  sea_passive_vcgen [bb15_safe, bb9_safe]
  · rw [h_v59, hv59_toNat, hv53_nat]
    calc ((v39.toNat * v0.toNat) / v1.toNat - 1) * v1.toNat
        ≤ ((v39.toNat * v0.toNat) / v1.toNat) * v1.toNat := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ v39.toNat * v0.toNat := Nat.div_mul_le_self _ _
  · have hadd : (v53.setWidth 64 + 1#64).toNat = (v53.setWidth 64).toNat + 1 := by
      have hov : BitVec.uaddOverflow (v53.setWidth 64) 1#64 = false := by grind
      rw [BitVec.toNat_add_of_not_uaddOverflow (by simp [hov])]
      rfl
    rw [h_v63, h_v62, h_v59, hadd, hv59_toNat, hv53_nat, Nat.mul_comm _ v1.toNat]
    exact Nat.le_of_lt (Nat.lt_mul_div_succ _ hv1_pos)
  · have hadd : (v53.setWidth 64 + 1#64).toNat = (v53.setWidth 64).toNat + 1 := by
      have hov : BitVec.uaddOverflow (v53.setWidth 64) 1#64 = false := by grind
      rw [BitVec.toNat_add_of_not_uaddOverflow (by simp [hov])]
      rfl
    rw [h_v63, h_v62, h_v59, hadd, Nat.add_sub_cancel, hv59_toNat, hv53_nat]
    exact Nat.div_mul_le_self _ _

theorem bb0_safe (o : Oracle) (t : ObjTable) :
    Sym.SafeOutcome (InflationCert.bb0 o t) := by
  sea_passive_vcgen [bb15_safe, bb9_safe, bb6_safe]
  · rw [h_v17] at a_4
    simpa [BitVec.ule] using a_4
  · have hv : v1 = v0 := by
      have h25 : v25 = true := by assumption
      rw [h_v25] at h25
      simpa using h25
    rw [hv]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  · rw [h_v17] at a_4
    simpa [BitVec.ule] using a_4
  · rw [h_v10] at a_2
    simpa [BitVec.ule] using a_2
  · have h38 : v38 = false := by
      rw [h_v42] at a_8
      cases h : v38 <;> simp_all
    have hq1_lt : v36.toNat < 2 ^ 64 := by
      rw [h_v38, h_v37] at h38
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h38
      have h184 : (18446744073709551615#128).toNat = 2 ^ 64 - 1 := by decide
      rw [h184] at h38
      omega
    have hv39 : v39.toNat = v36.toNat := by
      rw [h_v39, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hq1_lt]
    rw [h_v52, h_v35, toNat_mul_lt64 hq1_lt (by rw [toNat_setWidth128_eq]; exact v0.isLt),
      toNat_setWidth128_eq, hv39]
  · rw [h_v55, h_v54] at a_10
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at a_10
    have h184 : (18446744073709551615#128).toNat = 2 ^ 64 - 1 := by decide
    rw [h184] at a_10
    omega

theorem safe : Sea.Safe InflationCert.A.denote :=
  Sym.safe_of_cert InflationCert.A InflationCert.bb0 InflationCert.cert bb0_safe

/-- info: 'SeaBed.Tests.SymPassive.Inflation.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms safe

end Inflation

end SeaBed.Tests.SymPassive
