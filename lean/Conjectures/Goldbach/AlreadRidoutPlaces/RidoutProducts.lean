import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.RidoutLifting

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 乘合各处的正因子，推导逼近误差所需的乘积界。 -/

/- P.M64804 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.HmByC
   直接导入 P.M50060、P.M81816、P.M03987。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 从纵坐标的对数中扣去轴上系数贡献，得剩余因子的高度下界。 原名 w439130.v447140.w823559。-/
theorem remainingHeightLower {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hy : 0 < y)
    (hu : residualCoordinate a₀ y m * commonValuationPart a₀ y m = y.natAbs) (hc : commonValuationPart a₀ y m ∣ a₀.natAbs) :
    Real.log y - Real.log |(a₀ : ℝ)| ≤ intHt (residualCoordinate a₀ y m : ℤ) := by
  have hLiouville_3 : (0 : ℝ) < y := by exact_mod_cast hy
  have hnatImpl : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hyR : ((residualCoordinate a₀ y m : ℕ) : ℝ) * (commonValuationPart a₀ y m : ℕ) = y := by
    rw [← Nat.cast_mul, hu, hnatImpl, abs_of_pos hLiouville_3]
  have hc1 : commonValuationPart a₀ y m ≤ a₀.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hc
  have hByIdentity_94 : ((commonValuationPart a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← hnatImpl]
    exact_mod_cast hc1
  have hcpos : 0 < ((commonValuationPart a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (commonValuationPart a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hyR
      exact absurd hyR hLiouville_3.ne
    · exact_mod_cast h0
  have hValuationEqZeroLtIff_2 : 0 < ((residualCoordinate a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (residualCoordinate a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hyR
      exact absurd hyR hLiouville_3.ne
    · exact_mod_cast h0
  have hu1 : (1 : ℝ) ≤ ((residualCoordinate a₀ y m : ℕ) : ℝ) := by
    have : 0 < residualCoordinate a₀ y m := by exact_mod_cast hValuationEqZeroLtIff_2
    exact_mod_cast this
  have hlu : intHt (residualCoordinate a₀ y m : ℤ) = Real.log ((residualCoordinate a₀ y m : ℕ) : ℝ) := by
    rw [intHt, Int.cast_natCast, abs_of_pos hValuationEqZeroLtIff_2, max_eq_right hu1]
  have hLogBound_51 : Real.log y = Real.log ((residualCoordinate a₀ y m : ℕ) : ℝ) + Real.log ((commonValuationPart a₀ y m : ℕ) : ℝ) := by
    rw [← Real.log_mul hValuationEqZeroLtIff_2.ne' hcpos.ne', hyR]
  have hlc : Real.log ((commonValuationPart a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log hcpos hByIdentity_94
  rw [hlu]
  linarith
/-- 用例外素因子的乘积给出相应因子的对数界。 原名 w439130.v447140.w853024。-/
theorem valueLogByExceptional {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hm : m ≠ 0) (hs : separatedValuePart a₀ y m ∣ m.natAbs)
    (hq : m.natAbs / separatedValuePart a₀ y m ∣ a₀.natAbs) :
    Real.log |(m : ℝ)| - Real.log |(a₀ : ℝ)| ≤ Real.log (separatedValuePart a₀ y m) := by
  have hnatImpl : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hm0 : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have ha0 : 0 < a₀.natAbs := Int.natAbs_pos.mpr ha
  have hSqrtPosIdentity : 0 < separatedValuePart a₀ y m := Nat.pos_of_dvd_of_pos hs hm0
  have hCastPosIdentity : 0 < m.natAbs / separatedValuePart a₀ y m := Nat.pos_of_dvd_of_pos hq ha0
  have hMulLeM : ((separatedValuePart a₀ y m : ℕ) : ℝ) * ((m.natAbs / separatedValuePart a₀ y m : ℕ) : ℝ) = |(m : ℝ)| := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hs, hnatImpl]
  have hNatAbsEqBy_5 : ((m.natAbs / separatedValuePart a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← hnatImpl]
    exact_mod_cast Nat.le_of_dvd ha0 hq
  have hSMemR : (0 : ℝ) < (separatedValuePart a₀ y m : ℕ) := by exact_mod_cast hSqrtPosIdentity
  have hNatAbsIdentity_8 : (0 : ℝ) < ((m.natAbs / separatedValuePart a₀ y m : ℕ) : ℝ) := by exact_mod_cast hCastPosIdentity
  have h1 : Real.log |(m : ℝ)| = Real.log ((separatedValuePart a₀ y m : ℕ) : ℝ) + Real.log ((m.natAbs / separatedValuePart a₀ y m : ℕ) : ℝ) := by
    rw [← hMulLeM, Real.log_mul hSMemR.ne' hNatAbsIdentity_8.ne']
  have h2 : Real.log ((m.natAbs / separatedValuePart a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log hNatAbsIdentity_8 hNatAbsEqBy_5
  linarith
set_option maxHeartbeats 400000 in
set_option maxHeartbeats 1800000 in
/-- 将整数分解、截断赋值和高度估计合成二元式下界。 原名 w439130.v447140.w803237。-/
theorem combineGroupedHeights : packageTruncationConditions := by
  intro hM hS hT hE hFG matrixCondition_92 n d k r K h e t₀ J₀ Q κ β _ hG hN hC F hF hValueNeZero_50 x y hx hy hxy hxH fractionInProof hm cardUnionLe_2
  -- 记首项、取值为 a₀、m。两者非零，下面可对绝对值取对数。
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℤ, evalPair F 1 0 = a₀ := ⟨_, rfl⟩
  obtain ⟨m, hmdImpl⟩ : ∃ m : ℤ, evalPair F x y = m := ⟨_, rfl⟩
  have hLiouville_4 : a₀ ≠ 0 := ha₀ ▸ hValueNeZero_50
  have hm' : m ≠ 0 := hmdImpl ▸ hm
  by_contra hcon
  push Not at hcon
  rw [hmdImpl] at hcon
  have hG' := hG
  obtain ⟨hh, ht₀, hzeroZMOD, hn0Impl, _, hhk, hHzeroZMODHG, hdk, hrk, aevalCoeff_5, hdt, hr2Impl, _, hIsRootEqMemRoots, hHzeroZMODHG_2, _⟩ := hG'
  have hk1Impl : 1 ≤ k := by omega
  have hk2Impl : 2 ≤ k := by omega
  have hAddIdentity_47 : d ≤ k := by omega
  have hPowIdentity_400 : r ^ 2 + 1 ≤ k := by linarith
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hValueEqZero_15 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hk0Impl : (0 : ℝ) < k := by linarith
  have hAddIdentity_104 : ((K : ℝ) + e) ≤ k := by exact_mod_cast hHzeroZMODHG
  have hAddEqHzeroZMOD_2 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hzeroZMOD
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hValueNeZero_50 (by simp [evalPair])
  have hL1Impl : 1 ≤ formMass F := formMassLower hF0
  obtain ⟨linearMapFstAdd, hLogInProof_19⟩ : ∃ linearMapFstAdd : ℝ, linearMapFstAdd = Real.log (formMass F) := ⟨_, rfl⟩
  have hLogNonnegIdentity_5 : 0 ≤ linearMapFstAdd := hLogInProof_19 ▸ Real.log_nonneg hL1Impl
  -- 以较小的坐标为统一高度 H，借助两坐标的可比性约束较大的坐标。
  obtain ⟨H, differentiableOnBall_4⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← differentiableOnBall_4] at cardUnionLe_2 hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hAevalIdentity_5 : H ≤ x := differentiableOnBall_4 ▸ min_le_left _ _
  have polynomialEval_20 : H ≤ y := differentiableOnBall_4 ▸ min_le_right _ _
  have expInProof_149 : 1 ≤ H := differentiableOnBall_4 ▸ le_min hx1 hy1
  have hH0 : 0 < H := by linarith
  have hAddEqBy_78 : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [differentiableOnBall_4, h2]
      nlinarith
    · rw [differentiableOnBall_4, h2]
      exact h1
  have hAddEqBy_9 : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast fractionInProof
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [differentiableOnBall_4, h2]
      exact h1
    · rw [differentiableOnBall_4, h2]
      nlinarith
  obtain ⟨logInProof_23, hLogInProof_9⟩ : ∃ logInProof_23 : ℝ, logInProof_23 = Real.log H := ⟨_, rfl⟩
  rw [← hLogInProof_9] at cardUnionLe_2 hcon
  unfold quadraticBudget at cardUnionLe_2
  push_cast at cardUnionLe_2
  rw [← hLogInProof_19] at cardUnionLe_2
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = ((k : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hcd] at cardUnionLe_2
  have hc1 : 1 ≤ c := hcd ▸ one_le_pow₀ (by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hcs : c * linearMapFstAdd = (k : ℝ) * k * linearMapFstAdd + 2 * k * linearMapFstAdd + linearMapFstAdd := by rw [hcd]; ring
  have hTotalDegreeLePow : c = (k : ℝ) * k + 2 * k + 1 := by rw [hcd]; ring
  have hAddEqCastNonneg : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hJcImpl : (J₀ : ℝ) * 1 ≤ J₀ * c := mul_le_mul_of_nonneg_left hc1 hAddEqCastNonneg
  have hQc : (Q : ℝ) * linearMapFstAdd * 1 ≤ Q * linearMapFstAdd * c := mul_le_mul_of_nonneg_left hc1 (mul_nonneg hAevalGtElim hLogNonnegIdentity_5)
  have hn1 : (0 : ℝ) ≤ Q * c := mul_nonneg hAevalGtElim hc0
  have hn2 : (0 : ℝ) ≤ J₀ * c * linearMapFstAdd := mul_nonneg (mul_nonneg hAddEqCastNonneg hc0) hLogNonnegIdentity_5
  have hn3 : (0 : ℝ) ≤ Q * c * linearMapFstAdd := mul_nonneg (mul_nonneg hAevalGtElim hc0) hLogNonnegIdentity_5
  have hLeTransIdentity : (0 : ℝ) ≤ c * linearMapFstAdd := mul_nonneg hc0 hLogNonnegIdentity_5
  have hPowEqLeTrans_12 : (0 : ℝ) ≤ J₀ * c := mul_nonneg hAddEqCastNonneg hc0
  have hbig : c * (1 + linearMapFstAdd) ≤ logInProof_23 := by linarith
  have hJ₀ : (J₀ : ℝ) ≤ logInProof_23 := by linarith
  have hQl : (Q : ℝ) * linearMapFstAdd ≤ logInProof_23 := by linarith
  have hLogIdentity_170 : 1 ≤ logInProof_23 := by linarith
  have hLogEqLogNonneg_48 : 0 < logInProof_23 := by linarith
  have hImPosIdentity : (0 : ℝ) ≤ (k : ℝ) * k * linearMapFstAdd := by positivity
  have hLogIdentity_264 : (k : ℝ) * k + 2 * k * linearMapFstAdd ≤ logInProof_23 := by linarith
  have hMulEqLeMulOfOneLeLeft_23 : linearMapFstAdd ≤ (k : ℝ) * linearMapFstAdd := le_mul_of_one_le_left hLogNonnegIdentity_5 (by exact_mod_cast hk1Impl)
  have hLdNonneg : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hLogEqLogNonneg_31 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hLogEqBy_5 : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → intHt v ≤ Real.log ((d : ℝ) + 2) + logInProof_23 := by
    intro v hv1 hvH
    have hv0Impl : (0 : ℝ) < v := by linarith
    have hvne : v ≠ 0 := by exact_mod_cast hv0Impl.ne'
    have hd2Impl : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [Liouville.logHeightOfNonzero hvne, abs_of_pos hv0Impl, hLogInProof_9, ← Real.log_mul hd2Impl hH0.ne']
    exact Real.log_le_log hv0Impl hvH
  have hLogEqBy_156 : ∀ v : ℤ, H ≤ (v : ℝ) → logInProof_23 ≤ intHt v := by
    intro v hvAux
    have hv0Impl : (0 : ℝ) < v := by linarith
    have hvne : v ≠ 0 := by exact_mod_cast hv0Impl.ne'
    rw [Liouville.logHeightOfNonzero hvne, abs_of_pos hv0Impl, hLogInProof_9]
    exact Real.log_le_log hH0 hvAux
  have hLogLeLx := hLogEqBy_5 x hx1 hAddEqBy_78
  have hLogBound_51 := hLogEqBy_5 y hy1 hAddEqBy_9
  have hLhsIdentity := hLogEqBy_156 x hAevalIdentity_5
  have hLiouville := hLogEqBy_156 y polynomialEval_20
  -- 放大对数高度得到 J，随后把窗口宽度和各阈值改写成相对 J 的比例。
  obtain ⟨J, hJdImpl⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * logInProof_23 := ⟨_, rfl⟩
  have hJ0Impl : 0 < J := by
    rw [hJdImpl]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this hLogEqLogNonneg_48
  have extInProof_18 : J / 4 = ((d : ℝ) + 2) * logInProof_23 := by rw [hJdImpl]; ring
  have hLogEqBy_186 : logInProof_23 ≤ J := by
    have := mul_nonneg hd0Impl hLogEqLogNonneg_48.le
    rw [hJdImpl]; linarith
  obtain ⟨lam, hLamIdentity_17⟩ : ∃ lam : ℝ, lam = logInProof_23 / J := ⟨_, rfl⟩
  obtain ⟨s, hsdImpl⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hsdImpl]; positivity
  have hLamNonneg_2 : 0 ≤ lam := by
    rw [hLamIdentity_17]
    exact div_nonneg hLogEqLogNonneg_48.le hJ0Impl.le
  obtain ⟨w, hWLeD⟩ : ∃ w : ℝ, w = s * logInProof_23 := ⟨_, rfl⟩
  have hAddEqLog : ((K : ℝ) + e) * w = logInProof_23 := by
    rw [hWLeD, hsdImpl]
    field_simp
  have hw0 : 0 ≤ w := by rw [hWLeD]; positivity
  have hwk : ((k : ℝ) + 2) * (1 + linearMapFstAdd) ≤ w := by
    have h1 : (k : ℝ) * (((k : ℝ) + 2) * (1 + linearMapFstAdd)) ≤ k * w := by
      have h2 : ((K : ℝ) + e) * w ≤ k * w := mul_le_mul_of_nonneg_right hAddIdentity_104 hw0
      linarith
    exact le_of_mul_le_mul_left h1 hk0Impl
  have hd1Impl : (1 : ℝ) ≤ d := by
    have : 3 ≤ d := by assumption
    exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨lm, hLogInProof_17⟩ : ∃ lm : ℝ, lm = Real.log |(m : ℝ)| := ⟨_, rfl⟩
  have hLiouvilleIdentity_2 : intHt m = lm := by rw [hLogInProof_17]; exact Liouville.logHeightOfNonzero hm'
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm'
    exact_mod_cast this
  have hLmNonneg : 0 ≤ lm := hLogInProof_17 ▸ Real.log_nonneg hm1
  have hLogEqBy_253 : lm ≤ linearMapFstAdd + d * Real.log ((d : ℝ) + 2) + d * logInProof_23 := by
    have hClosedBallMembership : (0 : ℝ) < ((d : ℝ) + 2) * H := by positivity
    have hxa : |(x : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact hAddEqBy_78
    have hya : |(y : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact hAddEqBy_9
    have h1 := binaryValueUpper hF.1 hxa hya
    rw [hmdImpl] at h1
    have h2 := Real.log_le_log (lt_of_lt_of_le one_pos hm1) h1
    rw [Real.log_mul (lt_of_lt_of_le one_pos hL1Impl).ne' (pow_pos hClosedBallMembership _).ne', Real.log_pow,
      Real.log_mul (by positivity : (0 : ℝ) < (d : ℝ) + 2).ne' hH0.ne'] at h2
    rw [hLogInProof_17, hLogInProof_19, hLogInProof_9]
    linarith
  have hAddEqBy_136 : (d : ℝ) * ((d : ℝ) + 1) ≤ k * k := by
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    have h2 : (d : ℝ) ≤ k := by linarith
    exact mul_le_mul h2 this (by positivity) hk0Impl.le
  have hLogEqMulLeMulOfNonnegLeft_11 : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hLdNonneg hd0Impl
  have hLogIdentity_252 : lm ≤ ((d : ℝ) + 1) * logInProof_23 := by linarith
  have hLiouville_5 : lm ≤ J / 4 := by rw [extInProof_18]; linarith
  have hLogEqBy_347 : lm ≤ d * (1 + s) * logInProof_23 := by
    have h1 : (d : ℝ) * (((k : ℝ) + 2) * (1 + linearMapFstAdd)) ≤ d * w := mul_le_mul_of_nonneg_left hwk hd0Impl
    have h2 : (d : ℝ) * ((d : ℝ) + 1) ≤ d * ((k : ℝ) + 2) := by
      have : (d : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      exact mul_le_mul_of_nonneg_left this hd0Impl
    have h3 : (0 : ℝ) ≤ (d : ℝ) * k * linearMapFstAdd := by positivity
    have h4 : linearMapFstAdd ≤ d * linearMapFstAdd := le_mul_of_one_le_left hLogNonnegIdentity_5 hd1Impl
    have h5 : d * (1 + s) * logInProof_23 = d * logInProof_23 + d * w := by rw [hWLeD]; ring
    rw [h5]
    linarith
  have inlInr : 0 ≤ truncatedLogVal (n - 1) m := by
    unfold truncatedLogVal
    exact Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg l)
  have hMulEqBy_192 : 0 ≤ (d : ℝ) - κ - 2 * β := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hLogEqLogNonneg_48
    linarith
  have hSqrtBound_3 : β ≤ d := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hAddIdentity_194 : (2 * n * ((d : ℝ) + 1) : ℝ) ≤ β * r := by exact_mod_cast hIsRootEqMemRoots
  have hnr : n ≤ r := by
    have h1 : (2 * (n : ℝ)) * ((d : ℝ) + 1) < (r : ℝ) * ((d : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right hSqrtBound_3 hr0.le
      linarith
    have h2 : 2 * (n : ℝ) < r := lt_of_mul_lt_mul_right h1 (by positivity)
    have h3 : 2 * n < r := by exact_mod_cast h2
    omega
  have sqrtLog_7 : (n : ℝ) / r * lm ≤ β / 2 * logInProof_23 := by
    have h1 : (n : ℝ) / r * lm ≤ (n : ℝ) / r * (((d : ℝ) + 1) * logInProof_23) :=
      mul_le_mul_of_nonneg_left hLogIdentity_252 (by positivity)
    have h2 : (n : ℝ) / r * ((d : ℝ) + 1) ≤ β / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
      linarith
    have h3 : (n : ℝ) / r * (((d : ℝ) + 1) * logInProof_23) = (n : ℝ) / r * ((d : ℝ) + 1) * logInProof_23 := by ring
    have h4 := mul_le_mul_of_nonneg_right h2 hLogEqLogNonneg_48.le
    linarith
  obtain ⟨la, hSubringIdentityNeValuation⟩ : ∃ la : ℝ, la = Real.log |(a₀ : ℝ)| := ⟨_, rfl⟩
  have ha1Impl : (1 : ℝ) ≤ |(a₀ : ℝ)| := by
    have : (1 : ℤ) ≤ |a₀| := Int.one_le_abs hLiouville_4
    exact_mod_cast this
  have hALeL : |(a₀ : ℝ)| ≤ formMass F := by
    have h1 := binaryValueUpper (X := 1) hF.1 (x := 1) (y := 0) (by simp) (by simp)
    rw [ha₀] at h1
    simpa using h1
  have hLamNeZero : 0 ≤ la := hSubringIdentityNeValuation ▸ Real.log_nonneg ha1Impl
  have hLogLeLogIdentity : la ≤ linearMapFstAdd := by rw [hSubringIdentityNeValuation, hLogInProof_19]; exact Real.log_le_log (lt_of_lt_of_le one_pos ha1Impl) hALeL
  have hla : 2 * (k : ℝ) * la ≤ logInProof_23 := by
    have h1 : (k : ℝ) * la ≤ k * linearMapFstAdd := mul_le_mul_of_nonneg_left hLogLeLogIdentity hk0Impl.le
    have h2 : (0 : ℝ) ≤ (k : ℝ) * k := by positivity
    linarith
  -- 分解 m 的素因子贡献，分别计入截断项和由首项引入的重数。
  obtain ⟨hu, hcd, hNeHm, hmqImpl, _⟩ := hS a₀ y m hLiouville_4 hy.ne' hm'
    (fun l j hl h1 h2 => by rw [← ha₀]; exact hM d F x y l j hF.1 hxy hl h1 (by rw [hmdImpl]; exact h2))
  obtain ⟨lieSubalgebraLieSpan, hElimInr_2⟩ : ∃ lieSubalgebraLieSpan : ℝ, lieSubalgebraLieSpan = intHt ((residualCoordinate a₀ y m : ℕ) : ℤ) := ⟨_, rfl⟩
  have hlu : logInProof_23 - la ≤ lieSubalgebraLieSpan := by
    have h1 := remainingHeightLower hLiouville_4 hy hu hcd
    have hLogEqLogLeLog_55 : logInProof_23 ≤ Real.log y := by rw [hLogInProof_9]; exact Real.log_le_log hH0 polynomialEval_20
    rw [hElimInr_2]
    rw [← hSubringIdentityNeValuation] at h1
    linarith
  clear hu
  obtain ⟨G, differentiableAtInProof_33⟩ : ∃ G : ℝ, G = ∑ i ∈ Finset.range (r ^ 2 + 1),
      ((i - (n - 1) : ℕ) : ℝ) * Real.log (bucketBase r i a₀ y m) := ⟨_, rfl⟩
  have hLogEqBy_338 : lm - la ≤ Real.log (separatedValuePart a₀ y m) := by
    rw [hLogInProof_17, hSubringIdentityNeValuation]
    exact valueLogByExceptional hLiouville_4 hm' hNeHm hmqImpl
  have subgroupInProof_125 : lm - la - (d - κ) * logInProof_23 + 3 / 2 * β * logInProof_23 ≤ G := by
    have h1 := hFG hT n r a₀ y m hr2Impl hnr (by omega) hm'
    rw [← hLogInProof_17, ← differentiableAtInProof_33] at h1
    linarith
  obtain ⟨hValueNonneg_24, hLamNonneg_3⟩ := normalizedBalance matrixCondition_92 hG hLogEqLogNonneg_48 hJdImpl hLamIdentity_17 hsdImpl hLamNeZero hla hLmNonneg hLogEqBy_347 hlu subgroupInProof_125
  obtain ⟨hSubMemIdeal_2, hLamNonneg_4⟩ := coordinateHeightBalance hG hLogEqLogNonneg_48 hLhsIdentity hLiouville hJdImpl hLamIdentity_17 hsdImpl
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * logInProof_23 := le_mul_of_one_le_right (by linarith) hLogIdentity_170
  have hxJ : intHt x ≤ J / 4 := by rw [extInProof_18]; linarith
  have hyJImpl : intHt y ≤ J / 4 := by rw [extInProof_18]; linarith
  have hIsLocalRingEqIdeal : intHt (evalPair F x y) ≤ J / 4 := by rw [hmdImpl, hLiouvilleIdentity_2]; exact hLiouville_5
  have hzJ : ∀ l, intHt (encodedPoint r F x y l) ≤ J / 4 := groupedCoordinatesHeight hM hS hT hE hF.1 hValueNeZero_50 hy hxy hm hr2Impl hxJ hyJImpl hIsLocalRingEqIdeal
  have hOneLeCastIdentity_2 : intHt (1 : ℤ) ≤ J / 4 := by
    rw [Liouville.smallLogHeight (by norm_num)]
    linarith
  have hEvalEqBy_7 : ∀ j f, intHt (eval (encodedPoint r F x y) (groupGenerators (r ^ 2 + 1) j f)) ≤ J / 4 := by
    intro j f
    rcases j with _ | j <;> rcases f with f | f
    · fin_cases f
      · simpa [groupGenerators] using hzJ (Sum.inl 3)
      · simpa [groupGenerators] using hOneLeCastIdentity_2
    · simpa [groupGenerators] using hzJ (Sum.inr (f, 0))
    · fin_cases f
      · simpa [groupGenerators] using hzJ (Sum.inl 0)
      · simpa [groupGenerators] using hzJ (Sum.inl 1)
    · simpa [groupGenerators] using hOneLeCastIdentity_2
  -- 保留能给出非消失见证的次数 D，下一步把取值条件编码为有限坐标。
  obtain ⟨D, hD0, hDl, transcendentalZMod⟩ := hN F hF hValueNeZero_50
  have hM0Impl : x * y * m * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hm') hD0
  have hLiouville_6 : intHt m ≤ J / 4 := by rw [hLiouvilleIdentity_2]; exact hLiouville_5
  have lamInProof_80 : intHt (x * y * m * D) ≤ k * J := by
    have h1 := Liouville.productLogHeight (x * y * m) D
    have h2 := Liouville.productLogHeight (x * y) m
    have h3 := Liouville.productLogHeight x y
    have hLiouville_2 : (1 : ℝ) ≤ k := by exact_mod_cast hk1Impl
    have hkkImpl : (k : ℝ) * 1 ≤ k * k := mul_le_mul_of_nonneg_left hLiouville_2 hk0Impl.le
    have hLogEqBy_296 : intHt D ≤ logInProof_23 := by
      rw [← hLogInProof_19] at hDl
      linarith
    have h4 : (2 : ℝ) * J ≤ k * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hk2Impl) hJ0Impl.le
    linarith
  have hRangeEqSumNonneg : ∑ f : GeneratorIndex (r ^ 2 + 1), ((generatorPowers (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 f : ℕ) : ℝ) *
      (intHt (eval (encodedPoint r F x y) (groupGenerators (r ^ 2 + 1) 0 f)) / J) = (K * lieSubalgebraLieSpan + ((t₀ : ℝ) - 2) * G) / J := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hinr : ∀ i : Fin (r ^ 2 + 1), ((generatorPowers (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 (Sum.inr i) : ℕ) : ℝ) *
        (intHt (eval (encodedPoint r F x y) (groupGenerators (r ^ 2 + 1) 0 (Sum.inr i))) / J) =
        ((t₀ : ℝ) - 2) / J * (((i - (n - 1) : ℕ) : ℝ) * Real.log (bucketBase r i a₀ y m)) := by
      intro i
      have hpos := positiveEvaluation hM hS hF.1 hValueNeZero_50 hx hy hxy hm 0 (Sum.inr i)
      have logHeightLeFinrank : eval (encodedPoint r F x y) (groupGenerators (r ^ 2 + 1) 0 (Sum.inr i)) =
          (bucketBase r i a₀ y m : ℤ) := by
        simp [groupGenerators, encodedPoint, ha₀, hmdImpl]
      rw [logHeightLeFinrank] at hpos ⊢
      have hValueEqZero_17 : (0 : ℝ) < ((bucketBase r i a₀ y m : ℕ) : ℝ) := by exact_mod_cast hpos
      rw [Liouville.logHeightOfNonzero hpos.ne', Int.cast_natCast, abs_of_pos hValueEqZero_17]
      simp only [generatorPowers, Sum.elim_inr]
      push_cast [Nat.cast_sub (by omega : 2 ≤ t₀)]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hinr i), ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => ((i - (n - 1) : ℕ) : ℝ) * Real.log (bucketBase r i a₀ y m)),
      ← differentiableAtInProof_33]
    have h0 : eval (encodedPoint r F x y) (groupGenerators (r ^ 2 + 1) 0 (Sum.inl 0)) =
        (residualCoordinate a₀ y m : ℤ) := by
      simp [groupGenerators, encodedPoint, ha₀, hmdImpl]
    rw [h0, ← hElimInr_2]
    simp only [generatorPowers, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
      zero_mul, add_zero]
    ring
  have hInrMembership : ∑ f : GeneratorIndex (r ^ 2 + 1), ((generatorPowers (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 1 f : ℕ) : ℝ) *
      (intHt (eval (encodedPoint r F x y) (groupGenerators (r ^ 2 + 1) 1 f)) / J) =
      ((3 * h : ℕ) : ℝ) * (intHt x / J) + ((3 * h : ℕ) : ℝ) * (intHt y / J) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp [generatorPowers, groupGenerators, encodedPoint]
  obtain ⟨τ, valuationInProof_91⟩ : ∃ τ : ValueVariables (r ^ 2 + 1) → ℝ, τ = fun l => intHt (encodedPoint r F x y l) / J := ⟨_, rfl⟩
  have hMulEqDivMulCancel : ∀ l, τ l * J = intHt (encodedPoint r F x y l) := fun l => by rw [valuationInProof_91, div_mul_cancel₀ _ hJ0Impl.ne']
  have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l => by
    rw [valuationInProof_91]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hJ0Impl.le
  have hgk : ∀ f : Fin (r ^ 2 + 1), ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ k := by
    intro f
    have h1 : (f : ℕ) - (n - 1) ≤ r ^ 2 := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ f.isLt)
    have h2 : t₀ - 2 ≤ K + e := by
      have h3 : t₀ - 1 ≤ d * (t₀ - 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    calc ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ r ^ 2 * (K + e) := Nat.mul_le_mul h1 h2
      _ ≤ (r ^ 2 + 1) * (K + e) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ k := aevalCoeff_5
  -- 用统一判据选出一个整除取值的素数 p，取得辅助空间在该点的消失性。
  obtain ⟨p, hp, hPDvdM, hkp, hvan⟩ := hC J (encodedPoint r F x y) (valueRelations F (r ^ 2 + 1)) (groupGenerators (r ^ 2 + 1))
    (generatorPowers (r ^ 2 + 1) (n - 1) K (3 * h) t₀) τ
    (firstAndRest (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23))) (lam * (4 * h * (1 + s))))
    (x * y * m * D) (by linarith)
    (fun l => ⟨(hMulEqDivMulCancel l).ge, le_of_mul_le_mul_right (by rw [hMulEqDivMulCancel l]; linarith [hzJ l]) hJ0Impl⟩)
    (fun i => ⟨charZeroFromSize hF.1 hAddIdentity_47 hPowIdentity_400 hk2Impl hL1Impl (by rw [← hLogInProof_19]; linarith) i,
      evaluateRelations hM hS hT hE hF.1 hValueNeZero_50 hy hxy hm hr2Impl i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · refine ⟨fun f => ⟨charZeroWitness hk1Impl hJ0Impl.le 0 f, ?_, positiveEvaluation hM hS hF.1 hValueNeZero_50 hx hy hxy hm 0 f,
          hEvalEqBy_7 0 f⟩, pairwiseCoprimeCoordinates hS hT hE hxy hm hr2Impl 0, hValueNonneg_24, le_of_le_of_eq hLamNonneg_3 hRangeEqSumNonneg.symm⟩
        rcases f with f | f
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · exact hgk f
      · refine ⟨fun f => ⟨charZeroWitness hk1Impl hJ0Impl.le _ f, ?_, positiveEvaluation hM hS hF.1 hValueNeZero_50 hx hy hxy hm _ f,
          hEvalEqBy_7 _ f⟩, pairwiseCoprimeCoordinates hS hT hE hxy hm hr2Impl _, hSubMemIdeal_2, le_of_le_of_eq hLamNonneg_4 hInrMembership.symm⟩
        rcases f with f | f
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · show 0 ≤ k
          omega
      · omega)
    hM0Impl lamInProof_80
  have hLe_54 : ∀ l, τ l = intHt (encodedPoint r F x y l) / J := fun l => by rw [valuationInProof_91]
  have hdivImpl : ∀ a c : ℝ, a ≤ c * logInProof_23 → a / J ≤ c * lam := fun a c h => by
    rw [hLamIdentity_17, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hJ0Impl.le
  have hslImpl : Real.log ((d : ℝ) + 2) ≤ s * logInProof_23 := by
    have : (0 : ℝ) ≤ ((k : ℝ) + 2) * linearMapFstAdd := by positivity
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    rw [← hWLeD]
    linarith
  have hz0Impl : encodedPoint r F x y (Sum.inl 0) = x := rfl
  have hz1Impl : encodedPoint r F x y (Sum.inl 1) = y := rfl
  have hz2 : encodedPoint r F x y (Sum.inl 2) = m := hmdImpl
  have hInlEqBy : τ (Sum.inl 0) ≤ (1 + s) * lam := by
    rw [hLe_54, hz0Impl]
    exact hdivImpl _ _ (by linarith)
  have hYIdentity_3 : τ (Sum.inl 1) ≤ (1 + s) * lam := by
    rw [hLe_54, hz1Impl]
    exact hdivImpl _ _ (by linarith)
  have hInrIdentity_2 : τ (Sum.inl 2) ≤ lm / logInProof_23 * lam := by
    have h1 : lm / logInProof_23 * lam = lm / J := by
      rw [hLamIdentity_17]
      field_simp
    rw [hLe_54, hz2, hLiouvilleIdentity_2, h1]
  have hLogEqBy_229 : lm / logInProof_23 ≤ d * (1 + s) := by
    rw [div_le_iff₀ hLogEqLogNonneg_48]
    linarith
  -- 在同一素数上取非零见证 P，其取值与刚得到的消失性冲突。
  obtain ⟨P, hP, hPNeBot⟩ := transcendentalZMod x y hx hy hxy hm p hp hkp (by rw [hmdImpl]; exact hPDvdM) lam s (lm / logInProof_23) τ hLamNonneg_2 hs0 (div_nonneg hLmNonneg hLogEqLogNonneg_48.le)
    hLogEqBy_229 inlInProof_57 hInlEqBy hYIdentity_3 hInrIdentity_2
  exact hPNeBot (hvan P hP)
end Arithmetic.Roth
end
end

/- P.M89663 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.HprodProdPos
   直接导入 P.M48432。-/
section
section
noncomputable section
namespace Arithmetic.Roth
open MeasureTheory Set ENNReal
/-- 用带阶乘分母的有限和表示单纯形切片的体积。 原名 w439130.v447140.w707520。-/
private def sliceVolumePolynomial (a b : ℕ) (E V : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (b + 1),
    V ^ (a + k) * (E - V) ^ (b - k) / ((a + k).factorial * (b - k).factorial)
/-- 限制坐标非负且总和不超过 E。 原名 w439130.v447140.w367098。-/
private def positiveSimplex (m : ℕ) (E : ℝ) : Set (Fin m → ℝ) :=
  {v | (∀ j, 0 ≤ v j) ∧ ∑ j, v j ≤ E}
/-- 另要求指定子集的坐标和不超过切片上界。 原名 w439130.v447140.w188890。-/
private def cutSimplex (m : ℕ) (X : Finset (Fin m)) (E V : ℝ) : Set (Fin m → ℝ) :=
  {v | (∀ j, 0 ≤ v j) ∧ ∑ j, v j ≤ E ∧ ∑ j ∈ X, v j < V}
/-- 将选定坐标提出，按跳过该指标的嵌入重排其余求和项。 原名 w439130.v447140.w211119。-/
private lemma splitCoordinateSum {β : Type*} [AddCommMonoid β] {m : ℕ} (X : Finset (Fin (m + 1)))
    {i : Fin (m + 1)} (hi : i ∈ X) (f : Fin (m + 1) → β) :
    ∑ j ∈ X, f j =
      f i + ∑ k ∈ Finset.univ.filter (fun k => i.succAbove k ∈ X), f (i.succAbove k) := by
  have h : ∑ j ∈ X, f j = ∑ j, if j ∈ X then f j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  rw [h, Fin.sum_univ_succAbove _ i, ite_eq_left hi, Finset.sum_filter]
/-- 非负正交象限由有限个可测条件交得。 原名 w439130.v447140.w055604。-/
private lemma measurableOrthant (m : ℕ) : MeasurableSet {v : Fin m → ℝ | ∀ j, 0 ≤ v j} := by
  simp_rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply j)
/-- 由连续线性和的次水平集说明单纯形可测。 原名 w439130.v447140.w983181。-/
private lemma measurableSimplex (m : ℕ) (E : ℝ) :
    MeasurableSet (positiveSimplex m E) :=
  (measurableOrthant m).inter
    (measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j) measurable_const)
/-- 再与局部和的次水平集相交，得到可测切片。 原名 w439130.v447140.w684674。-/
private lemma measurableSlice (m : ℕ) (X : Finset (Fin m)) (E V : ℝ) :
    MeasurableSet (cutSimplex m X E V) :=
  (measurableOrthant m).inter
    ((measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
      measurable_const).inter
      (measurableSet_lt (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
        measurable_const))
/-- 固定插入坐标后以连续映射原像证明可测。 原名 w439130.v447140.w643591。-/
private lemma measurableInsertedSlice {m : ℕ} (i : Fin (m + 1)) {S : Set (Fin (m + 1) → ℝ)}
    (hS : MeasurableSet S) :
    volume S = ∫⁻ t, volume {v : Fin m → ℝ | Fin.insertNth i t v ∈ S} := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) i).symm
  rw [volume_pi, ← h.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply (hS.preimage h.measurable)]
  rfl
/-- 在非负支集上将非负扩展实积分换成普通区间积分。 原名 w439130.v447140.w576706。-/
private lemma lintegralOnInterval {F : ℝ → ℝ≥0∞} {g : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hg : Continuous g) (hg0 : ∀ t ∈ Icc 0 c, 0 ≤ g t)
    (hinImpl : ∀ t ∈ Ioo 0 c, F t = ENNReal.ofReal (g t)) (hout : ∀ t ∉ Icc 0 c, F t = 0) :
    ∫⁻ t, F t = ENNReal.ofReal (∫ t in (0)..c, g t) := by
  have h1 : ∫⁻ t, F t = ∫⁻ t in Icc 0 c, F t := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1
    ext t
    by_cases ht : t ∈ Icc 0 c
    · simp [ht]
    · simp [ht, hout t ht]
  rw [h1, setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := c)).symm,
    setLIntegral_congr_fun measurableSet_Ioo hinImpl, setLIntegral_congr Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le hc, ofReal_integral_eq_lintegral_ofReal]
  · exact hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun t ht => hg0 t (Ioc_subset_Icc_self ht))
/-- 非负坐标向量的坐标和不大于 E 时，E 非负。 原名 w439130.v447140.w099338。-/
private lemma simplexParameterNonnegative {m : ℕ} {E : ℝ} {v : Fin m → ℝ}
    (hvAux : v ∈ positiveSimplex m E) : 0 ≤ E :=
  (Finset.sum_nonneg fun j _ => hvAux.1 j).trans hvAux.2
/-- 固定单个非负坐标 t 后，总预算减少 t。 原名 w439130.v447140.w951790。-/
private lemma sliceAtCoordinate {m : ℕ} (i : Fin (m + 1)) (t E : ℝ) (v : Fin m → ℝ) :
    Fin.insertNth i t v ∈ positiveSimplex (m + 1) E ↔ 0 ≤ t ∧ v ∈ positiveSimplex m (E - t) := by
  simp only [positiveSimplex, mem_ofPred_eq, Fin.forall_iff_succAbove i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ i, le_sub_iff_add_le', and_assoc]
/-- 在零维空间中且预算非负时，单纯形是全空间。 原名 w439130.v447140.w682570。-/
private lemma zeroDimensionalSimplex :
    ∀ (m : ℕ) (E : ℝ), 0 ≤ E → volume (positiveSimplex m E) = ENNReal.ofReal (E ^ m / m.factorial)
  | 0, E, hE => by
    have h : positiveSimplex 0 E = univ := by
      ext v
      simp [positiveSimplex, hE]
    rw [h, volume_pi, Measure.pi_univ]
    simp
  | m + 1, E, hE => by
    rw [measurableInsertedSlice 0 (measurableSimplex _ _),
      lintegralOnInterval (g := fun t => (E - t) ^ m / m.factorial) hE
        (by fun_prop) ?_ ?_ ?_]
    · congr 1
      have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ m) E (a := 0) (b := E)
      rw [intervalIntegral.integral_div, h, integral_pow, Nat.factorial_succ]
      simp only [sub_self, sub_zero]
      push_cast
      field_simp
      ring
    · intro t ht
      have : 0 ≤ E - t := by linarith [ht.2]
      positivity
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth 0 t v ∈ positiveSimplex (m + 1) E} =
          positiveSimplex m (E - t) := by
        ext v
        rw [mem_ofPred_eq, sliceAtCoordinate]
        exact ⟨fun h => h.2, fun h => ⟨ht.1.le, h⟩⟩
      rw [h]
      exact zeroDimensionalSimplex m (E - t) (by linarith [ht.2])
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth 0 t v ∈ positiveSimplex (m + 1) E} = ∅ := by
        ext v
        simp only [mem_ofPred_eq, sliceAtCoordinate, mem_empty_iff_false, iff_false,
          not_and]
        intro h0 hvAux
        have := simplexParameterNonnegative hvAux
        exact ht ⟨h0, by linarith⟩
      rw [h, measure_empty]
/-- 在受限指标中插入坐标时，两个预算同时减少该坐标。 原名 w439130.v447140.w188938。-/
private lemma insertedSliceIff {m : ℕ} (X : Finset (Fin (m + 1))) {i : Fin (m + 1)}
    (hi : i ∈ X) (t E V : ℝ) (v : Fin m → ℝ) :
    Fin.insertNth i t v ∈ cutSimplex (m + 1) X E V ↔
      0 ≤ t ∧
        v ∈ cutSimplex m (Finset.univ.filter (fun k => i.succAbove k ∈ X)) (E - t) (V - t) := by
  simp only [cutSimplex, mem_ofPred_eq, Fin.forall_iff_succAbove i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ i, splitCoordinateSum X hi,
    le_sub_iff_add_le', lt_sub_iff_add_lt', and_assoc]
/-- 用二项式恒等式化简第一组坐标数为零时的体积公式。 原名 w439130.v447140.w829468。-/
private lemma slicePolynomialAtZero (b : ℕ) (E V : ℝ) : sliceVolumePolynomial 0 b E V = E ^ b / b.factorial := by
  have h := add_pow V (E - V) b
  rw [show V + (E - V) = E by ring] at h
  rw [h, Finset.sum_div]
  unfold sliceVolumePolynomial
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((b - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.cast_choose ℝ hk', zero_add]
  field_simp
/-- 按一个指定变量积分，建立体积多项式的递推。 原名 w439130.v447140.w179810。-/
private lemma integrateSlicePolynomial (a b : ℕ) (E V : ℝ) :
    ∫ t in (0)..V, sliceVolumePolynomial a b (E - t) (V - t) = sliceVolumePolynomial (a + 1) b E V := by
  have h : ∀ t, sliceVolumePolynomial a b (E - t) (V - t) = ∑ k ∈ Finset.range (b + 1),
      (V - t) ^ (a + k) * ((E - V) ^ (b - k) / ((a + k).factorial * (b - k).factorial)) := by
    intro t
    unfold sliceVolumePolynomial
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_sub_sub_cancel_right]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (by fun_prop : Continuous fun t : ℝ => (V - t) ^ (a + k) *
      ((E - V) ^ (b - k) / ((a + k).factorial * (b - k).factorial))).intervalIntegrable _ _]
  unfold sliceVolumePolynomial
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (a + k)) V (a := 0) (b := V)
  simp only [sub_self, sub_zero] at hc
  have h1 : ((a + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((b - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [intervalIntegral.integral_mul_const, hc, integral_pow, show a + 1 + k = a + k + 1 by ring,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring
/-- 在给定范围内逐项证明体积多项式非负。 原名 w439130.v447140.w287024。-/
private lemma slicePolynomialNonnegative (a b : ℕ) {E V : ℝ} (hV : 0 ≤ V) (hzInProof : V ≤ E) :
    0 ≤ sliceVolumePolynomial a b E V :=
  Finset.sum_nonneg fun k _ => div_nonneg
    (mul_nonneg (pow_nonneg hV _) (pow_nonneg (sub_nonneg.2 hzInProof) _)) (by positivity)
/-- 无局部指标时，额外约束退化为零与阈值的比较。 原名 w439130.v447140.w951183。-/
private lemma sliceEmptyIndex : ∀ (a m : ℕ) (X : Finset (Fin m)) (E V : ℝ), X.card = a →
    0 < V → V ≤ E → volume (cutSimplex m X E V) = ENNReal.ofReal (sliceVolumePolynomial a (m - a) E V)
  | 0, m, X, E, V, hX, hV, hzInProof => by
    rw [Finset.card_eq_zero] at hX
    subst hX
    have h : cutSimplex m ∅ E V = positiveSimplex m E := by
      ext v
      simp [cutSimplex, positiveSimplex, hV]
    rw [h, zeroDimensionalSimplex m E (hV.le.trans hzInProof), Nat.sub_zero, slicePolynomialAtZero]
  | a + 1, 0, X, E, V, hX, hV, hzInProof => by
    have : X.card = 0 := by
      rw [Finset.card_eq_zero]
      ext x
      exact x.elim0
    omega
  | a + 1, m + 1, X, E, V, hX, hV, hzInProof => by
    obtain ⟨i, hi⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
    have hX' : (Finset.univ.filter (fun k => i.succAbove k ∈ X)).card = a := by
      have h := splitCoordinateSum X hi (fun _ => (1 : ℕ))
      simp only [← Finset.card_eq_sum_ones] at h
      omega
    rw [measurableInsertedSlice i (measurableSlice _ _ _ _),
      lintegralOnInterval (g := fun t => sliceVolumePolynomial a (m - a) (E - t) (V - t))
        hV.le (by unfold sliceVolumePolynomial; fun_prop) ?_ ?_ ?_]
    · rw [integrateSlicePolynomial, show m + 1 - (a + 1) = m - a by omega]
    · intro t ht
      exact slicePolynomialNonnegative _ _ (by linarith [ht.2]) (by linarith)
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth i t v ∈ cutSimplex (m + 1) X E V} =
          cutSimplex m (Finset.univ.filter (fun k => i.succAbove k ∈ X)) (E - t) (V - t) := by
        ext v
        simp [insertedSliceIff X hi, ht.1.le]
      rw [h]
      exact sliceEmptyIndex a m _ (E - t) (V - t) hX' (by linarith [ht.2]) (by linarith)
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth i t v ∈ cutSimplex (m + 1) X E V} = ∅ := by
        ext v
        simp only [mem_ofPred_eq, insertedSliceIff X hi, mem_empty_iff_false, iff_false,
          not_and]
        intro h0 hvAux
        have := (Finset.sum_nonneg fun j _ => hvAux.1 j).trans_lt hvAux.2.2
        exact ht ⟨h0, by linarith⟩
      rw [h, measure_empty]
/-- 在两组维数为 n 和 n−1 时，切片体积化为二项式尾和。 原名 w439130.v447140.w845724。-/
private lemma sliceAsBinomialTail (n : ℕ) (hn : 1 ≤ n) (E V : ℝ) (hE : 0 < E) :
    sliceVolumePolynomial n (n - 1) E V = E ^ (2 * n - 1) / (2 * n - 1).factorial * upperBinomialTail n (V / E) := by
  unfold sliceVolumePolynomial upperBinomialTail
  rw [Finset.mul_sum, show n - 1 + 1 = n by omega]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k < n := Finset.mem_range.1 hk
  have h1 : n + k ≤ 2 * n - 1 := by omega
  have h2 : 2 * n - 1 - (n + k) = n - 1 - k := by omega
  have h3 : 2 * n - 1 = (n + k) + (n - 1 - k) := by omega
  have f1 : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f2 : ((n - 1 - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f3Impl : (((n + k) + (n - 1 - k)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.cast_choose ℝ h1, h2, h3, pow_add, one_sub_div hE.ne', div_pow, div_pow]
  field_simp
  ring
/-- 结合截面积分与坐标缩放，得到带权单纯形的体积公式。 原名 w439130.v447140.w991748。-/
theorem weightedVolumeFormula : WeightedSimplexVolume := by
  intro n w X E V hn hw hX hE hV hzInProof
  have hprodImpl : 0 < ∏ j, w j := Finset.prod_pos fun j _ => hw j
  have hL : ∀ u, Matrix.toLin' (Matrix.diagonal w) u = fun j => w j * u j := fun u => by
    ext j
    simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hdetImpl : LinearMap.det (Matrix.toLin' (Matrix.diagonal w)) = ∏ j, w j := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
  have hpre : ∀ S, volume (Matrix.toLin' (Matrix.diagonal w) ⁻¹' S) =
      ENNReal.ofReal (∏ j, w j)⁻¹ * volume S := by
    intro S
    rw [Measure.addHaar_preimage_linearMap _ (by rw [hdetImpl]; exact hprodImpl.ne'), hdetImpl,
      abs_of_pos (inv_pos.2 hprodImpl)]
  have hnn : ∀ j (x : ℝ), 0 ≤ w j * x ↔ 0 ≤ x := fun j x => mul_nonneg_iff_of_pos_left (hw j)
  have hCutEqMin : {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E ∧
      ∑ j ∈ X, w j * u j < V} =
      Matrix.toLin' (Matrix.diagonal w) ⁻¹' cutSimplex (2 * n - 1) X E V := by
    ext u
    simp only [mem_ofPred_eq, mem_preimage, hL, cutSimplex, hnn]
  have hSpecialisesEqBy : {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E} =
      Matrix.toLin' (Matrix.diagonal w) ⁻¹' positiveSimplex (2 * n - 1) E := by
    ext u
    simp only [mem_ofPred_eq, mem_preimage, hL, positiveSimplex, hnn]
  have hfac : (0 : ℝ) < (2 * n - 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  refine ⟨?_, ?_⟩
  · rw [hCutEqMin, hpre]
    rcases hV.eq_or_lt with h0 | h0
    · subst h0
      have h : cutSimplex (2 * n - 1) X E 0 = ∅ := by
        ext v
        simp only [cutSimplex, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun h _ => Finset.sum_nonneg fun j _ => h j
      have hb : upperBinomialTail n (0 / E) = 0 := by
        rw [zero_div]
        exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega)]; ring
      rw [h, measure_empty, mul_zero, hb]
      simp
    · rw [sliceEmptyIndex n _ X E V hX h0 hzInProof, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.2 hprodImpl.le),
        ENNReal.toReal_ofReal (slicePolynomialNonnegative _ _ h0.le hzInProof),
        show 2 * n - 1 - n = n - 1 by omega,
        sliceAsBinomialTail n hn E V hE]
      field_simp
  · rw [hSpecialisesEqBy, hpre, zeroDimensionalSimplex _ E hE.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.2 hprodImpl.le), ENNReal.toReal_ofReal (by positivity)]
    field_simp
end Arithmetic.Roth
end
end

/- P.M91274 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.SqrtCondition3
   直接导入 P.M25128。-/
section
namespace Arithmetic.Roth
/-- 选定二阶的整数参数并检验平方根与阶乘约束。 原名 w439130.v447140.w094423。-/
theorem chooseQuadraticParameters : quadraticParameterBounds := by
  intro d t hd κ hκ _
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = 2 * rothSize d t := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = d + ν + 2 := ⟨_, rfl⟩
  have hMulEqNNReal : (ν : ℝ) = 2 * (3 * (d : ℝ) + 4) * ((t : ℝ) + 1) := by
    rw [hν]; simp only [rothSize]; push_cast; ring
  have h13 : 13 ≤ (3 * d + 4) * (t + 1) := by nlinarith [Nat.zero_le (d * t)]
  have hArithmeticRothIdentity_7 : 26 ≤ ν := by rw [hν]; simp only [rothSize]; omega
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 ≤ Real.sqrt (2 * (d : ℝ)) := Real.sqrt_nonneg _
  have hs2Impl : Real.sqrt (2 * (d : ℝ)) ^ 2 = 2 * (d : ℝ) := Real.sq_sqrt (by positivity)
  have hsdImpl : Real.sqrt (2 * (d : ℝ)) ≤ 2 * d := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = ⌈Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1⌉₊ := ⟨_, rfl⟩
  have hE1 : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 ≤ E := by rw [hE]; exact Nat.le_ceil _
  have hE2Impl : (E : ℝ) < Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 + 1 :=
    by rw [hE]; exact Nat.ceil_lt_add_one (by positivity)
  have hMap_3 : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) ≤ 2 * d * ((ν : ℝ) + 1 / 2) :=
    mul_le_mul_of_nonneg_right hsdImpl (by positivity)
  have hAddBound_21 : E ≤ 2 * d * (ν + 1) + 2 := by
    have : (E : ℝ) ≤ ((2 * d * (ν + 1) + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hA3 : 3 ≤ A := by omega
  have gam_3 : d + 2 ≤ A := by omega
  have hEAImpl : 2 * d * (ν + 1) + 2 ≤ 2 * A ^ 2 := by rw [hA]; nlinarith
  have hPowEqPowLePowRight_36 : A ^ 2 ≤ A ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqPowSucc_7 : 3 * A ^ 3 ≤ A ^ 4 := by rw [pow_succ A 3, mul_comm 3]; exact Nat.mul_le_mul_left _ hA3
  have hPowEqPowLePowRight_87 : A ^ 4 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqPowLePowRight_193 : A ^ 5 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have isAlgebraicInProof_149 : A ^ 3 + E ≤ A ^ 8 := by omega
  have hk : integerBudget 2 d t = (groupingScale 2 d t ^ 2 + 1) * (enlargedScale 2 d t + A ^ 8 + 1) + 2 * groupingScale 2 d t ^ 2 + 7 := by
    subst hA; subst hν; rfl
  have hKBound_2 : A ^ 8 + 1 ≤ integerBudget 2 d t := by
    have : enlargedScale 2 d t + A ^ 8 + 1 ≤ (groupingScale 2 d t ^ 2 + 1) * (enlargedScale 2 d t + A ^ 8 + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hAddLeLog : (groupingScale 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ integerBudget 2 d t := by
    have : (groupingScale 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ (groupingScale 2 d t ^ 2 + 1) * (enlargedScale 2 d t + A ^ 8 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hFactorialIdentity_25 : 2 * groupingScale 2 d t ^ 2 + 7 ≤ integerBudget 2 d t := by omega
  have hCardEqBy_65 : 8 * d * (d + 1) ≤ A ^ 3 := by
    have h1 : 8 * d * (d + 1) ≤ A * A * A :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    rw [pow_succ, pow_two]; exact h1
  have hCardEqBy_9 : 4 * (d + 2) ≤ A ^ 3 := by
    have : 4 * (d + 2) ≤ A * A := Nat.mul_le_mul (by omega) gam_3
    rw [← pow_two] at this; omega
  have hDegreeEqAdd : d * (ν - 1) ≤ A ^ 3 := by
    have : d * (ν - 1) ≤ A * A := Nat.mul_le_mul (by omega) (by omega)
    rw [← pow_two] at this; omega
  have hr : groupingScale 2 d t = 2 * 2 * (d + 1) * (t + 1) := rfl
  have hr2Impl : 2 ≤ groupingScale 2 d t := by rw [hr]; nlinarith [Nat.zero_le (d * t)]
  have hk0Impl : (0 : ℝ) < (integerBudget 2 d t : ℝ) := by exact_mod_cast (show 0 < integerBudget 2 d t by omega)
  have hPowLeT_2 : 4 * ((d : ℝ) + 2) / (integerBudget 2 d t : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (show 4 * (d + 2) ≤ integerBudget 2 d t by omega)) hk0Impl.le
  have hT : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hMulEqOne_9 : 6 * (d : ℝ) + 6 ≤ 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) := by
    have e1 : 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) = 2 * (3 * (d : ℝ) + 4) - 2 / ((t : ℝ) + 1) := by
      rw [hMulEqNNReal]; field_simp <;> ring
    have e2 : 2 / ((t : ℝ) + 1) ≤ 2 := div_le_self (by norm_num) (by have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); linarith)
    rw [e1]; linarith
  have onePoint_34 : (0 : ℝ) ≤ (ν : ℝ) - 2 := by
    have : (26 : ℝ) ≤ ν := by exact_mod_cast hArithmeticRothIdentity_7
    linarith
  have hκν : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) - 2) ≤ κ * ((ν : ℝ) - 2) :=
    mul_le_mul_of_nonneg_right hκ onePoint_34
  have hMatrixBound : (E : ℝ) + 3 + 4 * ((d : ℝ) + 2) / (integerBudget 2 d t : ℝ) ≤
      (κ + 1 / ((t : ℝ) + 1)) * ((ν : ℝ) - 2) := by
    linarith
  have hIsRootEqMemRoots : 2 * (2 : ℝ) * ((d : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) * (groupingScale 2 d t : ℝ) := by
    have key : ∀ X : ℝ, X ≤ 1 / ((t : ℝ) + 1) * (X * ((t : ℝ) + 1)) := fun X => by
      rw [mul_comm X, ← mul_assoc, one_div_mul_cancel hT.ne', one_mul]
    have h4 := key (4 * ((d : ℝ) + 1))
    rw [hr]; push_cast; linarith
  refine ⟨1, E, ν, ?_, by omega, ?_, le_trans hCardEqBy_65 (by omega), hE1⟩
  swap
  · rw [← hA]; omega
  rw [← hA]
  unfold HeightParameterBounds
  refine ⟨le_rfl, by omega, by omega, by norm_num, by omega, by omega, by omega, by omega, hFactorialIdentity_25, hAddLeLog,
    le_trans hDegreeEqAdd (by omega),
    hr2Impl, by positivity, ?_, ?_, ?_⟩
  · exact_mod_cast hIsRootEqMemRoots
  · have : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
    linarith
  · exact_mod_cast hMatrixBound
end Arithmetic.Roth
end

/- P.M95698 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.HxCastNeZero
   直接导入 P.M61493。-/
section
namespace Arithmetic.Roth
/-- 将整数绝对值的对数写成素因子重数的加权和。 原名 w439130.v447140.w845451。-/
theorem logAbsFactorization {l : ℕ} (hl : l.Prime) {z : ℤ} (hz : z ≠ 0) :
    Real.log ((padicNorm l (z : ℚ) : ℚ) : ℝ) = -((z.natAbs.factorization l : ℕ) : ℝ) * Real.log l := by
  have hz' : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  rw [padicNorm.eq_zpow_of_nonzero hz', padicValRat.of_int, padicValInt, ← Nat.factorization_def _ hl,
    Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow]
  push_cast
  ring
/-- 将素因子总和分为指定素数和其补集两部分。 原名 w439130.v447140.w850690。-/
theorem logBySelectedPrimes (S : Finset ℕ) (n : ℕ) :
    Real.log n = ∑ l ∈ n.primeFactors \ S, (n.factorization l : ℝ) * Real.log l +
      ∑ l ∈ S, (n.factorization l : ℝ) * Real.log l := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    ← Finset.sum_filter_add_sum_filter_not n.primeFactors (· ∉ S), Finset.sdiff_eq_filter]
  congr 1
  refine Finset.sum_subset (fun l hl => by simpa using (Finset.mem_filter.1 hl).2) ?_
  intro l _ hl
  have hnot : l ∉ n.primeFactors := fun h => hl (Finset.mem_filter.2 ⟨h, by simpa⟩)
  have h0 : n.factorization l = 0 := by
    by_contra h
    exact hnot (Nat.support_factorization n ▸ Finsupp.mem_support_iff.2 h)
  simp [h0]
/-- 将素因子分解与局部范数公式合用，证明有限乘积的下界。 原名 w439130.v447140.w629130。-/
theorem localProductLower : PadicProductLower := by
  intro S hS m x y hm hx hy
  have hx' : (x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx
  have hy' : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  have hpos : ∀ l ∈ S, (0 : ℝ) < ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) := fun l hl => by
    haveI := Fact.mk (hS l hl)
    exact_mod_cast mul_pos ((padicNorm.nonneg _).lt_of_ne (padicNorm.nonzero hx').symm)
      ((padicNorm.nonneg _).lt_of_ne (padicNorm.nonzero hy').symm)
  -- 各局部因子为正。把乘积的对数化为和，再以 p 进赋值计算每一项。
  have hLogLeS : Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) =
      -(∑ l ∈ S, (x.natAbs.factorization l : ℝ) * Real.log l) -
        ∑ l ∈ S, (y.natAbs.factorization l : ℝ) * Real.log l := by
    rw [Real.log_prod (fun l hl => (hpos l hl).ne'), ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    haveI := Fact.mk (hS l hl)
    rw [Rat.cast_mul, Real.log_mul (by exact_mod_cast padicNorm.nonzero hx')
      (by exact_mod_cast padicNorm.nonzero hy'), logAbsFactorization (hS l hl) hx,
      logAbsFactorization (hS l hl) hy]
    ring
  have habs : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by rw [Nat.cast_natAbs, Int.cast_abs]
  have hoff : ∀ z : ℤ, 0 ≤ logAway S z := fun z =>
    Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg l)
  have hsplit : ∀ z : ℤ, Real.log (z.natAbs : ℝ) =
      logAway S z + ∑ l ∈ S, (z.natAbs.factorization l : ℝ) * Real.log l := fun z =>
    logBySelectedPrimes S z.natAbs
  have hm0 : (m.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm)
  have hx0 : (x.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hx)
  have hy0 : (y.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hy)
  refine ⟨?_, ?_⟩
  · have hF : ∀ l, (m * x * y).natAbs.factorization l =
        m.natAbs.factorization l + x.natAbs.factorization l + y.natAbs.factorization l := fun l => by
      rw [Int.natAbs_mul, Int.natAbs_mul,
        Nat.factorization_mul (mul_ne_zero (Int.natAbs_ne_zero.mpr hm) (Int.natAbs_ne_zero.mpr hx))
          (Int.natAbs_ne_zero.mpr hy),
        Nat.factorization_mul (Int.natAbs_ne_zero.mpr hm) (Int.natAbs_ne_zero.mpr hx)]
      rfl
    have hle : ∑ l ∈ S, (x.natAbs.factorization l : ℝ) * Real.log l +
        ∑ l ∈ S, (y.natAbs.factorization l : ℝ) * Real.log l ≤
          ∑ l ∈ S, ((m * x * y).natAbs.factorization l : ℝ) * Real.log l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) (m.natAbs.factorization l)) (Real.log_natCast_nonneg l)
      rw [hF l]
      push_cast
      nlinarith
    have hN : Real.log ((m * x * y).natAbs : ℝ) =
        Real.log (m.natAbs : ℝ) + Real.log (x.natAbs : ℝ) + Real.log (y.natAbs : ℝ) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_ne_zero hm0 hx0) hy0,
        Real.log_mul hm0 hx0]
    rw [habs m, habs x, habs y, hLogLeS]
    linarith [hsplit (m * x * y)]
  · have hxr : (0 : ℝ) < |(x : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx)
    have hyr : (0 : ℝ) < |(y : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hy)
    rw [← Real.log_le_log_iff (one_div_pos.mpr (mul_pos hxr hyr)) (Finset.prod_pos hpos), hLogLeS, one_div,
      Real.log_inv, Real.log_mul hxr.ne' hyr.ne', habs x, habs y]
    linarith [hsplit x, hsplit y, hoff x, hoff y]
end Arithmetic.Roth
end

/- P.M04727 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.LamSubmodule
   直接导入 P.M43572、P.M13215、P.M62998。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 验证辅助齐次多项式在素特征代换后满足指定的子模限制。 原名 w439130.v447140.w648618。-/
theorem auxiliaryHomogeneousImage : homogeneousImageCondition := by
  intro p _ n d k t R F A E lam s M τ _ hd hF hA naturalInProof_42 isIntegralInProof_181 hlam _ _ hMdImpl _ h0 h1 h2
  classical
  obtain ⟨Q, hQ, hOneLeMul_3⟩ := proveLiftedPreimage p n d t R F A E hF hA isIntegralInProof_181
  obtain ⟨hMulEqMulComm, elimInProof_170⟩ := Submodule.mem_inf.1 hQ
  set Qh := ∑ a ∈ Q.support.filter (fun a => 1 ≤ idlEqP p newCoordinateWeight a), monomial a (Q.coeff a) with multinomialInProof_2
  set DiffNegOneZsmulTheory := ∑ a ∈ Q.support.filter (fun a => ¬ 1 ≤ idlEqP p newCoordinateWeight a), monomial a (Q.coeff a) with hQl
  have hsplit : Q = Qh + DiffNegOneZsmulTheory := by
    rw [multinomialInProof_2, hQl, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have hmonImpl : ∀ (ω : Option (Fin 3) → ℝ) (P : ℝ → Prop) (a : ProjH (fun _ : Option (Fin 3) => n))
      (c : ResGeo.PFC p), P (idlEqP p ω a) →
      ∀ b ∈ (monomial a c : psIdl (ResGeo.PFC p) (fun _ : Option (Fin 3) => n)).support, P (idlEqP p ω b) := by
    intro ω P a c h b hb
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h
  have hValuationIdentity_16 : Qh ∈ smDep2 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) (enlargedCoordinateWeights d) E := by
    rw [multinomialInProof_2]
    exact Submodule.sum_mem _ fun a ha =>
      depIffSupp2.2 (hmonImpl _ (· = E) a _ (depIffSupp2.1 hMulEqMulComm a (Finset.mem_filter.1 ha).1))
  have hMulEqOne_3 : Qh ∈ smDep3 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) newCoordinateWeight 1 := by
    rw [multinomialInProof_2]
    exact Submodule.sum_mem _ fun a ha => depIffSupp3.2 (hmonImpl _ (1 ≤ ·) a _ (Finset.mem_filter.1 ha).2)
  have hLENeZero : DiffNegOneZsmulTheory ∈ smDep2 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) (enlargedCoordinateWeights d) E := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      depIffSupp2.2 (hmonImpl _ (· = E) a _ (depIffSupp2.1 hMulEqMulComm a (Finset.mem_filter.1 ha).1))
  have hlt : DiffNegOneZsmulTheory ∈ smDep3 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) twoSlotWeight t := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      depIffSupp3.2 (hmonImpl _ ((t : ℝ) ≤ ·) a _ (depIffSupp3.1 elimInProof_170 a (Finset.mem_filter.1 ha).1))
  have hlg : DiffNegOneZsmulTheory ∈ smDep6 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) newCoordinateWeight 1 := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      depIffSupp4.2 (hmonImpl _ (· < 1) a _ (not_le.1 (Finset.mem_filter.1 ha).2))
  have hlowImpl := proveLiftedWeightCondition p n d t R F DiffNegOneZsmulTheory E lam s M τ hd hF hlam hMdImpl h0 h1 h2
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hLENeZero, hlt⟩, hlg⟩)
  have hAddBound_17 := proveIntersectionImage p n d k R F Qh E hd hF naturalInProof_42 (Submodule.mem_inf.2 ⟨hValuationIdentity_16, hMulEqOne_3⟩)
  obtain ⟨hLogEqLogLeSelf, realInProof_36⟩ := Submodule.mem_inf.1 hlowImpl
  obtain ⟨hl1Impl, hl2Impl⟩ := Submodule.mem_inf.1 hLogEqLogLeSelf
  refine ⟨optionalSubstitution p n R F DiffNegOneZsmulTheory, Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
    ⟨depIffSupp.2 fun a ha => (depIffSupp.1 hl1Impl a ha).trans naturalInProof_42, hl2Impl⟩, realInProof_36⟩, ?_⟩
  have e : liftCarrierVariables p n R A - optionalSubstitution p n R F DiffNegOneZsmulTheory = optionalSubstitution p n R F Qh := by
    rw [← hOneLeMul_3, hsplit, map_add]
    ring
  rw [e]
  exact hAddBound_17
end Arithmetic.Roth
end
end

/- P.M29870 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.ArithmeticRoth
   直接导入 P.M47374、P.M95698。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 展开增广齐次式，提取两个坐标因子。 原名 w439130.v447140.w955431。-/
theorem evaluateAugmented (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    evalPair (augmentedHomogenization d f) x y = evalPair (homogenizeBinary d f) x y * x * y := by
  simp [augmentedHomogenization, evalPair]
/-- 由底数和指数条件给出实数幂的严格上界。 原名 w439130.v447140.w736692。-/
theorem powerStrictUpper {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h
/-- 把逼近误差指数与高度估计整理到同一对数不等式。 原名 w439130.v447140.w635714。-/
theorem combineLogErrors {d ε a h lx lF submoduleSubfield_3 memOfValuationLeOne off σ K N : ℝ} (hd : 2 ≤ d) (hSubMemPow : ε ≤ 1) (integerInProof_19 : a ≤ h)
    (hxh : lx ≤ h) (hSB : (d + 2 - (2 + 2 / 3 * ε) - 2 * (ε / 12)) * h < off + N * σ)
    (hoff : off ≤ lF + lx + a + memOfValuationLeOne) (hF : lF ≤ d * a + K + submoduleSubfield_3) (hK : K + N * σ ≤ ε * a / 6) :
    a * (-2 - ε) < submoduleSubfield_3 + memOfValuationLeOne := by
  have h5 : 0 ≤ (d - 1 - 5 / 6 * ε) * (h - a) := mul_nonneg (by linarith) (by linarith)
  linarith
/-- 验证所选的整数阶数满足目标精度对应的指数条件。 原名 w439130.v447140.w484251。-/
theorem explicitAdmissibility (D t : ℕ) : PowerOrQuadratic (binaryLogScale D t) D (2 + 2 / (3 * ((t : ℝ) + 1))) := by
  left
  set T : ℝ := (t : ℝ) + 1 with hT
  have coefficientNormInProof : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hT0Impl : 0 < T := by linarith
  have hValueNonneg : 0 < 2 / (3 * T) := by positivity
  set κ : ℝ := 2 + 2 / (3 * T) with hκ
  have hCardBound_13 : 2 ≤ κ := by linarith
  have hValueNonneg_22 : 0 < κ := by linarith
  refine ⟨hCardBound_13, ?_⟩
  set s : ℝ := 1 / κ with hs
  have hseq : s = 3 * T / (6 * T + 2) := by
    rw [hs, hκ]
    field_simp
    ring
  have hs1 : s ≤ 1 := by rw [hseq, div_le_one (by positivity)]; linarith
  set M : ℝ := 3 * T * (3 * T + 2) with hM
  have hM0Impl : 0 < M := by positivity
  set q : ℝ := 4 * s * (1 - s) with hq
  have hq0Impl : 0 ≤ q := mul_nonneg (by positivity) (by linarith)
  have hqa : q * (1 + 1 / M) = 1 := by
    rw [hq, hseq, hM]
    field_simp
    ring
  have hq1Impl : q ≤ 1 := by
    have : 0 ≤ q * (1 / M) := mul_nonneg hq0Impl (by positivity)
    nlinarith
  have hLamEqBy_7 : 1 + ((4 * (t + 1) ^ 2 : ℕ) : ℝ) * (1 / M) ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) :=
    one_add_mul_le_pow (by have : 0 ≤ 1 / M := by positivity
                           linarith) _
  have h4 : (19 : ℝ) / 15 ≤ 1 + ((4 * (t + 1) ^ 2 : ℕ) : ℝ) * (1 / M) := by
    have hc : ((4 * (t + 1) ^ 2 : ℕ) : ℝ) = 4 * T ^ 2 := by
      rw [hT]
      push_cast
      ring
    rw [hc, hM]
    have : (4 : ℝ) / 15 ≤ 4 * T ^ 2 * (1 / (3 * T * (3 * T + 2))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hpow2 : 2 ≤ (1 + 1 / M) ^ (12 * (t + 1) ^ 2) := by
    have h12 : 12 * (t + 1) ^ 2 = 4 * (t + 1) ^ 2 * 3 := by ring
    rw [h12, pow_mul]
    have memComplSingletonIff_6 : (19 : ℝ) / 15 ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) := h4.trans hLamEqBy_7
    calc (2 : ℝ) ≤ (19 / 15) ^ 3 := by norm_num
      _ ≤ ((1 + 1 / M) ^ (4 * (t + 1) ^ 2)) ^ 3 := pow_le_pow_left₀ (by norm_num) memComplSingletonIff_6 3
  have hqm : q ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 := by
    have honeImpl : q ^ (12 * (t + 1) ^ 2) * (1 + 1 / M) ^ (12 * (t + 1) ^ 2) = 1 := by
      rw [← mul_pow, hqa, one_pow]
    have hValuationNePowNeZero : 0 ≤ q ^ (12 * (t + 1) ^ 2) := pow_nonneg hq0Impl _
    nlinarith
  have hdk : (D : ℝ) < 2 ^ (Nat.log 2 D + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) D
  have hn : binaryLogScale D t = 12 * (t + 1) ^ 2 * (Nat.log 2 D + 1) + 2 := by
    unfold binaryLogScale
    ring
  have hpn : q ^ binaryLogScale D t ≤ (1 / 2) ^ (Nat.log 2 D + 1) :=
    calc q ^ binaryLogScale D t ≤ q ^ (12 * (t + 1) ^ 2 * (Nat.log 2 D + 1)) :=
          pow_le_pow_of_le_one hq0Impl hq1Impl (by omega)
      _ = (q ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 D + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 D + 1) := pow_le_pow_left₀ (pow_nonneg hq0Impl _) hqm _
  have hAdjoinMembership_3 : (D : ℝ) * q ^ binaryLogScale D t ≤ 1 :=
    calc (D : ℝ) * q ^ binaryLogScale D t ≤ D * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg D)
      _ ≤ 2 ^ (Nat.log 2 D + 1) * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  have flatVleft_3 : 4 * (κ - 1) = q * κ ^ 2 := by
    rw [hq, hs]
    field_simp
  calc (D : ℝ) * (4 * (κ - 1)) ^ binaryLogScale D t = (D * q ^ binaryLogScale D t) * κ ^ (2 * binaryLogScale D t) := by
        rw [flatVleft_3, mul_pow, ← pow_mul]; ring
    _ ≤ 1 * κ ^ (2 * binaryLogScale D t) := mul_le_mul_of_nonneg_right hAdjoinMembership_3 (by positivity)
    _ = κ ^ (2 * binaryLogScale D t) := one_mul _
set_option maxHeartbeats 1800000 in
/-- 从增广二元式和非零取值得到实处和各有限处的逼近不等式。 原名 w439130.v447140.w477964。-/
theorem deduceRidout (hF : AugmentedFormProperties) (hP : PadicProductLower) : SqrtToRidout := by
  intro C hC d t hd f hfd hirr α hα S hS x y hx hy hxy hFieldTermLeMul
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hX : (0 : ℝ) < |(x : ℝ)| := abs_pos.mpr (by exact_mod_cast hx)
  have hd0Impl : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  -- 不可约性和次数下界排除有理根，故齐次化后的整数值不为零。
  have hF0 : evalPair (homogenizeBinary d f) x y ≠ 0 := homogenizedNonzero hfd hd hirr x y hy.ne'
  obtain ⟨hG, hLc⟩ := hF d f hfd hd hirr
  have hL1Impl : 1 ≤ coefficientNorm f := by
    rw [← homogenizedMass d f]
    apply formMassLower
    intro h
    apply hF0
    rw [h]
    simp [evalPair]
  have hAbsPosIdentity : 0 < coefficientNorm f := by linarith
  have hLogIdentity_11 : 0 ≤ Real.log (coefficientNorm f) := Real.log_nonneg hL1Impl
  have hσ : 0 ≤ logSum S :=
    Finset.sum_nonneg fun l hl => Real.log_nonneg (by exact_mod_cast (hS l hl).one_lt.le)
  have hLogIdentity_3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hSubMemPow : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have hOneLeMul_9 : ε * ((t : ℝ) + 1) = 1 := by rw [hε]; field_simp
  have hκ : (2 : ℝ) / (3 * ((t : ℝ) + 1)) = 2 / 3 * ε := by rw [hε]; field_simp
  have hβ : 1 / (((linearPrecision t : ℕ) : ℝ) + 1) = ε / 12 := by
    rw [hε, show ((linearPrecision t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold linearPrecision; push_cast; ring]
    field_simp
  have hc0 : (0 : ℝ) ≤ (C (binaryLogScale (d + 2) t) (d + 2) (linearPrecision t) : ℝ) := Nat.cast_nonneg _
  have hn0Impl : (0 : ℝ) ≤ (binaryLogScale (d + 2) t : ℝ) := Nat.cast_nonneg _
  have hT : (ridoutBound C d t : ℝ) = ((d : ℝ) + 6) * ((C (binaryLogScale (d + 2) t) (d + 2) (linearPrecision t) : ℝ) +
      8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (binaryLogScale (d + 2) t : ℝ) := by
    unfold ridoutBound; push_cast; ring
  have hQ1Impl : 1 + Real.log (coefficientNorm f) ≤ 1 + Real.log (coefficientNorm f) + logSum S := by linarith
  have hcTImpl : (C (binaryLogScale (d + 2) t) (d + 2) (linearPrecision t) : ℝ) ≤ (ridoutBound C d t : ℝ) := by
    have : 0 ≤ ((d : ℝ) + 6) * (8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (binaryLogScale (d + 2) t : ℝ) := by
      positivity
    rw [hT]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) hc0]
  have hABound_6 : (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (binaryLogScale (d + 2) t : ℝ)) *
      (1 + Real.log (coefficientNorm f) + logSum S) ≤ ε * Real.log y := by
    have h1 : 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (binaryLogScale (d + 2) t : ℝ) ≤ ε * (ridoutBound C d t : ℝ) := by
      rw [hT]
      have e : ε * (((d : ℝ) + 6) * ((C (binaryLogScale (d + 2) t) (d + 2) (linearPrecision t) : ℝ) + 8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) +
          6 * ((t : ℝ) + 1) * (binaryLogScale (d + 2) t : ℝ)) = ((d : ℝ) + 6) * (C (binaryLogScale (d + 2) t) (d + 2) (linearPrecision t) : ℝ) * ε +
          (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (binaryLogScale (d + 2) t : ℝ)) * (ε * ((t : ℝ) + 1)) := by ring
      rw [e, hOneLeMul_9]
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 6) hc0) hε0.le
      linarith
    calc _ ≤ ε * (ridoutBound C d t : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = ε * ((ridoutBound C d t : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S)) := by ring
      _ ≤ ε * Real.log y := mul_le_mul_of_nonneg_left hFieldTermLeMul hε0.le
  have hLogEqBy_263 : Real.log 2 + Real.log (coefficientNorm f) < ε * Real.log y := by
    have hW : (1 : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (binaryLogScale (d + 2) t : ℝ) := by nlinarith
    have := mul_le_mul hW hQ1Impl (by linarith) (by linarith)
    nlinarith
  -- 把 S 外的对数高度和 S 内的局部贡献接到同一个整数取值上。
  obtain ⟨hoff, hHPIdentity⟩ := hP S hS (evalPair (homogenizeBinary d f) x y) x y hF0 hx hy.ne'
  have hPosOfMulPosRightIdentity : 0 < ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) :=
    lt_of_lt_of_le (by positivity) hHPIdentity
  have hLogLeS : -(Real.log |(x : ℝ)| + Real.log y) ≤
      Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
    have := Real.log_le_log (by positivity) hHPIdentity
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul hX.ne' (abs_pos.mpr hY.ne').ne',
      abs_of_pos hY] at this
    linarith
  have hCastRingHomIdentity_3 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have eNNRealOfReal_10 : |α| ≤ coefficientNorm f := realRootBound hfd (by omega) rEqZero hL1Impl hCastRingHomIdentity_3
  have hvAux := homogenizedRatio (K := ℝ) hfd.le x y hY.ne'
  have hA0Impl : 0 < |α - x / y| := by
    refine abs_pos.mpr (sub_ne_zero.mpr fun heq => hF0 ?_)
    have : ((evalPair (homogenizeBinary d f) x y : ℤ) : ℝ) = 0 := by rw [hvAux, ← heq, hCastRingHomIdentity_3, mul_zero]
    exact_mod_cast this
  apply powerStrictUpper hY (mul_pos hA0Impl hPosOfMulPosRightIdentity)
  rw [Real.log_mul hA0Impl.ne' hPosOfMulPosRightIdentity.ne']
  -- 误差至多一时使用二元式的高度估计。误差较大时分开比较分子和分母，以根的大小控制剩余项。
  by_cases h1 : |α - x / y| ≤ 1
  ·
    have integerInProof_19 : Real.log y ≤ Real.log (pairHeight x y) :=
      Real.log_le_log hY (le_max_of_le_right (le_abs_self _))
    have hxh : Real.log |(x : ℝ)| ≤ Real.log (pairHeight x y) := Real.log_le_log hX (le_max_left _ _)
    have hLogBound_109 : (C (binaryLogScale (d + 2) t) (d + 2) (linearPrecision t) : ℝ) * (1 + Real.log (formMass (augmentedHomogenization d f))) ≤
        Real.log (pairHeight x y) := by
      rw [hLc]
      calc _ ≤ (ridoutBound C d t : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S) :=
            mul_le_mul hcTImpl hQ1Impl (by linarith) (by linarith)
        _ ≤ Real.log y := hFieldTermLeMul
        _ ≤ _ := integerInProof_19
    have hDetIdentityDistinct : evalPair (augmentedHomogenization d f) x y ≠ 0 := by
      rw [evaluateAugmented]; exact mul_ne_zero (mul_ne_zero hF0 hx) hy.ne'
    have h2n : 2 ≤ binaryLogScale (d + 2) t := Nat.le_add_left 2 _
    have hIntermediateFieldNonneg : PowerOrQuadratic (binaryLogScale (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) := explicitAdmissibility (d + 2) t
    have hLogInProof_5 : OutsideFormBound (binaryLogScale (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) (1 / (((linearPrecision t : ℕ) : ℝ) + 1))
        (C (binaryLogScale (d + 2) t) (d + 2) (linearPrecision t)) (augmentedHomogenization d f) :=
      hC (binaryLogScale (d + 2) t) (d + 2) (linearPrecision t) h2n (by omega) _ hIntermediateFieldNonneg _ hG
    have hSB := hLogInProof_5 S hS x y hxy hDetIdentityDistinct hLogBound_109
    rw [evaluateAugmented, hκ, hβ] at hSB
    push_cast at hSB
    have hrR : |(x : ℝ) / y| ≤ coefficientNorm f + 1 := by
      have h := abs_add_le α ((x : ℝ) / y - α)
      rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
      linarith
    have hlip := evalDifferenceBound hfd (by linarith : (1 : ℝ) ≤ coefficientNorm f + 1) hrR (by linarith : |α| ≤ coefficientNorm f + 1)
    rw [hCastRingHomIdentity_3, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
    have hvle : |((evalPair (homogenizeBinary d f) x y : ℤ) : ℝ)| ≤
        (y : ℝ) ^ d * ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) := by
      rw [hvAux, abs_mul, abs_pow, abs_of_pos hY]
      exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le d)
    have hDPos : (0 : ℝ) < d := by linarith
    have p1 : (0 : ℝ) < (y : ℝ) ^ d := pow_pos hY d
    have p2 : (0 : ℝ) < (d : ℝ) * coefficientNorm f := mul_pos hDPos hAbsPosIdentity
    have p3Impl : (0 : ℝ) < (coefficientNorm f + 1) ^ d := pow_pos (by linarith) d
    have hOutDistinct : Real.log |((evalPair (homogenizeBinary d f) x y : ℤ) : ℝ)| ≤ (d : ℝ) * Real.log y +
        (Real.log d + Real.log (coefficientNorm f) + (d : ℝ) * Real.log (coefficientNorm f + 1)) + Real.log |α - x / y| := by
      have := Real.log_le_log (abs_pos.mpr (by exact_mod_cast hF0)) hvle
      rw [Real.log_mul p1.ne' (mul_pos (mul_pos p2 p3Impl) hA0Impl).ne', Real.log_mul (mul_pos p2 p3Impl).ne' hA0Impl.ne',
        Real.log_mul p2.ne' p3Impl.ne', Real.log_mul hDPos.ne' hAbsPosIdentity.ne', Real.log_pow, Real.log_pow] at this
      linarith
    have hN : (((binaryLogScale (d + 2) t - 1 : ℕ) : ℕ) : ℝ) ≤ (binaryLogScale (d + 2) t : ℝ) := by exact_mod_cast Nat.sub_le _ _
    -- 用分母阈值吸收次数、系数和素数集引起的对数损失。
    have aevalPderiv_5 : Real.log d + Real.log (coefficientNorm f) + (d : ℝ) * Real.log (coefficientNorm f + 1) +
        (((binaryLogScale (d + 2) t - 1 : ℕ) : ℕ) : ℝ) * logSum S ≤ ε * Real.log y / 6 := by
      have e1 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hDPos
      have e2 : Real.log (coefficientNorm f + 1) ≤ 1 + Real.log (coefficientNorm f) := by
        have := Real.log_le_log (by linarith) (show coefficientNorm f + 1 ≤ 2 * coefficientNorm f by linarith)
        rw [Real.log_mul two_ne_zero hAbsPosIdentity.ne'] at this
        linarith
      have e3Impl : (d : ℝ) * Real.log (coefficientNorm f + 1) ≤ d * (1 + Real.log (coefficientNorm f)) :=
        mul_le_mul_of_nonneg_left e2 hDPos.le
      have e4 : 12 * (d : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) := by
        linarith [sq_nonneg (d : ℝ), hDPos]
      have e5 : 0 ≤ (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) - 6 * ((d : ℝ) + 1)) * Real.log (coefficientNorm f) :=
        mul_nonneg (by linarith [sq_nonneg (d : ℝ), hDPos]) hLogIdentity_11
      have e6 : 0 ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) * logSum S := by positivity
      have e7Impl : 0 ≤ (binaryLogScale (d + 2) t : ℝ) * Real.log (coefficientNorm f) := mul_nonneg hn0Impl hLogIdentity_11
      have e8 := mul_le_mul_of_nonneg_right hN hσ
      linarith
    rw [abs_of_pos hY] at hoff
    exact combineLogErrors hd0Impl hSubMemPow integerInProof_19 hxh hSB hoff hOutDistinct aevalPderiv_5
  ·
    push_neg at h1
    have hlAImpl : 0 < Real.log |α - x / y| := Real.log_pos h1
    have hfarImpl : -(Real.log 2 + Real.log (coefficientNorm f)) - 2 * Real.log y ≤
        Real.log |α - x / y| + Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
      by_cases h2 : |(x : ℝ)| ≤ 2 * coefficientNorm f * y
      · have := Real.log_le_log hX h2
        rw [Real.log_mul (by positivity) hY.ne', Real.log_mul two_ne_zero hAbsPosIdentity.ne'] at this
        linarith
      · push_neg at h2
        have habs : |(x : ℝ) / y| - |α| ≤ |α - x / y| := by
          rw [abs_sub_comm α]; exact abs_sub_abs_le_abs_sub _ _
        rw [abs_div, abs_of_pos hY] at habs
        have hL2 : coefficientNorm f ≤ |(x : ℝ)| / (2 * y) := by rw [le_div_iff₀ (by positivity)]; linarith
        have e : |(x : ℝ)| / y - |(x : ℝ)| / (2 * y) = |(x : ℝ)| / (2 * y) := by field_simp; ring
        have hgeImpl : |(x : ℝ)| / (2 * y) ≤ |α - x / y| := by linarith
        have := Real.log_le_log (by positivity) hgeImpl
        rw [Real.log_div hX.ne' (by positivity), Real.log_mul two_ne_zero hY.ne'] at this
        linarith
    linarith
/-- 汇总平方根判据下的逼近结论，并统一依赖次数及精度的门槛。 原名 w439130.v447140.w231124。-/
theorem packageRidoutThreshold : SqrtToRidout := deduceRidout proveAugmentedProperties localProductLower
end Arithmetic.Roth
end
end
