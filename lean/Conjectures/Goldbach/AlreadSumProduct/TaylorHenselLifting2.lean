import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates9
import Conjectures.Goldbach.AlreadSumProduct.TaylorHenselLifting
import Conjectures.Goldbach.AlreadSumProduct.EtaleCharts2
import Conjectures.Goldbach.AlreadSumProduct.GrowthFunctionSizes
import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination7

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 通过泰勒展开逐次提升方程的解。计算素理想的重数及其在扩域中的变化。研究绝对值与一阶形变。 -/

/- P.M05907 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open NumberField IsDedekindDomain Arithmetic.One Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
namespace ArithVariantsCond_30
section Base
variable {L : Type} [Field L] [NumberField L]
/-- 用整数阶数定义 nNReal_2。 -/ def nNReal_2 (w : PrA L) (q : ℕ) : NNReal := ⟨(q : ℝ) ^ (1 / (valIdL w (q : L) : ℝ)), by positivity⟩
/-- 证明 1 < nNReal_2 w q。 -/ theorem oneLtNNReal {w : PrA L} {q : ℕ} (hw : Over w q) : 1 < nNReal_2 w q := by
  rw [← NNReal.coe_lt_coe]
  exact Real.one_lt_rpow (by exact_mod_cast hw.1.one_lt)
    (div_pos one_pos (by exact_mod_cast MapRingEquivApplyMapRingHomApplyTheory.valuationEqPos hw))
/-- 给出 w.adicAbv (oneLtNNReal hw) y 的等价表达式。 -/ theorem adicAbvEqPow {w : PrA L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0) :
    w.adicAbv (oneLtNNReal hw) y = (q : ℝ) ^ (-pMemIdeal w q y) := by
  have hvAux : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show ((WithZeroMulInt.toNNReal (ne_zero_of_lt (oneLtNNReal hw)) (w.valuation L y) : NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ hvAux, NNReal.coe_zpow]
  rw [show ((nNReal_2 w q : NNReal) : ℝ) = (q : ℝ) ^ (1 / (valIdL w (q : L) : ℝ)) from rfl,
    ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1
  simp only [pMemIdeal, valIdL]
  push_cast
  ring
end Base
section SubalgebraAbsValCond
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
/-- 由 adicAbv 构造 absoluteValueAux_3。 -/ def absoluteValueAux_3 (ψ : F →ₐ[ℚ] L) {w : PrA L} {q : ℕ} (hw : Over w q) : AbsoluteValue F ℝ :=
  (w.adicAbv (oneLtNNReal hw)).comp (f := ψ.toRingHom) ψ.toRingHom.injective
/-- 给出 absoluteValueAux_3 ψ hw y 的等价表达式。 -/ theorem absoluteValueEqPow (ψ : F →ₐ[ℚ] L) {w : PrA L} {q : ℕ} (hw : Over w q) {y : F} (hy : y ≠ 0) :
    absoluteValueAux_3 ψ hw y = (q : ℝ) ^ (-pMemIdeal w q (ψ y)) :=
  adicAbvEqPow hw ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hy)
/-- 证明条件 IsNonarchimedean。 -/ theorem isNonarchimedeanAbsVal_2 (ψ : F →ₐ[ℚ] L) {w : PrA L} {q : ℕ} (hw : Over w q) : IsNonarchimedean (absoluteValueAux_3 ψ hw) :=
  fun x y => by
    have h := HeightOneSpectrum.isNonarchimedean_adicAbv w (oneLtNNReal hw) (ψ x) (ψ y)
    rw [← map_add] at h
    exact h
/-- 证明 absoluteValueAux_3 ψ hw z = padicNorm q z。 -/ theorem absoluteValueEqPadicNorm (ψ : F →ₐ[ℚ] L) {w : PrA L} {q : ℕ} (hw : Over w q) (z : ℚ) :
    absoluteValueAux_3 ψ hw z = padicNorm q z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have e0 : (valIdL w (q : L) : ℝ) ≠ 0 := by exact_mod_cast (MapRingEquivApplyMapRingHomApplyTheory.valuationEqPos hw).ne'
  rw [absoluteValueEqPow ψ hw (Rat.cast_ne_zero.2 hz), map_ratCast, pMemIdeal, TsumEqFinsumNormEqProdTheory.valuationEqEqPadicValRat_2 hw hz,
    padicNorm.eq_zpow_of_ne_zero hz]
  push_cast
  rw [mul_div_cancel_right₀ _ e0, ← Real.rpow_intCast]
  push_cast
  rfl
/-- 化简左端为 pMemIdeal w q (ψ y)。 -/ theorem logbEq (ψ : F →ₐ[ℚ] L) {w : PrA L} {q : ℕ} (hw : Over w q) {y : F} (hy : y ≠ 0) :
    -Real.logb q (absoluteValueAux_3 ψ hw y) = pMemIdeal w q (ψ y) := by
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  rw [absoluteValueEqPow ψ hw hy, Real.logb_rpow (by linarith) hq.ne', neg_neg]
end SubalgebraAbsValCond
/-- 证明 max a 0 + max b 0 - max (-a) 0 ≤ max a b。 -/ theorem maxBound_35 (a b : ℝ) (h : ¬ (0 < a ∧ 0 < b)) : max a 0 + max b 0 - max (-a) 0 ≤ max a b := by
  have la := le_max_left a b
  have lb := le_max_right a b
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.2 ha)]
    rcases not_and_or.1 h with h' | h' <;> linarith
section BelowA
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
/-- 给出 pMemIdeal w q (ψ y) 的等价表达式。 -/ theorem valuationEqEq_54 {ψ : F →ₐ[ℚ] L} {w : PrA L} {q : ℕ} (hw : Over w q) {P : PrA F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F} (hy : y ≠ 0) :
    pMemIdeal w q (ψ y) = (valIdL P y : ℝ) / (valIdL P (q : F) : ℝ) := by
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer F
  have hValEqZeroLtIff_4 : P.valuation F π ≠ 0 := by
    rw [hπ]
    exact WithZero.exp_ne_zero
  have hValueNeZero : π ≠ 0 := (Valuation.ne_zero_iff _).1 hValEqZeroLtIff_4
  have hMapNeZeroIffDistinct_2 : ψ π ≠ 0 := (map_ne_zero_iff ψ ψ.toRingHom.injective).2 hValueNeZero
  have key : ∀ z : F, z ≠ 0 → valIdL w (ψ z) = valIdL P z * valIdL w (ψ π) := by
    intro z hz
    have hValEqOne_3 : P.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
    have hu : z / π ^ valIdL P z ≠ 0 := div_ne_zero hz (zpow_ne_zero _ hValueNeZero)
    have diffExp : WithZero.log (P.valuation F (z / π ^ valIdL P z)) = 0 := by
      rw [map_div₀, map_zpow₀, WithZero.log_div hValEqOne_3 (zpow_ne_zero _ hValEqZeroLtIff_4), WithZero.log_zpow, hπ,
        WithZero.log_exp]
      simp [valIdL]
    have hAsIdealIff : P.valuation F (z / π ^ valIdL P z) = 1 := by
      rw [← WithZero.exp_log ((Valuation.ne_zero_iff (P.valuation F)).2 hu), diffExp, WithZero.exp_zero]
    have hwu := (MapRingEquivApplyMapRingHomApplyTheory.valuationIff_13 hP hu).1 hAsIdealIff
    have hwz : w.valuation L (ψ z) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hz)
    have hValDistinct_5 : w.valuation L (ψ π) ≠ 0 := (Valuation.ne_zero_iff _).2 hMapNeZeroIffDistinct_2
    have h0 := congrArg WithZero.log hwu
    rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, WithZero.log_div hwz (zpow_ne_zero _ hValDistinct_5),
      WithZero.log_zpow, WithZero.log_one, smul_eq_mul] at h0
    rw [show valIdL w (ψ z) = -WithZero.log (w.valuation L (ψ z)) from rfl,
      show valIdL w (ψ π) = -WithZero.log (w.valuation L (ψ π)) from rfl]
    linear_combination -h0
  have hValEqBy_13 : P.valuation F π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have he : 0 < valIdL w (ψ π) := OrderOfDvdCardNpowMemZpowersTheory.valuationEqPos_3 w hMapNeZeroIffDistinct_2 ((hP π).1 hValEqBy_13)
  have hq : valIdL w (q : L) = valIdL P (q : F) * valIdL w (ψ π) := by
    rw [← key _ (Nat.cast_ne_zero.2 hw.1.ne_zero), map_natCast]
  rw [pMemIdeal, key y hy, hq]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')
/-- 证明 valIdL P (q : F) 为正。 -/ theorem valuationEqPos_4 {ψ : F →ₐ[ℚ] L} {w : PrA L} {q : ℕ} (hw : Over w q) {P : PrA F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) : 0 < valIdL P (q : F) := by
  have h : w.valuation L (ψ (q : F)) < 1 := by
    rw [map_natCast]
    exact (MapRingEquivApplyMapRingHomApplyTheory.valuationIffAsIdeal w q).2 hw.2
  exact OrderOfDvdCardNpowMemZpowersTheory.valuationEqPos_3 P (Nat.cast_ne_zero.2 hw.1.ne_zero) ((hP _).2 h)
/-- 估计 maxAux_10 (pMemIdeal w q) (ψ y) 的上界。 -/ theorem logBound_188 (ψ : F →ₐ[ℚ] L) {w : PrA L} {q : ℕ} (hw : Over w q) {y : F} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    maxAux_10 (pMemIdeal w q) (ψ y) ≤ max (pMemIdeal w q (ψ y)) (pMemIdeal w q (ψ (1 - y))) := by
  unfold maxAux_10
  rw [show (1 : L) - ψ y = ψ (1 - y) by simp]
  apply maxBound_35
  rintro ⟨ha, hb⟩
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have h1 : absoluteValueAux_3 ψ hw y < 1 := by
    rw [absoluteValueEqPow ψ hw hy0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h2 : absoluteValueAux_3 ψ hw (1 - y) < 1 := by
    rw [absoluteValueEqPow ψ hw (sub_ne_zero.2 hy1.symm)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h := isNonarchimedeanAbsVal_2 ψ hw y (1 - y)
  rw [add_sub_cancel, map_one] at h
  exact absurd h (not_le.2 (max_lt h1 h2))
end BelowA
end ArithVariantsCond_30
open ArithVariantsCond_30 in
/-- 证明条件 ArithVariantsCond_30。 -/ theorem oneLtFinrankPos : ArithVariantsCond_30 := by
  intro hB F L _ _ _ _ ψ w q d x₀ u γ hd hw hx0 hx1 lmulCharpoly_4 hs 𝒮 hsym
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have hq0Aux : (0 : ℝ) < q := by linarith
  have hd0Aux : 0 < d := hd ▸ Module.finrank_pos
  have logHeightLeNum := absoluteValueEqPadicNorm ψ hw
  set A := absoluteValueAux_3 ψ hw with hA
  have hValEqEq_25 : ∀ f ∈ 𝒮, A (valuationEq_9 (lmulCharpoly d x₀) u f : F) ≤ 1 := fun f hf => by
    rw [logHeightLeNum]
    exact_mod_cast hsym f hf
  obtain ⟨h1, h2⟩ := hB F A d x₀ u γ hd hx0 hx1 lmulCharpoly_4 (Or.inl (isNonarchimedeanAbsVal_2 ψ hw)) hValEqEq_25
  have hx1Impl : 1 - x₀ ≠ 0 := sub_ne_zero.2 hx1.symm
  have la : -Real.logb q (A x₀) = pMemIdeal w q (ψ x₀) := logbEq ψ hw hx0
  have lb : -Real.logb q (A (1 - x₀)) = pMemIdeal w q (ψ (1 - x₀)) := logbEq ψ hw hx1Impl
  have lc : -Real.logb q (A (val5 x₀ u)) = pMemIdeal w q (ψ (val5 x₀ u)) := logbEq ψ hw hs
  have pa : 0 < A x₀ := A.pos hx0
  have pb : 0 < A (1 - x₀) := A.pos hx1Impl
  have pc : 0 < A (val5 x₀ u) := A.pos hs
  have hcusp := logBound_188 ψ hw hx0 hx1
  have hminAux : Real.logb q (min (A x₀) (A (1 - x₀))) ≤ -max (pMemIdeal w q (ψ x₀)) (pMemIdeal w q (ψ (1 - x₀))) := by
    have e1 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_left (A x₀) (A (1 - x₀)))
    have e2 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_right (A x₀) (A (1 - x₀)))
    rcases le_total (pMemIdeal w q (ψ x₀)) (pMemIdeal w q (ψ (1 - x₀))) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  refine ⟨?_, fun hDLtQ => ?_, fun hDLtQ ρ hρ hcong hvalAux P hP => ?_⟩
  · have hfac : A (d.factorial : F) = (q : ℝ) ^ (-(padicValNat q d.factorial : ℝ)) := by
      have e : ((d.factorial : ℚ) : F) = (d.factorial : F) := Rat.cast_natCast _
      rw [← e, logHeightLeNum, padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast d.factorial_ne_zero), padicValRat.of_nat, Nat.padicValNat_def, Rat.cast_zpow, Rat.cast_natCast, ← Real.rpow_intCast]
      simp
    have hmax : max 1 (A (d.factorial : F))⁻¹ = (q : ℝ) ^ (padicValNat q d.factorial : ℝ) := by
      rw [hfac, ← Real.rpow_neg hq0Aux.le, neg_neg]
      exact max_eq_right (Real.one_le_rpow hq.le (Nat.cast_nonneg _))
    rw [hmax] at h1
    have hK : 0 < 4 * (d : ℝ) * 4 ^ d := by positivity
    have diffExp := Real.logb_le_logb_of_le hq pc h1
    rw [Real.logb_mul (by positivity) (lt_min pa pb).ne', Real.logb_pow, Real.logb_mul hK.ne' (by positivity),
      Real.logb_rpow hq0Aux hq.ne'] at diffExp
    nlinarith
  · obtain ⟨hle, -⟩ := h2 q hw.1 hDLtQ logHeightLeNum
    have := Real.logb_le_logb_of_le hq pc hle
    linarith
  · have hA1 : A x₀ = 1 := by
      rw [hA, absoluteValueEqPow ψ hw hx0]
      simp [pMemIdeal, valIdL, hvalAux]
    have hlt := (h2 q hw.1 hDLtQ logHeightLeNum).2 ρ hρ hcong hA1
    have hpos : 0 < pMemIdeal w q (ψ (val5 x₀ u)) := by
      rw [hA, absoluteValueEqPow ψ hw hs] at hlt
      by_contra hc
      push Not at hc
      exact absurd hlt (not_lt.2 (Real.one_le_rpow hq.le (by linarith)))
    have realAux_31 : (0 : ℝ) < valIdL P (q : F) := by exact_mod_cast valuationEqPos_4 hw hP
    rw [valuationEqEq_54 hw hP hs] at hpos ⊢
    have hPs : 0 < valIdL P (val5 x₀ u) := by exact_mod_cast (div_pos_iff_of_pos_right realAux_31).1 hpos
    have h1le : (1 : ℝ) ≤ valIdL P (val5 x₀ u) := by exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
    exact div_le_div_of_nonneg_right h1le realAux_31.le
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M71612 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open NumberField IsDedekindDomain Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
namespace ArithVariantsCond_22
/-- 证明 maxAux_10 v y = v y + max (v (1 - y)) 0。 -/ theorem maxEq_14 {L : Type} [Field L] (v : L → ℝ) (y : L) :
    maxAux_10 v y = v y + max (v (1 - y)) 0 := by
  have h := max_zero_sub_max_neg_zero_eq_self (v y)
  unfold maxAux_10
  linarith
/-- 证明 pMemIdeal w q y = 0。 -/ theorem valueEqZero_431 {L : Type} [Field L] [NumberField L] (w : PrA L) (q : ℕ) {y : L}
    (h : w.valuation L y = 1) : pMemIdeal w q y = 0 := by
  simp [pMemIdeal, valIdL, h]
/-- 估计 AbcStatement.ht x 的上界。 -/ theorem abcStatementBound_8 {F : Type} [Field F] [NumberField F] (x : F) :
    AbcStatement.ht x ≤ AbcStatement.ht (1 - x) + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sub_le (1 : F) (1 - x)
  rw [sub_sub_cancel, Height.logHeight₁_one, totalWeight_eq_finrank] at h
  unfold AbcStatement.ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith
end ArithVariantsCond_22
open ArithVariantsCond_22 in
/-- 证明条件 ArithVariantsCond_22。 -/ theorem mapNeZeroSubNeZero : ArithVariantsCond_22 := by
  intro hP hC hH L F _ _ _ _ _ σ w τ x S hw hx0 hx1 hS
  have algMap146 : σ x ≠ 0 := (map_ne_zero σ).2 hx0
  have h0 := hP L w τ (σ x) hw algMap146
  have hh := hH hC L F σ w τ (1 - x) hw (sub_ne_zero.2 (Ne.symm hx1))
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  unfold primesLog_2 at h0 hh
  simp only [map_sub, map_one, finsum_eq_sum_of_fintype] at h0 hh ⊢
  simp only [maxEq_14, map_sub, map_one]
  have hA : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L, id (pMemIdeal (w q) q (g (σ x))) * Real.log (q : ℕ)) =
      ∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, pMemIdeal (w q) q (g (σ x)) * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra hqS
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [valueEqZero_431 _ _ (hS q hqS g).1]
  have hB : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L, max (pMemIdeal (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ)) =
      ∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, max (pMemIdeal (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra hqS
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [valueEqZero_431 _ _ (hS q hqS g).2]
  rw [hA] at h0
  rw [hB] at hh
  have hsplit : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, (pMemIdeal (w q) q (g (σ x)) + max (pMemIdeal (w q) q (1 - g (σ x))) 0) *
        Real.log (q : ℕ)) + ∑ g : L ≃ₐ[ℚ] L, (-Real.log ‖τ (g (σ x))‖ + max (-Real.log ‖1 - τ (g (σ x))‖) 0) =
      ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, pMemIdeal (w q) q (g (σ x)) * Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖) +
        ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, max (pMemIdeal (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, max (-Real.log ‖1 - τ (g (σ x))‖) 0) := by
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hz : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, pMemIdeal (w q) q (g (σ x)) * Real.log (q : ℕ)) +
      ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖ = 0 := by
    simpa [div_eq_zero_iff, hn.ne'] using h0
  rw [hsplit, hz, zero_add]
  linarith [abcStatementBound_8 x]
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M73440 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open Polynomial NumberField IsDedekindDomain Arithmetic.One Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
/-- 化简左端为 0。 -/ private theorem valueEqZero_794 (hlinAux : NumFieldValEq_2) {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) :
    val5 x₀ (0 : Fin d → ℚ) = 0 := by
  have h := hlinAux F d x₀ 1 0 0
  simp only [one_smul, add_zero, Rat.cast_one, one_mul] at h
  simpa using h
/-- 给出 val5 x₀ (∑ b ∈ t, c b • u b) 的等价表达式。 -/ private theorem valuationEqEq_55 (hlinAux : NumFieldValEq_2) {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F)
    {ι : Type} (t : Finset ι) (c : ι → ℚ) (u : ι → Fin d → ℚ) :
    val5 x₀ (∑ b ∈ t, c b • u b) = ∑ b ∈ t, (c b : F) * val5 x₀ (u b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using valueEqZero_794 hlinAux x₀
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hlinAux F d x₀ (c a) (u a), ih]
/-- 逐点证明 (C * v) a = ∑ b, C a b • v b。 -/ private theorem mulEqSum_3 {s d : ℕ} (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ) (a : Fin s) :
    (C * v) a = ∑ b, C a b • v b := by
  funext l
  simp [Matrix.mul_apply, Finset.sum_apply]
/-- 给出 matrixAux_164 x₀ ψ (C * v) 的等价表达式。 -/ private theorem matrixEqAlgebraMap_2 (hlinAux : NumFieldValEq_2) {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    {d s : ℕ} (x₀ : F) (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ) :
    matrixAux_164 x₀ ψ (C * v) = (Rat.castHom L).mapMatrix C * matrixAux_164 x₀ ψ v := by
  ext a a'
  rw [Matrix.mul_apply]
  simp only [matrixAux_164, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom]
  rw [mulEqSum_3, valuationEqEq_55 hlinAux x₀ Finset.univ (C a) (fun b => v b), map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_mul, map_ratCast]
/-- 证明条件 ArithVariantsCond_28。 -/ theorem matrixDetMul : ArithVariantsCond_28 := by
  intro hlinAux F L _ _ _ _ d s x₀ ψ C v
  rw [matrixEqAlgebraMap_2 hlinAux, Matrix.det_mul, ← RingHom.map_det, Rat.coe_castHom]
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M31926 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open Polynomial
namespace NumFieldValEq_2
/-- 给出有限和的等价表达式。 -/ theorem sumEq_353 {d : ℕ} (c : ℚ) (u u' : Fin d → ℚ) :
    (∑ i, C ((c • u + u') i) * X ^ (i : ℕ)) =
      c • (∑ i, C (u i) * X ^ (i : ℕ)) + ∑ i, C (u' i) * X ^ (i : ℕ) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C_add, C_mul, add_mul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_eq_C_mul, mul_assoc]
end NumFieldValEq_2
/-- 证明条件 NumFieldValEq_2。 -/ theorem arithmeticOne_5 : NumFieldValEq_2 := by
  intro F _ _ d x₀ c u u'
  simp only [Arithmetic.One.val5]
  rw [NumFieldValEq_2.sumEq_353, map_add, map_smul, map_add, map_smul, Algebra.smul_def, eq_ratCast]
  ring
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M68520 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
namespace MatrixDetCond_10
/-- 化简左端为 ‖x‖。 -/ private lemma equivEqNorm {s : ℕ} (σ : Equiv.Perm (Fin s)) (x : ℂ) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
end MatrixDetCond_10
/-- 证明条件 MatrixDetCond_10。 -/ theorem htermEquiv : MatrixDetCond_10 := by
  intro s N K m hK hN
  have htermA : ∀ σ : Equiv.Perm (Fin s),
      ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (σ i) i‖ ≤ ∏ i, K * m i := by
    intro σ
    rw [MatrixDetCond_10.equivEqNorm, norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hN (σ i) i)
  calc ‖N.det‖ = ‖∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (σ i) i‖ := by
        rw [Matrix.det_apply']
    _ ≤ ∑ σ : Equiv.Perm (Fin s), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), ∏ i, K * m i := Finset.sum_le_sum fun σ _ => htermA σ
    _ = s.factorial * K ^ s * ∏ a', m a' := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M97454 -/
section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open Arithmetic.One Arithmetic.submoduleMatrix.NumberFieldSide
/-- 由 rootsAux_3 推出 SymbolBound。 -/ theorem rangeCoeff_2 : SymbolBound :=
  rootsAux_3 hyPowerSeries factorialBoundFactorial hcritDerivative matrixIsLowerTriangular powerSeries_10
    (boundMax powerSeriesCoeff_2 hunitOrder subNeZeroPos hasseDerivEval maxLeMaxLeRfl posMulNeZero rangeHGdef maxFactorial_4
      hunitPowerSeries posPowerSeries)
    lmulCharpolyPowerSeries (fEqArith isNontrivialAux fEq_16) algebraicClosureArith hrowsMatrix
    (linearPlace ⟨arithmeticOne_5, matrixDetMul, valuationEqEquiv, htermEquiv, oneLtFinrankPos, hrowsValEq, primePadicValNat, mapNeZeroSubNeZero_2,
      mapNeZeroSubNeZero, algebraicClosureIsAlgClosed, finrankPosFintypeCardLeFinran⟩ normNormNeZeroIff_2 toRingHomToAlgebra finrankFinrankPos_19 finrankCastPos_4)
    mvPolyFactorial
end Arithmetic.Variants.TowerComparisons.SymbolBound
end

/- P.M02302 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.WittTaylorExpansion
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open APF.ResGeo (PFC)
open Fintype (card)
/-- 汇集 β、z 等数据。 -/ structure WittVectorData (Φ η ψ ζ : Type) where
  β : ψ → Φ × (η → ℤ)
  z : ψ → ζ → Option (Φ × (η → ℤ))
/-- 取值为 v μ.1 * (∏ j, u j ^ μ.2 j : Sˣ)。 -/ def wittVector_13 {Φ η S : Type} [Fintype η] [CommRing S] (v : Φ → S) (u : η → Sˣ) (μ : Φ × (η → ℤ)) : S :=
  v μ.1 * (∏ j, u j ^ μ.2 j : Sˣ)
namespace WittVectorData
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ)
/-- 取值为 wittVector_13 v u (𝒞.β f)。 -/ def mvP4 {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) : S := wittVector_13 v u (𝒞.β f)
/-- 取值为 (𝒞.z f i).elim 0 (wittVector_13 v u)。 -/ def evalE2 {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) (i : ζ) : S := (𝒞.z f i).elim 0 (wittVector_13 v u)
/-- 规定 card η + card ψ + card ζ ≤ g 等条件。 -/ def CardAbs [Fintype ψ] [Fintype ζ] (g : ℕ) : Prop := card η + card ψ + card ζ ≤ g ∧
  ∀ f j, ((𝒞.β f).2 j).natAbs ≤ g ∧ ∀ i μ, 𝒞.z f i = some μ → (μ.2 j).natAbs ≤ g
/-- 取值为 𝒞.mvP4 v u f.1 ^ b * v f.2 ^ D。 -/ def mvPolyAux_81 {S : Type} [CommRing S] (b D : ℕ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) : S :=
  𝒞.mvP4 v u f.1 ^ b * v f.2 ^ D
/-- 用积定义 elimEvalEq。 -/ def elimEvalEq {S : Type} [CommRing S] (inv : Φ → Φ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) : ζ ⊕ Option Φ → S :=
  Sum.elim (𝒞.evalE2 v u f.1) fun o => o.elim 1 v * v (inv f.2)
end WittVectorData
section AtPrime
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} (𝓜 : BinGauss γ s Φ Unit) (𝒞 : WittVectorData Φ η ψ ζ) (p : ℕ) [Fact p.Prime]
  (n : ℕ) (c : γ → WittVector p (PFC p))
/-- 规定 IsPointAux 的适用条件。 -/ def IsPointWittVectorCond {S : Type} [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S) (v : Pt p Φ S) :
    Prop := IsPointAux 𝓜 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T Θ v
/-- 要求存在 Q 使 ev (PFC p) _ v Q ≠ 0。 -/ def InjectiveAlgeCond (k : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra (PFC p) Ω] T Θ (v : Pt p Φ Ω),
  IsPointWittVectorCond 𝓜 p c T Θ v → Function.Injective (ev (PFC p) (fun _ : Fin s => n) T) →
    ∃ Q ∈ smDep p (fun _ : Φ => n) (PFC p) 1 k, ev (PFC p) _ v Q ≠ 0 ∧ ∀ f, ∃ R ∈ smDep p (fun _ : ζ => n) (PFC p) 1 k,
      ∀ (Ω' : Type) [Field Ω'] [Algebra (PFC p) Ω'] [Algebra Ω Ω'] [IsScalarTower (PFC p) Ω Ω']
        (u : η → (WittVector p Ω')ˣ), algebraMap Ω Ω' (ev (PFC p) _ v Q) =
          mvPolyIteratedPreimage (𝒞.mvP4 (Pt.map (algebraMap Ω Ω') v) u f) R (𝒞.evalE2 (Pt.map (algebraMap Ω Ω') v) u f)
/-- 要求存在满足所列约束的 R。 -/ def WittVectorMvPolyCond (b D k : ℕ) (P : MatCoeffCarrier (PFC p) n Φ) : Prop :=
  ∀ f, ∃ R ∈ smDep p (fun _ : ζ ⊕ Option Φ => n) (PFC p) 1 k, ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ
    (v : Pt p Φ S) (u : η → (WittVector p S)ˣ), IsPointWittVectorCond 𝓜 p c T Θ v →
      ev (PFC p) _ v P = mvPolyIteratedPreimage (𝒞.mvPolyAux_81 b D v u f) R (𝒞.elimEvalEq 𝓜.inv v u f)
/-- 规定 ev (PFC p) _ v P 非零。 -/ def InjectiveCond_3 (P : MatCoeffCarrier (PFC p) n Φ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra (PFC p) Ω] T Θ (v : Pt p Φ Ω),
  IsPointWittVectorCond 𝓜 p c T Θ v → Function.Injective (ev (PFC p) (fun _ : Fin s => n) T) → ev (PFC p) _ v P ≠ 0
/-- 要求存在 m 等，使所列约束同时成立。 -/ def MvPolyTotalDegreeCond_25 (b D e : ℕ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → MatCoeffCarrier (PFC p) n (Fin s)) (P : Fin m → MatCoeffCarrier (PFC p) n Φ) (h : MvPolynomial (Fin s) (PFC p)),
    h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ smDep p _ _ 1 e ∧ WittVectorMvPolyCond 𝓜 𝒞 p n c b D e (P i)) ∧
    ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v →
      ev (PFC p) _ T (grpOver p (fun _ : Fin s => n) _ h) = ∑ i, ev (PFC p) _ T (A i) * ev (PFC p) _ v (P i)
end AtPrime
/-- 规定 AevalCondIsUnitCond 𝓜 I 等条件。 -/ def IsAdmissible (g : ℕ) {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} (𝓜 : BinGauss γ s Φ Unit) (I : Ideal (MvPolynomial γ ℤ)) :
    Prop := AevalCondIsUnitCond 𝓜 I ∧ AevalCondIsUnitCond_2 𝓜 I ∧ CardBddDegreeCond g 𝓜
variable (a : ℕ) (G : ℕ → ℕ)
/-- 要求存在满足所列约束的 E。 -/ def ModelIsAdmissibleCond_4 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ Unit) I (n g : ℕ),
  IsAdmissible g 𝓜 I → 0 < n → n ≤ a → ∃ E ≤ G g, ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PFC p)), AevalCond_2 I c →
    ∀ P ∈ smDep p (fun _ : Φ => n) (PFC p) 1 g, ∃ A : Fin 𝓜.W.natDegree → MatCoeffCarrier (PFC p) n (Fin s),
      (∀ j, A j ∈ smDep p _ _ 1 (G g)) ∧ ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S),
        IsPointWittVectorCond 𝓜 p c T Θ v →
        (derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^ (E * p ^ (n - 1)) *
          ev (PFC p) _ v P = ∑ j, ev (PFC p) _ T (A j) * Θ.coeff 0 ^ (j : ℕ)
/-- 规定左端为 0。 -/ def ModelPrimeCond_2 : Prop := ∀ (γ Φ η : Type) [Fintype η] (s : ℕ) (𝓜 : BinGauss γ s Φ Unit) I, AevalCondIsUnitCond 𝓜 I →
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PFC p)) (P : MatCoeffCarrier (PFC p) n (Φ ⊕ η ⊕ η)), AevalCond_2 I c → 0 < n →
    (∀ (Ω : Type) [Field Ω] [Algebra (PFC p) Ω] T Θ (v : Pt p Φ Ω) (u : η → (WittVector p Ω)ˣ), IsPointWittVectorCond 𝓜 p c T Θ v →
      Function.Injective (ev (PFC p) (fun _ : Fin s => n) T) →
      ev (PFC p) _ (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S) (u : η → (WittVector p S)ˣ), IsPointWittVectorCond 𝓜 p c T Θ v →
      ev (PFC p) _ (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p S)ˣ))) P = 0
/-- 要求存在 m 等，使所列约束同时成立。 -/ def ModelIsAdmissibleCond : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ Unit) I (n g : ℕ),
  IsAdmissible g 𝓜 I → 0 < n → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PFC p)), AevalCond_2 I c →
    ∃ (m : ℕ) (Ω : Fin m → Type) (_ : ∀ i, Field (Ω i)) (_ : ∀ i, Algebra (PFC p) (Ω i)) (T : ∀ i, Pt p (Fin s) (Ω i))
      (Θ : ∀ i, WittVector p (Ω i)) (v : ∀ i, Pt p Φ (Ω i)) (Γ : Fin m → MvPolynomial Φ (PFC p)),
      (∀ i, IsPointWittVectorCond 𝓜 p c (T i) (Θ i) (v i) ∧ Function.Injective (ev (PFC p) (fun _ : Fin s => n) (T i)) ∧
        (Γ i).totalDegree ≤ 2 * g ∧ ∀ j, aeval (fun f => (v j f).coeff 0) (Γ i) ≠ 0 ↔ i = j) ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra (PFC p) Ω'] T' carrierA (v' : Pt p Φ Ω'), IsPointWittVectorCond 𝓜 p c T' carrierA v' →
        Function.Injective (ev (PFC p) (fun _ : Fin s => n) T') →
        ∃ (i : Fin m) (χ : Ω i →ₐ[PFC p] Ω'), ∀ f, ∀ j < n, χ ((v i f).coeff j) = (v' f).coeff j
/-- 要求存在 P 使 InjectiveCond_3 𝓜 p n c P。 -/ def ModelIsAdmissibleCond_6 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] (s : ℕ) (𝓜 : BinGauss γ s Φ Unit) I
  (𝒞 : WittVectorData Φ η ψ ζ) (n g k b : ℕ), IsAdmissible g 𝓜 I → 0 < n → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PFC p)),
    AevalCond_2 I c → InjectiveAlgeCond 𝓜 𝒞 p n c k → ∃ P ∈ smDep p (fun _ : Φ => n) (PFC p) 1 (b * k + 2 * g : ℕ),
      InjectiveCond_3 𝓜 p n c P ∧ WittVectorMvPolyCond 𝓜 𝒞 p n c b (2 * g) (b * k + 2 * g) P
/-- 要求存在满足所列约束的 N。 -/ def ModelIsAdmissibleCond_7 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ Unit) I (n g : ℕ),
  IsAdmissible g 𝓜 I → 0 < n → n ≤ a → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PFC p)), AevalCond_2 I c →
    ∀ P ∈ smDep p (fun _ : Φ => n) (PFC p) 1 g, InjectiveCond_3 𝓜 p n c P →
      ∃ N ∈ smDep p (fun _ : Fin s => n) (PFC p) 1 (G g), ∃ P' ∈ smDep p (fun _ : Φ => n) (PFC p) 1 (G g), N ≠ 0 ∧
        ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v →
          ev (PFC p) _ T N = ev (PFC p) _ v P * ev (PFC p) _ v P'
/-- 要求存在满足所列约束的 D'。 -/ def ModelIsAdmissibleCond_5 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ Unit) I (n t g : ℕ),
  IsAdmissible g 𝓜 I → 0 < n → ∃ D' ≤ G (g + n + t), ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PFC p)), AevalCond_2 I c →
    ∃ Δ : (ProjH fun _ : Fin s => n) → MatCoeffCarrier (PFC p) n Φ → MatCoeffCarrier (PFC p) n Φ, ∀ J, idlEqP p 1 J ≤ t →
      (∀ (k : ℕ) P, P ∈ smDep p _ _ 1 k → Δ J P ∈ smDep p _ _ 1 (k + D' : ℕ)) ∧
      (∀ (η ψ ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : WittVectorData Φ η ψ ζ) (b E k : ℕ) P, WittVectorMvPolyCond 𝓜 𝒞 p n c b E k P →
        WittVectorMvPolyCond 𝓜 𝒞 p n c b (E + D') (k + D') (Δ J P)) ∧
      ∀ (N : MatCoeffCarrier (PFC p) n (Fin s)) P P', (∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S),
          IsPointWittVectorCond 𝓜 p c T Θ v → ev (PFC p) _ T N = ev (PFC p) _ v P * ev (PFC p) _ v P') →
        ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v →
          ev (PFC p) _ T (D p _ J N) =
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J, ev (PFC p) _ v (Δ q.1 P) * ev (PFC p) _ v (Δ q.2 P')
/-- 要求存在满足所列约束的 D。 -/ def ModelIsAdmissibleCond_3 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ζ] (s : ℕ)
  (𝓜 : BinGauss γ s Φ Unit) I (𝒞 : WittVectorData Φ η ψ ζ) (n g : ℕ), IsAdmissible g 𝓜 I → 0 < n → n + s ≤ a → ∃ D ≤ G g, ∀ b : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], G (g + b) < p → ∀ c : γ → WittVector p (PFC p), AevalCond_2 I c →
      InjectiveAlgeCond 𝓜 𝒞 p n c g → MvPolyTotalDegreeCond_25 𝓜 𝒞 p n c b D (G (g + b))
/-- 要求存在 𝒜 使 BddDegreeCond_2 (G g) 𝒜。 -/ def ModelPrimeCond : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : BinGauss γ s Φ Unit) (𝒞 : WittVectorData Φ η ψ ζ) (b D g : ℕ), CardBddDegreeCond g 𝓜 → 𝒞.CardAbs g → b + D ≤ g →
  ∃ 𝒜 : UniformlyEncardCond γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ), BddDegreeCond_2 (G g) 𝒜 ∧ (∀ I, AevalCondIsUnitCond 𝓜 I → 𝒜.CharZeroMvPolyCond_2 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n e : ℕ) (c : γ → WittVector p (PFC p)), MvPolyTotalDegreeCond_25 𝓜 𝒞 p n c b D e →
      SubfieldMvPolyCond 𝒜 p n e e c) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : η → Fˣ), IsPointAux 𝓜 c t ϑ v →
      let x : Fin s ⊕ η → F := Sum.elim t fun j => u j
      derivationAux_2 c x 𝒜.D ≠ 0 ∧ evalDerivation c x ϑ 𝒜.W = 0 ∧
        (∀ f i, evalDerivation c x ϑ (𝒜.z f i) / derivationAux_2 c x 𝒜.D = 𝒞.elimEvalEq 𝓜.inv v u f i) ∧
        ∀ f, evalDerivation c x ϑ (𝒜.β f) / derivationAux_2 c x 𝒜.D = 𝒞.mvPolyAux_81 b D v u f
/-- 规定条件 MvPolyAevalCond_2 (G g) (J / (Q + 1)) t。 -/ def ModelIsAdmissibleCond_2 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : BinGauss γ s Φ Unit) I (𝒞 : WittVectorData Φ η ψ ζ) (n g Q : ℕ), IsAdmissible g 𝓜 I → 𝒞.CardAbs g → 0 < s → 0 < n →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, AevalCond_2 I c → InjectiveAlgeCond 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F], n + s + finrank ℚ F ≤ a → ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) → AevalCond_2 I c →
    IsPointAux 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g * J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.evalE2 v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.evalE2 v u (f₁ w) i) ≤ 1) →
    J ≤ g * infinitePlaceMult_2 (𝒞.mvP4 v u) f₀ f₁ → MvPolyAevalCond_2 (G g) (J / (Q + 1)) t
/-- 规定条件 ModelIsAdmissibleCond_4 a G'。 -/ def WittVectorCond : Prop := ∀ a G G', MatIsSymmCases a G G' → PrimeCharPCond_68 a G → ModelIsAdmissibleCond_4 a G'
/-- 规定条件 ModelIsAdmissibleCond_6。 -/ def WittVectorCond_5 : Prop := ModelIsAdmissibleCond → ModelPrimeCond_2 → ModelIsAdmissibleCond_6
/-- 规定条件 ModelIsAdmissibleCond_7 a G'。 -/ def WittVectorCond_3 : Prop := ∀ a G G', MatIsSymmCases a G G' → ModelIsAdmissibleCond_4 a G → ModelIsAdmissibleCond_7 a G'
/-- 规定条件 ModelIsAdmissibleCond_5 G'。 -/ def WittVectorCond_4 : Prop := PrimeCharPCond_8 → ∀ a G G', MatIsSymmCases a G G' → ModelIdealCond G → ModelIsAdmissibleCond_5 G'
/-- 规定条件 ModelIsAdmissibleCond_3 a G'。 -/ def WittVectorCond_6 : Prop := ModelIsAdmissibleCond_6 → ∀ a G G', MatIsSymmCases a G G' → ModelIsAdmissibleCond_4 a G → ModelIsAdmissibleCond_7 a G →
  ModelIsAdmissibleCond_5 G → PrimeCharPCond_28 a G → ModelIsAdmissibleCond_3 a G'
/-- 规定条件 ModelIsAdmissibleCond_2 a G'。 -/ def WittVectorCond_2 : Prop := FinitePlaceCoreTheory.NumFieldInfinitePlaceCond_4 → ∀ a G G', MatIsSymmCases a G G' → ModelIsAdmissibleCond_3 a G → ModelPrimeCond G →
  (IdealMvPolyCond_23 a G fun _ => True) → ModelIsAdmissibleCond_2 a G'
end Arithmetic.V.SubIffFam
end
end

/- P.M43709 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam.WittVectorCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.WittTaylorExpansion
open Arithmetic.submoduleMatrix.Core (BinGauss)
open APF.ResGeo (PFC)
section General
variable {γ ι S S' : Type} [CommRing S] [CommRing S']
/-- 给出 φ.comp (derivationAux_2 c x) 的等价表达式。 -/ theorem derivationEq_2 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (derivationAux_2 c x) = derivationAux_2 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [derivationAux_2]
  · intro i; cases i <;> simp [derivationAux_2]
/-- 给出 φ (derivationAux_2 c x f) 的等价表达式。 -/ theorem wittVectorEqDerivation (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (derivationAux_2 c x f) = derivationAux_2 (φ ∘ c) (φ ∘ x) f := by
  rw [← derivationEq_2]; rfl
/-- 给出 φ (evalDerivation c x Θ a) 的等价表达式。 -/ theorem elimEq (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalDerivation c x Θ a) = evalDerivation (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalDerivation, Polynomial.hom_eval₂, derivationEq_2]
/-- 证明条件 AevalCond_2 I (φ ∘ c)。 -/ theorem mvPolyAeval_2 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : AevalCond_2 I c) : AevalCond_2 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]
/-- 证明条件 IsPointAux。 -/ theorem isPoint {Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : IsPointAux 𝓜 c T Θ v) :
    IsPointAux 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← wittVectorEqDerivation]; exact h1.map φ, by rw [← elimEq, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← wittVectorEqDerivation, ← elimEq, ← map_mul, h3 f]
/-- 证明左端属于 V f.totalDegree。 -/ theorem evalMemTotalDegree {R σ : Type} [CommRing R] (V : ℕ → Set R)
    (hmono : ∀ a b, a ≤ b → V a ⊆ V b) (hint : ∀ m : ℤ, (m : R) ∈ V 0)
    (haddAux : ∀ c x y, x ∈ V c → y ∈ V c → x + y ∈ V c)
    (hmul : ∀ c c' x y, x ∈ V c → y ∈ V c' → x * y ∈ V (c + c'))
    (z : σ → R) (hz : ∀ i, z i ∈ V 1) (f : MvPolynomial σ ℤ) :
    eval₂ (Int.castRingHom R) z f ∈ V f.totalDegree := by
  classical
  have honeA : (1 : R) ∈ V 0 := by simpa using hint 1
  have hpowA : ∀ (x : R) (e : ℕ), x ∈ V 1 → x ^ e ∈ V e := by
    intro x e hx
    induction e with
    | zero => simpa using honeA
    | succ e ih => rw [pow_succ]; exact hmul _ _ _ _ ih hx
  have hprodA : ∀ (d : σ →₀ ℕ) (t : Finset σ), ∏ i ∈ t, z i ^ d i ∈ V (∑ i ∈ t, d i) := by
    intro d t
    induction t using Finset.induction_on with
    | empty => simpa using honeA
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact hmul _ _ _ _ (hpowA _ _ (hz i)) ih
  rw [eval₂_eq]
  have hsum : ∀ t : Finset (σ →₀ ℕ), t ⊆ f.support →
      ∑ d ∈ t, (Int.castRingHom R) (f.coeff d) * ∏ i ∈ d.support, z i ^ d i ∈ V f.totalDegree := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hmono 0 _ (Nat.zero_le _) (by simpa using hint 0)
    | insert d t hd ih =>
      intro ht
      rw [Finset.sum_insert hd]
      refine haddAux _ _ _ ?_ (ih ((Finset.subset_insert _ _).trans ht))
      have h1 := hmul _ _ _ _ (hint (f.coeff d)) (hprodA d d.support)
      refine hmono _ _ ?_ (by simpa using h1)
      exact le_totalDegree (ht (Finset.mem_insert_self d t))
  exact hsum _ subset_rfl
end General
section IdxMat
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]
omit [CharP K p] in
/-- 证明各维特分量所需的子模条件。 -/ theorem gcongrAux {y : η → WittVector p S} {c c' : ℕ} {w : WittVector p S}
    (h : UniformlyEncardCond.OfEquivEquivCond p K n y c w) (hc : c ≤ c') : UniformlyEncardCond.OfEquivEquivCond p K n y c' w := by
  intro j hj
  refine UniformlyEncardCond.monotoneAux_3 p K n y ?_ (h j hj)
  have : (c : ℝ) ≤ c' := by exact_mod_cast hc
  gcongr
/-- 证明各维特分量所需的子模条件。 -/ theorem derivationAux_19 (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, UniformlyEncardCond.OfEquivEquivCond p K n y 1 (c i))
    (hx : ∀ i, UniformlyEncardCond.OfEquivEquivCond p K n y 1 (x i)) (f : MvPolynomial (γ ⊕ ι) ℤ) {d : ℕ}
    (hf : f.totalDegree ≤ d) : UniformlyEncardCond.OfEquivEquivCond p K n y d (derivationAux_2 c x f) := by
  obtain ⟨-, -, -, -, hint, hWittVector_18, hHmono_16, -⟩ := UniformlyEncardCond.monotoneWittVector p K n η S y
  have h := evalMemTotalDegree (fun e : ℕ => {w | UniformlyEncardCond.OfEquivEquivCond p K n y e w})
    (fun a b hab w hw => gcongrAux hw hab) (fun m => by simpa using hint m)
    (fun e a b ha hb => (hWittVector_18 e a b ha hb).1) (fun e e' a b ha hb => hHmono_16 e e' a b ha hb)
    (Sum.elim c x) (fun i => by cases i <;> simp [hc, hx]) f
  exact gcongrAux h hf
/-- 证明有限和满足 OfEquivEquivCond 条件。 -/ theorem sumMembership_25 (y : η → WittVector p S) {ι : Type} (t : Finset ι) (f : ι → WittVector p S) {c : ℕ}
    (h : ∀ i ∈ t, UniformlyEncardCond.OfEquivEquivCond p K n y c (f i)) : UniformlyEncardCond.OfEquivEquivCond p K n y c (∑ i ∈ t, f i) := by
  classical
  obtain ⟨-, -, -, -, hint, hWittVector_18, -⟩ := UniformlyEncardCond.monotoneWittVector p K n η S y
  induction t using Finset.induction_on with
  | empty => simpa using gcongrAux (c' := c) (by simpa using hint 0) (Nat.zero_le c)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hWittVector_18 c _ _ (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).1
/-- 证明各维特分量所需的子模条件。 -/ theorem castOnePowZero (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, UniformlyEncardCond.OfEquivEquivCond p K n y 1 (c i))
    (hx : ∀ i, UniformlyEncardCond.OfEquivEquivCond p K n y 1 (x i)) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {g : ℕ}
    (ha : NatDegreeBddDegreeCond g a) {Θ : WittVector p S} {e : ℕ} (hΘ : UniformlyEncardCond.OfEquivEquivCond p K n y e Θ) :
    UniformlyEncardCond.OfEquivEquivCond p K n y ((g + g * e : ℕ) : ℝ) (evalDerivation c x Θ a) := by
  obtain ⟨-, -, -, -, hint, -, hHmono_16, -⟩ := UniformlyEncardCond.monotoneWittVector p K n η S y
  have hpowA : ∀ k : ℕ, UniformlyEncardCond.OfEquivEquivCond p K n y ((e * k : ℕ) : ℝ) (Θ ^ k) := by
    intro k
    induction k with
    | zero =>
      have h := hint 1
      rw [Int.cast_one] at h
      rw [pow_zero, Nat.mul_zero, Nat.cast_zero]
      exact h
    | succ k ih =>
      have h := hHmono_16 _ _ _ _ ih hΘ
      rw [← Nat.mul_succ, ← pow_succ] at h
      exact h
  have h2 : evalDerivation c x Θ a = ∑ k ∈ Finset.range (a.natDegree + 1), derivationAux_2 c x (a.coeff k) * Θ ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  rw [h2]
  refine sumMembership_25 y _ _ fun k hk => ?_
  have hk' : k ≤ g := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans ha.1
  have h3 := hHmono_16 _ _ _ _ (derivationAux_19 y c x hc hx _ (ha.2 k).1) (hpowA k)
  refine gcongrAux h3 ?_
  exact Nat.add_le_add_left (by rw [Nat.mul_comm g e]; exact Nat.mul_le_mul_left e hk') g
omit [CharP K p] in
/-- 证明各维特分量所需的子模条件。 -/ theorem wittVectorTeichmuller_2 {y : η → WittVector p S} {c : ℕ} {w : WittVector p S}
    (h : UniformlyEncardCond.OfEquivEquivCond p K n y c w) : UniformlyEncardCond.OfEquivEquivCond p K n y c (WittVector.teichmuller p (w.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hpos]; exact Submodule.zero_mem _
omit [CharP K p] in
/-- 证明各维特分量所需的子模条件。 -/ theorem wittVectorAlgebraMap (y : η → WittVector p S) (w : WittVector p K) (c : ℕ) :
    UniformlyEncardCond.OfEquivEquivCond p K n y c (WittVector.map (algebraMap K S) w) := by
  intro j hj
  rw [WittVector.map_coeff]
  refine UniformlyEncardCond.monotoneAux_3 p K n y ?_ (UniformlyEncardCond.algebraMapMemSubmod_2 p K n y _)
  positivity
end IdxMat
section Reduction
variable {p : ℕ} {K : Type} [Field K] {n s : ℕ} {S : Type} [CommRing S] [Algebra K S]
/-- 用有限和定义 isReducedAux。 -/ def isReducedAux (K : Type) [Field K] (n : ℕ) {S : Type} [CommRing S] [Algebra K S] (T : Pt p (Fin s) S)
    (θ : S) (N : ℕ) (r : ℝ) : Set S :=
  {z | ∃ A : Fin N → psIdl K (fun _ : Fin s => n), (∀ j, A j ∈ smDep p _ K 1 r) ∧
    z = ∑ j, ev K _ T (A j) * θ ^ (j : ℕ)}
variable {T : Pt p (Fin s) S} {θ : S} {N : ℕ}
/-- 证明 (C k : psIdl K dep) ∈ smDep p dep K 1 r。 -/ theorem depMembership_5 [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (k : K) {r : ℝ} (hr : 0 ≤ r) :
    (C k : psIdl K dep) ∈ smDep p dep K 1 r := by
  classical
  refine depIffSupp.2 fun d hd => ?_
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · subst h
    simpa [idlEqP] using hr
  · exact absurd rfl hd
/-- 证明 z ∈ isReducedAux K n T θ N r'。 -/ theorem mulLeMulOfNonnegRightAbsNonneg [Fact p.Prime] {r r' : ℝ} (h : r ≤ r') {z : S} (hz : z ∈ isReducedAux K n T θ N r) :
    z ∈ isReducedAux K n T θ N r' := by
  obtain ⟨A, hA, rfl⟩ := hz
  exact ⟨A, fun j => depIffSupp.2 fun d hd => (depIffSupp.1 (hA j) d hd).trans h, rfl⟩
/-- 证明 (0 : S) ∈ isReducedAux K n T θ N r。 -/ theorem isReducedMembership (r : ℝ) : (0 : S) ∈ isReducedAux K n T θ N r :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩
/-- 证明 z + z' ∈ isReducedAux K n T θ N r。 -/ theorem addMemIsReduced {r : ℝ} {z z' : S} (hz : z ∈ isReducedAux K n T θ N r)
    (hz' : z' ∈ isReducedAux K n T θ N r) :
    z + z' ∈ isReducedAux K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  obtain ⟨A', hA', rfl⟩ := hz'
  refine ⟨A + A', fun j => Submodule.add_mem _ (hA j) (hA' j), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]
/-- 证明 k • z ∈ isReducedAux K n T θ N r。 -/ theorem isReducedMembership_2 {r : ℝ} (k : K) {z : S} (hz : z ∈ isReducedAux K n T θ N r) :
    k • z ∈ isReducedAux K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨k • A, fun j => Submodule.smul_mem _ k (hA j), ?_⟩
  simp [Finset.smul_sum]
/-- 归纳得左端属于 isReducedAux K n T θ N r。 -/ theorem sumMemIsReduced {r : ℝ} {ι : Type} (t : Finset ι) (f : ι → S)
    (h : ∀ i ∈ t, f i ∈ isReducedAux K n T θ N r) :
    ∑ i ∈ t, f i ∈ isReducedAux K n T θ N r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isReducedMembership r
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact addMemIsReduced (h i (Finset.mem_insert_self i t)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 证明左端属于 isReducedAux K n T θ N (d + r)。 -/ theorem mulMemIsReduced [Fact p.Prime] {r d : ℝ} {Q : psIdl K (fun _ : Fin s => n)} (hQ : Q ∈ smDep p _ K 1 d) {z : S}
    (hz : z ∈ isReducedAux K n T θ N r) :
    ev K _ T Q * z ∈ isReducedAux K n T θ N (d + r) := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨fun j => Q * A j, fun j => mulDep hQ (hA j), ?_⟩
  simp [Finset.mul_sum, mul_assoc]
/-- 证明 θ ^ j ∈ isReducedAux K n T θ N 0。 -/ theorem powMemIsReduced_2 [Fact p.Prime] {j : ℕ} (hj : j < N) :
    θ ^ j ∈ isReducedAux K n T θ N 0 := by
  classical
  refine ⟨fun i => if i = ⟨j, hj⟩ then 1 else 0, fun i => ?_, ?_⟩
  · by_cases hi : i = ⟨j, hj⟩
    · simpa [hi] using depMembership_5 (p := p) (dep := fun _ : Fin s => n) (1 : K) le_rfl
    · simp only [hi, ↓reduceIte]; exact Submodule.zero_mem _
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp
/-- 归纳得 θ ^ e ∈ isReducedAux K n T θ N (e * w)。 -/ theorem powMemIsReduced [Fact p.Prime] {w : ℝ} (hw : 0 ≤ w) (ω : Fin N → psIdl K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ smDep p _ K 1 w) (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ)) (e : ℕ) :
    θ ^ e ∈ isReducedAux K n T θ N (e * w) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    by_cases he : e < N
    · exact mulLeMulOfNonnegRightAbsNonneg (by positivity) (powMemIsReduced_2 he)
    obtain ⟨m, rfl⟩ : ∃ m, e = N + m := ⟨e - N, by omega⟩
    rw [pow_add, hθ, neg_mul, Finset.sum_mul]
    have hneg : ∀ z : S, z ∈ isReducedAux K n T θ N ((N + m : ℕ) * w) →
        -z ∈ isReducedAux K n T θ N ((N + m : ℕ) * w) := fun z hz => by
      simpa using isReducedMembership_2 (-1 : K) hz
    refine hneg _ (sumMemIsReduced _ _ fun k _ => ?_)
    rw [mul_assoc, ← pow_add]
    have h1 := mulMemIsReduced (hω k) (ih (k + m) (by omega))
    refine mulLeMulOfNonnegRightAbsNonneg ?_ h1
    have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    push_cast
    nlinarith
/-- 证明 z ∈ isReducedAux K n T θ N ((g + 1) * r)。 -/ theorem zMemIsReduced [Fact p.Prime] {g : ℕ} (ω : Fin N → psIdl K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ smDep p _ K 1 (g * ((p : ℝ) / p ^ n)))
    (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ)) {r : ℝ} {z : S}
    (hz : z ∈ UniformlyEncardCond.submodAux_17 p K n (fun o : Option (Fin s) => o.elim (WittVector.teichmuller p θ) T) r) :
    z ∈ isReducedAux K n T θ N ((g + 1) * r) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hz
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum]
  refine sumMemIsReduced _ _ fun a ha => ?_
  have hdegAux : idlEqP p 1 a ≤ r := (depIffSupp.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
  refine isReducedMembership_2 _ ?_
  rcases UniformlyEncardCond.elimEq_13 p K n T θ a with h | ⟨m, b, h, hd⟩
  · rw [h]; exact isReducedMembership _
  have hb : 0 ≤ idlEqP p 1 b := degNonneg (fun _ => zero_le_one) b
  have hmqAux : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq
  have hmonAux : monomial b (1 : K) ∈ smDep p (fun _ : Fin s => n) K 1 (idlEqP p 1 b) := depIffSupp.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  rw [h, mul_comm (θ ^ m)]
  have h1 := mulMemIsReduced hmonAux (powMemIsReduced (mul_nonneg (Nat.cast_nonneg g) hq) ω hω hθ m)
  refine mulLeMulOfNonnegRightAbsNonneg ?_ h1
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have e1 : (m : ℝ) * (g * ((p : ℝ) / p ^ n)) = g * (m * ((p : ℝ) / p ^ n)) := by ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left (show (m : ℝ) * ((p : ℝ) / p ^ n) ≤ r by linarith) hg]
end Reduction
end Arithmetic.V.SubIffFam.WittVectorCond
end
end

/- P.M20335 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam.IsUnitIffExistsInvProdToListTheory
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.WittTaylorExpansion Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open APF.ResGeo (PFC)
section General
variable {γ ι S S' : Type} [CommRing S] [CommRing S']
/-- 给出 φ.comp (derivationAux_2 c x) 的等价表达式。 -/ theorem derivationEq_2 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (derivationAux_2 c x) = derivationAux_2 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [derivationAux_2]
  · intro i; cases i <;> simp [derivationAux_2]
/-- 给出 φ (derivationAux_2 c x f) 的等价表达式。 -/ theorem wittVectorEqDerivation (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (derivationAux_2 c x f) = derivationAux_2 (φ ∘ c) (φ ∘ x) f := by
  rw [← derivationEq_2]; rfl
/-- 给出 φ (evalDerivation c x Θ a) 的等价表达式。 -/ theorem elimEq (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalDerivation c x Θ a) = evalDerivation (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalDerivation, Polynomial.hom_eval₂, derivationEq_2]
/-- 证明条件 AevalCond_2 I (φ ∘ c)。 -/ theorem mvPolyAeval_2 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : AevalCond_2 I c) : AevalCond_2 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]
/-- 证明条件 IsPointAux。 -/ theorem isPoint {Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : IsPointAux 𝓜 c T Θ v) :
    IsPointAux 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← wittVectorEqDerivation]; exact h1.map φ, by rw [← elimEq, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← wittVectorEqDerivation, ← elimEq, ← map_mul, h3 f]
end General
section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
/-- 给出 WittVector.verschiebung^[j] z * u 的等价表达式。 -/ theorem wittVectorEq_11 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm
/-- 给出 (WittVector.frobenius^[j] u).coeff 0 的等价表达式。 -/ theorem wittVectorEqCoeff_6 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]
/-- 证明 e = 0。 -/ theorem eEqZero [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, wittVectorEq_11]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, wittVectorEqCoeff_6, WittVector.shift_coeff,
            (add_zero), ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)
/-- 证明 b = a。 -/ theorem bEqA [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (eEqZero hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu
/-- 证明 x 可逆。 -/ theorem isUnitAux_8 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩
/-- 证明条件 rowAux n a b。 -/ theorem truncatedWittVectorCoeff {n : ℕ} {a b : WittVector p R}
    (h : WittVector.truncate n a = WittVector.truncate n b) : rowAux n a b := by
  intro j hj
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
/-- 给出 WittVector.truncate n a 的等价表达式。 -/ theorem wittVectorEq_29 {n : ℕ} {a b : WittVector p R} (h : rowAux n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]
end Witt
section Factors
variable {k : Type} [Field k] {s : ℕ}
/-- 用多元多项式定义 polynomialMvPoly_26。 -/ def polynomialMvPoly_26 (q : Polynomial (MvPolynomial (Fin s) k)) :
    List (Polynomial (MvPolynomial (Fin s) k)) :=
  (UniqueFactorizationMonoid.factors q).toList
/-- 用系数定义 polynomialMvPoly_32。 -/ def polynomialMvPoly_32 (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (polynomialMvPoly_26 q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  (polynomialMvPoly_26 q).get i * Polynomial.C (Ring.inverse ((polynomialMvPoly_26 q).get i).leadingCoeff)
/-- 用有限积定义 polynomialMvPoly_7。 -/ def polynomialMvPoly_7 (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (polynomialMvPoly_26 q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  ∏ j ∈ Finset.univ.erase i, polynomialMvPoly_32 q j
variable {q : Polynomial (MvPolynomial (Fin s) k)}
/-- 证明 (polynomialMvPoly_26 q).get i ∣ q。 -/ theorem getDvdQ (i : Fin (polynomialMvPoly_26 q).length) : (polynomialMvPoly_26 q).get i ∣ q :=
  UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toList.mp (List.get_mem _ _))
/-- 证明不可约性。 -/ theorem irreducibleGet (i : Fin (polynomialMvPoly_26 q).length) :
    Irreducible ((polynomialMvPoly_26 q).get i) :=
  UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.mp (List.get_mem _ _))
/-- 证明可逆性。 -/ theorem isUnitGet (hq : q.Monic) (i : Fin (polynomialMvPoly_26 q).length) :
    IsUnit ((polynomialMvPoly_26 q).get i).leadingCoeff := by
  obtain ⟨r, hr⟩ := getDvdQ i
  have h := congrArg Polynomial.leadingCoeff hr
  rw [Polynomial.leadingCoeff_mul, hq.leadingCoeff] at h
  exact isUnit_iff_exists_inv.mpr ⟨_, h.symm⟩
/-- 证明可逆性。 -/ theorem isUnitPoly (hq : q.Monic) (i : Fin (polynomialMvPoly_26 q).length) :
    IsUnit (Polynomial.C (Ring.inverse ((polynomialMvPoly_26 q).get i).leadingCoeff)) :=
  Polynomial.isUnit_C.mpr (Ring.inverse_unit (isUnitGet hq i).unit ▸
    (isUnitGet hq i).unit⁻¹.isUnit)
/-- 证明首项系数为一。 -/ theorem monicAux_5 (hq : q.Monic) (i : Fin (polynomialMvPoly_26 q).length) :
    (polynomialMvPoly_32 q i).Monic := by
  have hu := isUnitGet hq i
  unfold polynomialMvPoly_32 Polynomial.Monic
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Ring.mul_inverse_cancel _ hu]
/-- 证明 (polynomialMvPoly_32 q i) 不可约。 -/ theorem irreducibleAux_5 (hq : q.Monic) (i : Fin (polynomialMvPoly_26 q).length) :
    Irreducible (polynomialMvPoly_32 q i) :=
  (associated_mul_unit_right ((polynomialMvPoly_26 q).get i) _ (isUnitPoly hq i)).irreducible_iff.mp
    (irreducibleGet i)
/-- 证明 ∏ i, polynomialMvPoly_32 q i = q。 -/ theorem prodEqQ (hq : q.Monic) : ∏ i, polynomialMvPoly_32 q i = q := by
  refine Polynomial.eq_of_monic_of_associated
    (Polynomial.monic_prod_of_monic _ _ fun i _ => monicAux_5 hq i) hq ?_
  have h1 : Associated (∏ i, polynomialMvPoly_32 q i) (∏ i, (polynomialMvPoly_26 q).get i) :=
    Associated.prod _ _ _ fun i _ => associated_mul_unit_left _ _ (isUnitPoly hq i)
  have h2 : ∏ i, (polynomialMvPoly_26 q).get i = (UniqueFactorizationMonoid.factors q).prod := by
    rw [← List.prod_ofFn, List.ofFn_get, polynomialMvPoly_26, Multiset.prod_toList]
  rw [h2] at h1
  exact h1.trans (UniqueFactorizationMonoid.factors_prod hq.ne_zero)
/-- 化简左端为 q。 -/ theorem mulEqQ (hq : q.Monic) (i : Fin (polynomialMvPoly_26 q).length) :
    polynomialMvPoly_32 q i * polynomialMvPoly_7 q i = q := by
  rw [polynomialMvPoly_7, Finset.mul_prod_erase _ _ (Finset.mem_univ i), prodEqQ hq]
end Factors
section Degrees
variable {k : Type} [Field k]
/-- 证明 (aeval g f).totalDegree ≤ f.totalDegree。 -/ theorem polynomialLeNatDegree {R σ τ : Type} [CommRing R] [Algebra R k]
    (g : σ → MvPolynomial τ k) (hg : ∀ i, (g i).totalDegree ≤ 1) (f : MvPolynomial σ R) :
    (aeval g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (g i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hg i))
    _ ≤ f.totalDegree := le_totalDegree hd
/-- 以 f.totalDegree 作为左端的上界。 -/ theorem mvPolyLeTotalDegree_2 {γ σ : Type} (e : γ → k) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    (derivationAux_2 (fun g => C (e g)) (X : σ → MvPolynomial σ k) f).totalDegree ≤ f.totalDegree := by
  have h : derivationAux_2 (fun g => C (e g)) (X : σ → MvPolynomial σ k) f =
      aeval (Sum.elim (fun g => C (e g)) X) f := by
    simp only [derivationAux_2, aeval_def, coe_eval₂Hom]
    exact congrArg (fun φ => eval₂ φ _ f) (algebraMap_int_eq _).symm
  rw [h]
  exact polynomialLeNatDegree _ (fun i => by cases i <;> simp [totalDegree_C, totalDegree_X]) f
/-- 以 2 * g 作为总次数的上界。 -/ theorem optionEquivLeftLeAdd {s : ℕ} (q : Polynomial (MvPolynomial (Fin s) k)) (g : ℕ)
    (h1 : q.natDegree ≤ g) (h2 : ∀ i, (q.coeff i).totalDegree ≤ g) :
    ((optionEquivLeft k (Fin s)).symm q).totalDegree ≤ 2 * g := by
  rw [optionEquivLeft_symm_apply]
  conv_lhs => rw [q.as_sum_support]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalTower_C,
    Polynomial.aevalTower_X]
  refine (totalDegree_mul _ _).trans ?_
  have h3 := totalDegree_rename_le (R := k) Option.some (q.coeff i)
  have h4 := totalDegree_pow (X none : MvPolynomial (Option (Fin s)) k) i
  rw [totalDegree_X, mul_one] at h4
  have h5 : i ≤ g := (Polynomial.le_natDegree_of_mem_supp i hi).trans h1
  have := h2 i
  omega
/-- 给出代入值的等价表达式。 -/ theorem aevalEq_87 {R σ : Type} [CommRing R] [Algebra k R] (y : Option σ → R)
    (P : Polynomial (MvPolynomial σ k)) :
    aeval y ((optionEquivLeft k σ).symm P) =
      (P.map (aeval (y ∘ some) : MvPolynomial σ k →ₐ[k] R).toRingHom).eval (y none) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, Polynomial.map_add, Polynomial.eval_add]
  | monomial i x =>
    rw [optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aevalTower_C, Polynomial.aevalTower_X, map_mul, map_pow, aeval_rename,
      aeval_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rfl
end Degrees
/-- 证明 (f.map ι) 不可约。 -/ theorem irreducibleAux_2 {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (ι : A →+* B) (ρ : B →+* A) (hρ : ρ.comp ι = RingHom.id A) {f : Polynomial A}
    (hm : f.Monic) (hf : Irreducible f) : Irreducible (f.map ι) := by
  have hm' : (f.map ι).Monic := hm.map ι
  have hback : ∀ q : Polynomial A, (q.map ι).map ρ = q := fun q => by
    rw [Polynomial.map_map, hρ, Polynomial.map_id]
  have key : ∀ x : Polynomial B, IsUnit x.leadingCoeff → IsUnit (x.map ρ) → IsUnit x := by
    intro x hx hxu
    have hNeA : ρ x.leadingCoeff ≠ 0 := (hx.map ρ).ne_zero
    have hd : (x.map ρ).natDegree = x.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero ρ hNeA
    have h0 : x.natDegree = 0 := hd ▸ Polynomial.natDegree_eq_zero_of_isUnit hxu
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    rw [Polynomial.leadingCoeff, h0] at hx
    exact Polynomial.isUnit_C.mpr hx
  refine ⟨fun hu => hf.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map (Polynomial.mapRingHom ρ)
    rwa [Polynomial.coe_mapRingHom, hback] at this
  · have hab' : f = a.map ρ * b.map ρ := by rw [← Polynomial.map_mul, ← hab, hback]
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hm'.leadingCoeff]
    rcases hf.isUnit_or_isUnit hab' with h | h
    · exact Or.inl (key a (isUnit_iff_exists_inv.mpr ⟨_, hlead⟩) h)
    · exact Or.inr (key b (isUnit_iff_exists_inv'.mpr ⟨_, hlead⟩) h)
section ExpSr
variable (k : Type) [Field k] (s n : ℕ)
/-- 由 psIdl 构造 ArithCarrier_8。 -/ abbrev ArithCarrier_8 : Type := psIdl k fun _ : Fin s => n
/-- 取值为 FractionRing (ArithCarrier_8 k s n)。 -/ abbrev FractionRingCarrier : Type := FractionRing (ArithCarrier_8 k s n)
/-- 取值为 ⟨(l, 0), hn⟩。 -/ def elimInr_2 (hn : 0 < n) (l : Fin s) : inrE fun _ : Fin s => n := ⟨(l, 0), hn⟩
/-- 取值为 rename (elimInr_2 s n hn)。 -/ def depthAux_2 (hn : 0 < n) : MvPolynomial (Fin s) k →ₐ[k] ArithCarrier_8 k s n :=
  rename (elimInr_2 s n hn)
/-- 用代入值定义 mvPolyAux_445。 -/ def mvPolyAux_445 : ArithCarrier_8 k s n →ₐ[k] MvPolynomial (Fin s) k :=
  aeval fun v : inrE (fun _ : Fin s => n) => if v.1.2 = 0 then X v.1.1 else 0
/-- 化简左端为 RingHom.id _。 -/ theorem mvPolyEqRingHom (hn : 0 < n) :
    (mvPolyAux_445 k s n).toRingHom.comp (depthAux_2 k s n hn).toRingHom =
      RingHom.id _ := by
  have h : (mvPolyAux_445 k s n).comp (depthAux_2 k s n hn) = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun l => by
      rw [AlgHom.comp_apply, depthAux_2, rename_X, mvPolyAux_445, aeval_X]
      simp [elimInr_2]
  exact RingHom.ext fun x => AlgHom.congr_fun h x
/-- 证明 (depthAux_2 k s n hn) 单射。 -/ theorem injectiveDepth (hn : 0 < n) : Function.Injective (depthAux_2 k s n hn) :=
  rename_injective _ fun l l' h => by
    simpa [elimInr_2] using congrArg (fun v : inrE (fun _ : Fin s => n) => v.1.1) h
/-- 用结构映射定义 mvPolyAux_219。 -/ def mvPolyAux_219 (hn : 0 < n) : MvPolynomial (Fin s) k →+* FractionRingCarrier k s n :=
  (algebraMap (ArithCarrier_8 k s n) (FractionRingCarrier k s n)).comp (depthAux_2 k s n hn).toRingHom
/-- 由 polynomialMvPoly_32 构造 polynomialAux_17。 -/ def polynomialAux_17 (q : Polynomial (MvPolynomial (Fin s) k)) (hn : 0 < n)
    (i : Fin (polynomialMvPoly_26 q).length) : Polynomial (FractionRingCarrier k s n) :=
  (polynomialMvPoly_32 q i).map (mvPolyAux_219 k s n hn)
/-- 证明不可约性。 -/ theorem irreduciblePoly {q : Polynomial (MvPolynomial (Fin s) k)} (hq : q.Monic)
    (hn : 0 < n) (i : Fin (polynomialMvPoly_26 q).length) : Irreducible (polynomialAux_17 k s n q hn i) := by
  rw [polynomialAux_17, mvPolyAux_219, ← Polynomial.map_map]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
    ((monicAux_5 hq i).map _)).mp
    (irreducibleAux_2 _ _ (mvPolyEqRingHom k s n hn) (monicAux_5 hq i)
      (irreducibleAux_5 hq i))
end ExpSr
section PrimeCharPCond_18
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ Unit)
  (c : γ → WittVector p (PFC p))
/-- 用系数定义 mvPolySubfield_3。 -/ def mvPolySubfield_3 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) (PFC p) :=
  derivationAux_2 (fun g => C ((c g).coeff 0)) X
/-- 用多元多项式定义 mvPolySubfield_2。 -/ def mvPolySubfield_2 : MvPolynomial (Fin s) (PFC p) := mvPolySubfield_3 (s := s) c 𝓜.dl
/-- 取值为 𝓜.W.map (mvPolySubfield_3 c)。 -/ def polynomialMvPoly_12 : Polynomial (MvPolynomial (Fin s) (PFC p)) := 𝓜.W.map (mvPolySubfield_3 c)
/-- 证明首项系数为一。 -/ theorem monicAux_6 : (polynomialMvPoly_12 𝓜 c).Monic := 𝓜.monic.1.map _
/-- 逐点证明含系数的等式。 -/ theorem mvPEqMap3 {S : Type} [CommRing S] [Algebra (PFC p) S]
    (ψ : MvPolynomial (Fin s) (PFC p) →ₐ[PFC p] S) :
    (ψ : MvPolynomial (Fin s) (PFC p) →+* S) ∘ (fun g => C ((c g).coeff 0)) =
      fun g => algebraMap (PFC p) S ((c g).coeff 0) := by
  funext g
  simp only [Function.comp_apply, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
/-- 化简左端为 ψ (mvPolySubfield_3 c f)。 -/ theorem derivationEq_44 {S : Type} [CommRing S] [Algebra (PFC p) S]
    (ψ : MvPolynomial (Fin s) (PFC p) →ₐ[PFC p] S) (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    derivationAux_2 (fun g => algebraMap (PFC p) S ((c g).coeff 0)) (fun l => ψ (X l)) f =
      ψ (mvPolySubfield_3 c f) := by
  have h := wittVectorEqDerivation (ψ : MvPolynomial (Fin s) (PFC p) →+* S) (fun g => C ((c g).coeff 0)) X f
  rw [mvPEqMap3] at h
  rw [mvPolySubfield_3]
  exact h.symm
/-- 给出 evalDerivation 的计算公式。 -/ theorem algebraMapEqMvPoly_2 {S : Type} [CommRing S] [Algebra (PFC p) S]
    (ψ : MvPolynomial (Fin s) (PFC p) →ₐ[PFC p] S) (θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalDerivation (fun g => algebraMap (PFC p) S ((c g).coeff 0)) (fun l => ψ (X l)) θ a =
      ((a.map (mvPolySubfield_3 c)).map (ψ : MvPolynomial (Fin s) (PFC p) →+* S)).eval θ := by
  rw [Polynomial.map_map, Polynomial.eval_map, evalDerivation, mvPolySubfield_3, derivationEq_2, mvPEqMap3]
  rfl
/-- 用维特向量定义 wittVector_42。 -/ abbrev wittVector_42 (S : Type) [CommRing S] [Algebra (PFC p) S] : γ → WittVector p S :=
  fun g => WittVector.map (algebraMap (PFC p) S) (c g)
/-- 给出 constantCoeff 的计算公式。 -/ theorem wittVectorEqAlgebraMap (S : Type) [CommRing S] [Algebra (PFC p) S] :
    WittVector.constantCoeff ∘ wittVector_42 c S = fun g => algebraMap (PFC p) S ((c g).coeff 0) := by
  funext g; simp [WittVector.map_coeff]
/-- 用代入值定义 levelMapImpl。 -/ def levelMapImpl {S : Type} [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S) :
    MvPolynomial (Fin s) (PFC p) →ₐ[PFC p] S :=
  aeval fun l => (T l).coeff 0
/-- 化简左端为 levelMapImpl T (mvPolySubfield_3 c f)。 -/ theorem derivationEqEval {S : Type} [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (derivationAux_2 (wittVector_42 c S) T f).coeff 0 = levelMapImpl T (mvPolySubfield_3 c f) := by
  have h := wittVectorEqDerivation WittVector.constantCoeff (wittVector_42 c S) T f
  rw [wittVectorEqAlgebraMap] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => levelMapImpl T (X l) := by
    funext l; simp [levelMapImpl]
  rw [← WittVector.constantCoeff_apply, h, hx, derivationEq_44]
/-- 给出系数的等价表达式。 -/ theorem wittVectorEqLevelMap {S : Type} [CommRing S] [Algebra (PFC p) S]
    (T : Pt p (Fin s) S) (θ : WittVector p S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    (evalDerivation (wittVector_42 c S) T θ a).coeff 0 =
      ((a.map (mvPolySubfield_3 c)).map (levelMapImpl T : MvPolynomial (Fin s) (PFC p) →+* S)).eval
        (θ.coeff 0) := by
  have h := elimEq WittVector.constantCoeff (wittVector_42 c S) T θ a
  rw [wittVectorEqAlgebraMap] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => levelMapImpl T (X l) := by
    funext l; simp [levelMapImpl]
  rw [← WittVector.constantCoeff_apply, h, hx, algebraMapEqMvPoly_2, WittVector.constantCoeff_apply]
variable {c}
/-- 选取 Θ 等，使所列约束同时成立。 -/ theorem coeffEq_26 {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) {F : Type} [Field F] [Algebra (PFC p) F] (T : Pt p (Fin s) F) (r : F)
    (hd : levelMapImpl T (mvPolySubfield_2 𝓜 c) ≠ 0)
    (hr : ((polynomialMvPoly_12 𝓜 c).map (levelMapImpl T : MvPolynomial (Fin s) (PFC p) →+* F)).eval r = 0) :
    ∃ (Θ : WittVector p F) (v : Pt p Φ F), Θ.coeff 0 = r ∧ IsPointWittVectorCond 𝓜 p c T Θ v := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (PFC p) F).injective p
  have hsatAux : AevalCond_2 I (fun g => algebraMap (PFC p) F ((c g).coeff 0)) :=
    mvPolyAeval_2 ((algebraMap (PFC p) F).comp WittVector.constantCoeff) hc
  have hValueNeZero_26 : IsUnit (derivationAux_2 (fun g => algebraMap (PFC p) F ((c g).coeff 0))
      (fun l => levelMapImpl T (X l)) 𝓜.dl) := by
    rw [derivationEq_44]; exact hd.isUnit
  have hPolyGtMap : evalDerivation (fun g => algebraMap (PFC p) F ((c g).coeff 0)) (fun l => levelMapImpl T (X l)) r
      𝓜.W = 0 := by
    rw [algebraMapEqMvPoly_2]; exact hr
  have hderAux := (hM F _ _ r (fun f => ↑hValueNeZero_26.unit⁻¹ * evalDerivation (fun g => algebraMap (PFC p) F
    ((c g).coeff 0)) (fun l => levelMapImpl T (X l)) r (𝓜.el f)) hsatAux hValueNeZero_26 hPolyGtMap
    (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
  rw [algebraMapEqMvPoly_2] at hderAux
  obtain ⟨Θ, hΘ, hFrame4⟩ := PolyMonicCond_2.natDegreeAux p F 1 (𝓜.W.map (derivationAux_2 (wittVector_42 c F) T))
    (WittVector.teichmuller p r) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      change (evalDerivation (wittVector_42 c F) T _ 𝓜.W).coeff 0 = 0
      rw [wittVectorEqLevelMap, WittVector.teichmuller_coeff_zero]
      exact hr)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit ((evalDerivation (wittVector_42 c F) T _ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [wittVectorEqLevelMap, WittVector.teichmuller_coeff_zero]
      exact hderAux)
  have hdl : IsUnit (derivationAux_2 (wittVector_42 c F) T 𝓜.dl) :=
    isUnitAux_8 (by rw [derivationEqEval]; exact hd.isUnit)
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalDerivation (wittVector_42 c F) T Θ (𝓜.el f),
    (hFrame4 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
/-- 根据输入逐点分情况定义 wittVectorCoeff_2。 -/ def wittVectorCoeff_2 {F : Type} [CommRing F] (n : ℕ) (T : Pt p (Fin s) F) : Pt p (Fin s) F :=
  fun l => WittVector.mk p fun j => if j < n then (T l).coeff j else 0
/-- 选取满足所列约束的 carrierA。 -/ theorem pderivEqAeval {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) {n : ℕ} (hn : 0 < n) {F : Type} [Field F] [Algebra (PFC p) F]
    {T : Pt p (Fin s) F} {Θ : WittVector p F} {v : Pt p Φ F} (h : IsPointWittVectorCond 𝓜 p c T Θ v) :
    ∃ (carrierA : WittVector p F) (v' : Pt p Φ F), IsPointWittVectorCond 𝓜 p c (wittVectorCoeff_2 n T) carrierA v' ∧
      carrierA.coeff 0 = Θ.coeff 0 ∧ ∀ f, rowAux n (v' f) (v f) := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (PFC p) F).injective p
  obtain ⟨hdl, hW, hOneEq_13⟩ := h
  let tr : WittVector p F →+* TruncatedWittVector p n F := WittVector.truncate n
  have hT : tr ∘ wittVectorCoeff_2 n T = tr ∘ T := funext fun l =>
    wittVectorEq_29 fun j hj => by simp [wittVectorCoeff_2, hj]
  have hsatAux : AevalCond_2 I (wittVector_42 c F) :=
    mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) F)) hc
  have oneLeExpExp : ∀ θ a, tr (evalDerivation (wittVector_42 c F) (wittVectorCoeff_2 n T) θ a) =
      tr (evalDerivation (wittVector_42 c F) T θ a) := fun θ a => by
    rw [elimEq, elimEq, hT]
  have hat : ∀ f, tr (derivationAux_2 (wittVector_42 c F) (wittVectorCoeff_2 n T) f) =
      tr (derivationAux_2 (wittVector_42 c F) T f) := fun f => by
    rw [wittVectorEqDerivation, wittVectorEqDerivation, hT]
  have h0 : ∀ {a b : WittVector p F}, tr a = tr b → a.coeff 0 = b.coeff 0 := fun h =>
    truncatedWittVectorCoeff h 0 hn
  have hderAux := (hM _ (wittVector_42 c F) T Θ v hsatAux hdl hW hOneEq_13).1
  obtain ⟨carrierA, hCarrierBd, hSubmonoidEqMapZero⟩ := PolyMonicCond_2.natDegreeAux p F n
    (𝓜.W.map (derivationAux_2 (wittVector_42 c F) (wittVectorCoeff_2 n T))) Θ hn
    (by
      rw [Polynomial.eval_map]
      apply truncatedWittVectorCoeff
      change tr (evalDerivation (wittVector_42 c F) (wittVectorCoeff_2 n T) Θ 𝓜.W) = tr 0
      rw [oneLeExpExp, hW])
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit
        ((evalDerivation (wittVector_42 c F) (wittVectorCoeff_2 n T) Θ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [h0 (oneLeExpExp Θ _)]
      exact hderAux.map WittVector.constantCoeff)
  have hDualEq : IsUnit (derivationAux_2 (wittVector_42 c F) (wittVectorCoeff_2 n T) 𝓜.dl) :=
    isUnitAux_8 (by rw [h0 (hat _)]; exact hdl.map WittVector.constantCoeff)
  have hCarrierEq : tr carrierA = tr Θ := wittVectorEq_29 hSubmonoidEqMapZero
  refine ⟨carrierA, fun f => ↑hDualEq.unit⁻¹ * evalDerivation (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierA (𝓜.el f),
    ⟨hDualEq, by rw [Polynomial.eval_map] at hCarrierBd; exact hCarrierBd,
      fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩, hSubmonoidEqMapZero 0 hn, fun f => ?_⟩
  apply truncatedWittVectorCoeff
  apply (hdl.map tr).mul_left_cancel
  have e1 : derivationAux_2 (wittVector_42 c F) (wittVectorCoeff_2 n T) 𝓜.dl * (↑hDualEq.unit⁻¹ *
      evalDerivation (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierA (𝓜.el f)) =
        evalDerivation (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierA (𝓜.el f) := by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have e2 : tr (evalDerivation (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierA (𝓜.el f)) =
      tr (evalDerivation (wittVector_42 c F) T Θ (𝓜.el f)) := by
    rw [elimEq, elimEq, hT, hCarrierEq]
  calc tr (derivationAux_2 (wittVector_42 c F) T 𝓜.dl) * tr (↑hDualEq.unit⁻¹ *
        evalDerivation (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierA (𝓜.el f)) =
        tr (derivationAux_2 (wittVector_42 c F) (wittVectorCoeff_2 n T) 𝓜.dl * (↑hDualEq.unit⁻¹ *
          evalDerivation (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierA (𝓜.el f))) := by rw [← hat, ← map_mul]
    _ = tr (evalDerivation (wittVector_42 c F) T Θ (𝓜.el f)) := (congrArg tr e1).trans e2
    _ = tr (derivationAux_2 (wittVector_42 c F) T 𝓜.dl) * tr (v f) := by rw [← map_mul, hOneEq_13 f]
end PrimeCharPCond_18
end Arithmetic.V.SubIffFam.IsUnitIffExistsInvProdToListTheory
end
end

/- P.M74112 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.WittTaylorExpansion Arithmetic.V.SubIffFam.IsUnitIffExistsInvProdToListTheory
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open APF.ResGeo (PFC)
section IsUnitIffExistsInvProdToListTheory
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ Unit)
  (c : γ → WittVector p (PFC p)) (n : ℕ) (hn : 0 < n)
/-- 证明条件 Fact。 -/ private theorem irreduciblePoly_2 (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    Fact (Irreducible (polynomialAux_17 (PFC p) s n (polynomialMvPoly_12 𝓜 c) hn i)) :=
  ⟨irreduciblePoly (PFC p) s n (monicAux_6 𝓜 c) hn i⟩
/-- 用添根扩张定义 AdjoinRootPolyCarrier。 -/ private abbrev AdjoinRootPolyCarrier (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) : Type :=
  AdjoinRoot (polynomialAux_17 (PFC p) s n (polynomialMvPoly_12 𝓜 c) hn i)
/-- 用添根扩张定义 subfieldAux_82。 -/ private def subfieldAux_82 (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    ArithCarrier_8 (PFC p) s n →ₐ[PFC p] AdjoinRootPolyCarrier 𝓜 c n hn i :=
  ((Algebra.ofId (FractionRingCarrier (PFC p) s n) (AdjoinRootPolyCarrier 𝓜 c n hn i)).restrictScalars (PFC p)).comp
    (IsScalarTower.toAlgHom (PFC p) (ArithCarrier_8 (PFC p) s n) (FractionRingCarrier (PFC p) s n))
/-- 根据输入逐点分情况定义 wittVectorSubfield_7。 -/ private def wittVectorSubfield_7 (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    Pt p (Fin s) (AdjoinRootPolyCarrier 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then subfieldAux_82 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0
/-- 化简左端为 subfieldAux_82 𝓜 c n hn i。 -/ private theorem subfieldEq_15 (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    ev (PFC p) (fun _ : Fin s => n) (wittVectorSubfield_7 𝓜 c n hn i) = subfieldAux_82 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, wittVectorSubfield_7, w.2]
    rfl
/-- 证明单射性。 -/ private theorem injectiveSubfield_2 (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    Function.Injective (subfieldAux_82 𝓜 c n hn i) := by
  have := irreduciblePoly_2 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (ArithCarrier_8 (PFC p) s n) (FractionRingCarrier (PFC p) s n)
  exact (algebraMap (FractionRingCarrier (PFC p) s n) (AdjoinRootPolyCarrier 𝓜 c n hn i)).injective h
/-- 给出 levelMapImpl 的计算公式。 -/ private theorem levelMapEqSubfield (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) = (subfieldAux_82 𝓜 c n hn i).comp (depthAux_2 (PFC p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [levelMapImpl, wittVectorSubfield_7, hn, depthAux_2]
    rfl
/-- 化简左端为 0。 -/ private theorem levelMapEqZero (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    ((polynomialMvPoly_32 (polynomialMvPoly_12 𝓜 c) i).map
      (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
        MvPolynomial (Fin s) (PFC p) →+* AdjoinRootPolyCarrier 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
      MvPolynomial (Fin s) (PFC p) →+* AdjoinRootPolyCarrier 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (mvPolyAux_219 (PFC p) s n hn) := by
    rw [levelMapEqSubfield]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _
end IsUnitIffExistsInvProdToListTheory
/-- 证明条件 ModelIsAdmissibleCond。 -/ theorem algebraicClosureIdealMap : ModelIsAdmissibleCond := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : mvPolySubfield_2 𝓜 c = 0
  · refine ⟨0, fun _ => PFC p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' carrierA v' h _ => ?_⟩
    exfalso
    have h0 : (derivationAux_2 (wittVector_42 c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [derivationEqEval]
      change levelMapImpl T' (mvPolySubfield_2 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := polynomialMvPoly_12 𝓜 c with circleMapAux_6
  have hq : q.Monic := monicAux_6 𝓜 c
  have inst : ∀ i, Fact (Irreducible (polynomialAux_17 (PFC p) s n q hn i)) := irreduciblePoly_2 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (AdjoinRootPolyCarrier 𝓜 c n hn i))
      (v : Pt p Φ (AdjoinRootPolyCarrier 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        IsPointWittVectorCond 𝓜 p c (wittVectorSubfield_7 𝓜 c n hn i) Θ v := fun i =>
    coeffEq_26 𝓜 hM hc _ _
      (by
        rw [levelMapEqSubfield, AlgHom.comp_apply]
        intro h0
        have h1 : depthAux_2 (PFC p) s n hn (mvPolySubfield_2 𝓜 c) = 0 :=
          injectiveSubfield_2 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (injectiveDepth (PFC p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (polynomialMvPoly_12 𝓜 c).map (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
            MvPolynomial (Fin s) (PFC p) →+* AdjoinRootPolyCarrier 𝓜 c n hn i) =
              (polynomialMvPoly_32 q i * polynomialMvPoly_7 q i).map (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
                MvPolynomial (Fin s) (PFC p) →+* AdjoinRootPolyCarrier 𝓜 c n hn i) by rw [mulEqQ hq i],
          Polynomial.map_mul, Polynomial.eval_mul, levelMapEqZero, zero_mul])
  choose Θ v hFrame4 hptAux using hex
  let G : Option (Fin s) → MvPolynomial Φ (PFC p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have hAevalCondEq_2 : ∀ i, AevalCond_2 I (wittVector_42 c (AdjoinRootPolyCarrier 𝓜 c n hn i)) := fun i =>
    mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) (AdjoinRootPolyCarrier 𝓜 c n hn i))) hc
  have hvalAux : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (PFC p) (Fin s)).symm (polynomialMvPoly_7 q i))) =
        ((polynomialMvPoly_7 q i).map (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn j) :
          MvPolynomial (Fin s) (PFC p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (hAevalCondEq_2 j) (hptAux j).1 (hptAux j).2.1 (hptAux j).2.2
    have arithmeticSubmodMatrix_87 := (hCe _ _ _ _ _ (hAevalCondEq_2 j) (hptAux j).1 (hptAux j).2.1 (hptAux j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (wittVectorSubfield_7 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff arithmeticSubmodMatrix_87
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, aevalEq_87]
    rfl
  refine ⟨(polynomialMvPoly_26 q).length, AdjoinRootPolyCarrier 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, wittVectorSubfield_7 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (PFC p) (Fin s)).symm (polynomialMvPoly_7 q i)),
    fun i => ⟨hptAux i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [subfieldEq_15]; exact injectiveSubfield_2 𝓜 c n hn i
  · refine (polynomialLeNatDegree G hG _).trans ?_
    have hsym := optionEquivLeftLeAdd q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [circleMapAux_6, polynomialMvPoly_12, Polynomial.coeff_map]
        exact (mvPolyLeTotalDegree_2 _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (PFC p) (Fin s)).symm (polynomialMvPoly_32 q i) ≠ 0 := fun h =>
      (monicAux_5 hq i).ne_zero
        ((optionEquivLeft (PFC p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (PFC p) (Fin s)).symm (polynomialMvPoly_7 q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => monicAux_5 hq k).ne_zero
        ((optionEquivLeft (PFC p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← mulEqQ hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [hvalAux]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (hAevalCondEq_2 i) (hptAux i).1 (hptAux i).2.1 (hptAux i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, wittVectorEqLevelMap, ← Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← mulEqQ hq i, Polynomial.map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, hFrame4 i, levelMapEqZero] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [polynomialMvPoly_7, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [hFrame4 j]
      exact levelMapEqZero 𝓜 c n hn j
  · intro Ω' _ _ T' carrierA v' h hinj
    have hAevalCondEq : AevalCond_2 I (wittVector_42 c Ω') :=
      mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) Ω')) hc
    obtain ⟨matrixCarrier_5, v'', h'', hVH, hv''⟩ := pderivEqAeval 𝓜 hM hc hn h
    let μ : FractionRingCarrier (PFC p) s n →ₐ[PFC p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (ArithCarrier_8 (PFC p) s n) (FractionRingCarrier (PFC p) s n) x) =
        ev (PFC p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (PFC p) (fun _ : Fin s => n) T').comp (depthAux_2 (PFC p) s n hn) = levelMapImpl T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, depthAux_2, rename_X, levelMapImpl, aeval_X, ev]
        exact aeval_X _ _
    have hPolyGtMap : (q.map (levelMapImpl T' : MvPolynomial (Fin s) (PFC p) →+* Ω')).eval (carrierA.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (wittVectorEqLevelMap c T' carrierA 𝓜.W).symm
    rw [← prodEqQ hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hPolyGtMap
    obtain ⟨i, -, hi⟩ := hPolyGtMap
    have hcomp : (μ : FractionRingCarrier (PFC p) s n →+* Ω').comp (mvPolyAux_219 (PFC p) s n hn) =
        (levelMapImpl T' : MvPolynomial (Fin s) (PFC p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have oneLeExpExp : Polynomial.eval₂ (μ : FractionRingCarrier (PFC p) s n →+* Ω') (carrierA.coeff 0)
        (polynomialAux_17 (PFC p) s n q hn i) = 0 := by
      rw [polynomialAux_17, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (polynomialAux_17 (PFC p) s n q hn i) μ (carrierA.coeff 0) oneLeExpExp
    have hSubfieldEq_17 : ∀ x, χ (subfieldAux_82 𝓜 c n hn i x) = ev (PFC p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of oneLeExpExp
    have hAdjoinRootEqCoeff : χ (AdjoinRoot.root _) = carrierA.coeff 0 := AdjoinRoot.lift_root oneLeExpExp
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : AdjoinRootPolyCarrier 𝓜 c n hn i →+* Ω') ∘
        wittVector_42 c (AdjoinRootPolyCarrier 𝓜 c n hn i) = wittVector_42 c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : AdjoinRootPolyCarrier 𝓜 c n hn i →+* Ω') ∘ wittVectorSubfield_7 𝓜 c n hn i =
        wittVectorCoeff_2 n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, wittVectorSubfield_7, wittVectorCoeff_2]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true]
        rw [RingHom.coe_coe, hSubfieldEq_17, ev]
        exact aeval_X _ _
      · simp [hk]
    have hpushImpl := isPoint 𝓜 (WittVector.map (χ : AdjoinRootPolyCarrier 𝓜 c n hn i →+* Ω')) (hptAux i)
    rw [hP, hT] at hpushImpl
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (PFC p) Ω').injective p
    have hWittVectorEq_11 : WittVector.map (χ : AdjoinRootPolyCarrier 𝓜 c n hn i →+* Ω') (Θ i) = matrixCarrier_5 := by
      refine bEqA (𝓜.W.map (derivationAux_2 (wittVector_42 c Ω') (wittVectorCoeff_2 n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact hpushImpl.2.1
      · rw [WittVector.map_coeff, hFrame4 i, hVH]
        exact hAdjoinRootEqCoeff.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ hAevalCondEq h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have hveq : WittVector.map (χ : AdjoinRootPolyCarrier 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← hWittVectorEq_11]
      exact hpushImpl.2.2 f
    rw [← hv'' f j hj, ← hveq, WittVector.map_coeff]
    rfl
end Arithmetic.V.SubIffFam
end
end

/- P.M69244 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam.WittVectorCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.WittTaylorExpansion
open Arithmetic.submoduleMatrix.Core (BinGauss)
open APF.ResGeo (PFC)
section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
/-- 给出 WittVector.verschiebung^[j] z * u 的等价表达式。 -/ theorem wittVectorEq_11 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm
/-- 给出 (WittVector.frobenius^[j] u).coeff 0 的等价表达式。 -/ theorem wittVectorEqCoeff_6 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]
/-- 证明 e = 0。 -/ theorem eEqZero [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, wittVectorEq_11]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, wittVectorEqCoeff_6, WittVector.shift_coeff,
            (add_zero), ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)
/-- 证明 b = a。 -/ theorem bEqA [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (eEqZero hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu
/-- 证明 x 可逆。 -/ theorem isUnitAux_8 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩
end Witt
section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
  (c : γ → WittVector p (PFC p))
/-- 取值为 MvPolynomial (Fin s × ℕ) (PFC p)。 -/ abbrev MvPolySubfieldCarrier (p s : ℕ) [Fact p.Prime] : Type := MvPolynomial (Fin s × ℕ) (PFC p)
/-- 用系数定义 coeffAux_3。 -/ def coeffAux_3 : γ → MvPolySubfieldCarrier p s := fun g => C ((c g).coeff 0)
/-- 由 X 构造 arithmeticAux_56。 -/ def arithmeticAux_56 (p s : ℕ) [Fact p.Prime] : Fin s → MvPolySubfieldCarrier p s := fun i => X (i, 0)
/-- 用系数定义 mvPolySubfield_2。 -/ def mvPolySubfield_2 : MvPolySubfieldCarrier p s := derivationAux_2 (coeffAux_3 (s := s) c) (arithmeticAux_56 p s) 𝓜.dl
/-- 取值为 Localization.Away (mvPolySubfield_2 𝓜 c)。 -/ abbrev LocalizationAwayCarrier_2 : Type := Localization.Away (mvPolySubfield_2 𝓜 c)
/-- 用结构映射定义 polynomialLocalization。 -/ def polynomialLocalization : Polynomial (LocalizationAwayCarrier_2 𝓜 c) :=
  𝓜.W.map ((algebraMap (MvPolySubfieldCarrier p s) (LocalizationAwayCarrier_2 𝓜 c)).comp (derivationAux_2 (coeffAux_3 c) (arithmeticAux_56 p s)))
/-- 取值为 AdjoinRoot (polynomialLocalization 𝓜 c)。 -/ abbrev AdjoinRootCarrier : Type := AdjoinRoot (polynomialLocalization 𝓜 c)
/-- 用添根扩张定义 adjoinRootAlgebraMap。 -/ def adjoinRootAlgebraMap : MvPolySubfieldCarrier p s →+* AdjoinRootCarrier 𝓜 c :=
  (AdjoinRoot.of (polynomialLocalization 𝓜 c)).comp (algebraMap (MvPolySubfieldCarrier p s) (LocalizationAwayCarrier_2 𝓜 c))
/-- 用维特向量定义 wittVector_31。 -/ def wittVector_31 : γ → WittVector p (AdjoinRootCarrier 𝓜 c) :=
  fun g => WittVector.map (algebraMap (PFC p) (AdjoinRootCarrier 𝓜 c)) (c g)
/-- 用维特向量定义 wittVector_32。 -/ def wittVector_32 : Fin s → WittVector p (AdjoinRootCarrier 𝓜 c) :=
  fun i => WittVector.mk p fun j => adjoinRootAlgebraMap 𝓜 c (X (i, j))
/-- 给出 adjoinRootAlgebraMap 𝓜 c (C k) 的等价表达式。 -/ theorem algebraMapEq_60 (k : PFC p) : adjoinRootAlgebraMap 𝓜 c (C k) = algebraMap (PFC p) (AdjoinRootCarrier 𝓜 c) k := rfl
/-- 证明含结构映射的等式。 -/ theorem evalEqEvalDerivation {S : Type} [CommRing S] (μ : LocalizationAwayCarrier_2 𝓜 c →+* S) (x : S) :
    (polynomialLocalization 𝓜 c).eval₂ μ x =
      evalDerivation ((μ.comp (algebraMap (MvPolySubfieldCarrier p s) (LocalizationAwayCarrier_2 𝓜 c))) ∘ coeffAux_3 c)
        ((μ.comp (algebraMap (MvPolySubfieldCarrier p s) (LocalizationAwayCarrier_2 𝓜 c))) ∘ arithmeticAux_56 p s) x 𝓜.W := by
  unfold polynomialLocalization evalDerivation
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, derivationEq_2]
/-- 化简左端为 0。 -/ theorem evalDerivationEqZero :
    evalDerivation (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticAux_56 p s)
      (AdjoinRoot.root (polynomialLocalization 𝓜 c)) 𝓜.W = 0 := by
  have := evalEqEvalDerivation 𝓜 c (AdjoinRoot.of (polynomialLocalization 𝓜 c))
    (AdjoinRoot.root (polynomialLocalization 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm
/-- 证明可逆性。 -/ theorem isUnitAux_12 : IsUnit (adjoinRootAlgebraMap 𝓜 c (mvPolySubfield_2 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (mvPolySubfield_2 𝓜 c)).map (AdjoinRoot.of _)
/-- 证明条件 AevalCond_2。 -/ theorem aevalCondCoeff {I : Ideal (MvPolynomial γ ℤ)} (hc : AevalCond_2 I c) :
    AevalCond_2 I (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) :=
  mvPolyAeval_2 ((adjoinRootAlgebraMap 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc
/-- 证明可逆性。 -/ theorem isUnitEvalDerivation {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) :
    IsUnit (evalDerivation (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticAux_56 p s)
      (AdjoinRoot.root (polynomialLocalization 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd : IsUnit (derivationAux_2 (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticAux_56 p s) 𝓜.dl) := by
    rw [← wittVectorEqDerivation]; exact isUnitAux_12 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * evalDerivation (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c)
    (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticAux_56 p s) (AdjoinRoot.root _) (𝓜.el f)) (aevalCondCoeff 𝓜 c hc) hd
    (evalDerivationEqZero 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
/-- 证明条件 CharP A p。 -/ theorem charPAux {A : Type} [CommRing A] [Nontrivial A] (f : PFC p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p
/-- 给出 constantCoeff 的计算公式。 -/ theorem wittVectorEqCoeff_10 :
    WittVector.constantCoeff ∘ wittVector_31 𝓜 c = adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c := by
  funext g; simp [wittVector_31, coeffAux_3, WittVector.map_coeff, algebraMapEq_60]
/-- 给出 constantCoeff 的计算公式。 -/ theorem wittVectorEq_21 :
    WittVector.constantCoeff ∘ wittVector_32 𝓜 c = adjoinRootAlgebraMap 𝓜 c ∘ arithmeticAux_56 p s := by
  funext i; simp [wittVector_32, arithmeticAux_56]
/-- 选取 Θ 等，使所列约束同时成立。 -/ theorem wittVectorEqAdjoinRoot {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) [Nontrivial (AdjoinRootCarrier 𝓜 c)] :
    ∃ (Θ : WittVector p (AdjoinRootCarrier 𝓜 c)) (v : Φ → WittVector p (AdjoinRootCarrier 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (polynomialLocalization 𝓜 c) ∧
      IsPointAux 𝓜 (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) Θ v := by
  have : CharP (AdjoinRootCarrier 𝓜 c) p := charPAux ((adjoinRootAlgebraMap 𝓜 c).comp C)
  have oneLeExpExp : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (AdjoinRootCarrier 𝓜 c)),
      (evalDerivation (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) θ a).coeff 0 =
        evalDerivation (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticAux_56 p s) (θ.coeff 0) a := by
    intro a θ
    have := elimEq WittVector.constantCoeff (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) θ a
    rw [wittVectorEqCoeff_10, wittVectorEq_21] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (derivationAux_2 (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) f).coeff 0 =
        derivationAux_2 (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticAux_56 p s) f := by
    intro f
    have := wittVectorEqDerivation WittVector.constantCoeff (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) f
    rw [wittVectorEqCoeff_10, wittVectorEq_21] at this
    exact this
  obtain ⟨Θ, hΘ, hFrame4⟩ := WittTaylorExpansion.PolyMonicCond_2.natDegreeAux p (AdjoinRootCarrier 𝓜 c) 1
    (𝓜.W.map (derivationAux_2 (wittVector_31 𝓜 c) (wittVector_32 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := oneLeExpExp 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, evalDerivationEqZero] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := oneLeExpExp (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (isUnitEvalDerivation 𝓜 c hM hc))
  have hdl : IsUnit (derivationAux_2 (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) 𝓜.dl) := by
    apply isUnitAux_8
    rw [hat, ← wittVectorEqDerivation]
    exact isUnitAux_12 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalDerivation (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) Θ (𝓜.el f),
    (hFrame4 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
/-- 选取满足所列约束的 φ。 -/ theorem hwEqZero {S : Type} [CommRing S] [Algebra (PFC p) S] {T : Fin s → WittVector p S}
    {Θ : WittVector p S} {v : Φ → WittVector p S}
    (hptAux : IsPointAux 𝓜 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T Θ v) :
    ∃ φ : AdjoinRootCarrier 𝓜 c →+* S,
      (∀ q, φ (adjoinRootAlgebraMap 𝓜 c q) = eval₂ (algebraMap (PFC p) S) (fun ijA => (T ijA.1).coeff ijA.2) q) ∧
        φ (AdjoinRoot.root (polynomialLocalization 𝓜 c)) = Θ.coeff 0 := by
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c g)
  let β₀ : MvPolySubfieldCarrier p s →+* S := eval₂Hom (algebraMap (PFC p) S) fun ijA => (T ijA.1).coeff ijA.2
  have integerAux_18 : β₀ ∘ coeffAux_3 c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, coeffAux_3, cS, WittVector.map_coeff]
  have hCStrictBound : β₀ ∘ arithmeticAux_56 p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, arithmeticAux_56]
  have hSqrtBound_3 : IsUnit (β₀ (mvPolySubfield_2 𝓜 c)) := by
    rw [mvPolySubfield_2, wittVectorEqDerivation, integerAux_18, hCStrictBound, ← wittVectorEqDerivation]
    exact hptAux.1.map _
  let μ : LocalizationAwayCarrier_2 𝓜 c →+* S := IsLocalization.Away.lift (mvPolySubfield_2 𝓜 c) hSqrtBound_3
  have hμ : μ.comp (algebraMap (MvPolySubfieldCarrier p s) (LocalizationAwayCarrier_2 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ hSqrtBound_3
  have oneLeExpExp : (polynomialLocalization 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [evalEqEvalDerivation, hμ, integerAux_18, hCStrictBound]
    have := elimEq WittVector.constantCoeff cS T Θ 𝓜.W
    rw [hptAux.2.1, map_zero] at this
    exact this.symm
  refine ⟨AdjoinRoot.lift μ (Θ.coeff 0) oneLeExpExp, fun q => ?_, AdjoinRoot.lift_root oneLeExpExp⟩
  simp only [adjoinRootAlgebraMap, RingHom.comp_apply, AdjoinRoot.lift_of]
  exact RingHom.congr_fun hμ q
end Universal
/-- 化简左端为 φ (ev (PFC p) dep z Q)。 -/ theorem aevalEq_11 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra (PFC p) S] [CommRing S']
    [Algebra (PFC p) S'] {dep : ι → ℕ} (φ : S →+* S')
    (hf : ∀ k, φ (algebraMap (PFC p) S k) = algebraMap (PFC p) S' k) (z : Pt p ι S) (Q : psIdl (PFC p) dep) :
    ev (PFC p) dep (fun l => WittVector.map φ (z l)) Q = φ (ev (PFC p) dep z Q) := by
  simp only [ev, MvPolynomial.aeval_def, WittVector.map_coeff]
  rw [MvPolynomial.hom_eval₂]
  congr 1
  ext k
  exact (hf k).symm
end Arithmetic.V.SubIffFam.WittVectorCond
end
end

end
