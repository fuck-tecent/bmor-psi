import Conjectures.Goldbach.AlreadSlopeOne.WittWeights

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 将元素写成一对整坐标的比值。分别在有限位与无穷位选择辅助元，再对局部重数求和以估计根基和高度。 -/

section -- P.M97770
open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.Flat.One
open NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain

namespace CoordinateSelection

variable {F : Type} [Field F] [NumberField F]

/-- 单个无穷位的绝对值不超过所有共轭绝对值的最大值。 -/
private theorem houseBound (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

/-- 各无穷位的共同上界也控制典范嵌入的上确界范数。 -/
private theorem houseLeR {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

/-- 各无穷位的绝对值都至多为 exp c 且 c 非负时，整元的对数大小至多为 c。 -/
private theorem logBound_46 {x : 𝓞 F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp c) : varLocalHeight x ≤ c := by
  unfold varLocalHeight
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc) (houseLeR h)

omit [NumberField F] in
/-- 非零整元在每个无穷位的绝对值严格为正。 -/
private theorem valuePos_54 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

omit [NumberField F] in
/-- 任一无穷位的绝对值非负。 -/
private theorem valueNonneg_135 (v : InfinitePlace F) (x : F) : 0 ≤ v x :=
  (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq v x)

omit [NumberField F] in
/-- 通过复嵌入将无穷位处的差估计为两项绝对值之和。 -/
private theorem subLeMax (v : InfinitePlace F) (x y : F) : v (x - y) ≤ v x + v y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
/-- 把常数二从无穷位的绝对值中提出。 -/
private theorem placeTwoMul (v : InfinitePlace F) (x : F) : v (2 * x) = 2 * v x := by
  rw [map_mul]
  congr 1
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

/-- 用指数函数的下界保证三倍逼近误差与后续缩放合计不超过 exp 5。 -/
private theorem twelveLeExpFive : (12 : ℝ) ≤ Real.exp 5 := by
  have h := Real.add_one_le_exp (5 / 2 : ℝ)
  have e : Real.exp 5 = Real.exp (5 / 2) * Real.exp (5 / 2) := by rw [← Real.exp_add]; norm_num
  nlinarith

/-- 若目标半径的加权乘积够大，在主理想中取非零元，使各处的绝对值介于半径的三分之一和半径之间。 -/
private theorem infinitePlaceDistinct_3 (hB : NumFieldFractionalIdealCond) {c : 𝓞 F} (hc : c ≠ 0) (T : InfinitePlace F → ℝ)
    (hT : ∀ v, 0 < T v)
    (hsum : finrank ℚ F * (Real.log (3 * finrankExp F) + logNorm c) ≤ ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, c ∣ u ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hμ : 0 < finrankExp F := by linarith [(Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F).2.1]
  have h3μ : (0 : ℝ) < 3 * finrankExp F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * finrankExp F) with hXEq_2
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have hmult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : Ideal.span {c} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hnorm : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) = Real.exp (finrank ℚ F * logNorm c) := by
    have hpos : (0 : ℝ) < |((Algebra.norm ℤ c : ℤ) : ℝ)| :=
      abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
      ← Arithmetic.AllDegreesForm.FpDual.Data.NumFieldNormFinrankCond.logEqFinrank c hc, Real.exp_log hpos]
  have hprodA : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * finrankExp F) := by
      simp only [hXEq_2, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult]
    rw [hnorm, h1, h2]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((Ideal.span {c} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) hN
    (by rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]; exact hprodA)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have hvAux := hw v
    have e1 : finrankExp F * N v = T v / 3 := by simp only [hXEq_2]; field_simp
    have e2 : 3 * finrankExp F * N v = T v := by simp only [hXEq_2]; field_simp
    exact ⟨e1 ▸ hvAux.1, e2 ▸ hvAux.2⟩
  refine ⟨y, Ideal.mem_span_singleton.1 hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

end CoordinateSelection

open CoordinateSelection in
/-- 先取 x=p/q 的整元表示，再按各处 p、q 的较大绝对值选择共同倍数 u。以 b=uq、a=u(q−2p) 得到 2xb=b−a，同时控制公共理想的范数。 -/
theorem chooseBalancedIntegralCoordinates : CoordinateConstruction := by
  intro hB F _ _ x Δ ν hx0 hx1 hΔ hν hFormHeightEq
  have hP : Arithmetic.BinaryForms.NumFieldFinrankCond_40 := Arithmetic.BinaryForms.hySumAddDistrib Arithmetic.F.finrankCastPos_2
  have hC := Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg
  have hμ : 2 ≤ finrankExp F := (hC F).2.1
  have h3μ : (0 : ℝ) < 3 * finrankExp F := by linarith
  have hmult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h2 : (2 : 𝓞 F) ≠ 0 := fun h0 => two_ne_zero (α := F) (by exact_mod_cast congrArg (fun z : 𝓞 F => (z : F)) h0)
  have hc2Aux : ((2 : 𝓞 F) : F) = 2 := by norm_cast
  obtain ⟨p, q, hq0Aux, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero hq0Aux
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have hQ : (q : F) ≠ 0 := by exact_mod_cast hq
  have hp : p ≠ 0 := by rintro rfl; apply hx0; simp
  obtain ⟨p₁, q₁, hq₁, hpq, hM, -⟩ := Arithmetic.AllDegreesForm.FpDual.Data.infinitePlaceMax hB hP hC F p q hq
  have hMulEq_251 : (p₁ : F) * q = q₁ * p := by exact_mod_cast hpq
  have hQ₁ : (q₁ : F) ≠ 0 := by exact_mod_cast hq₁
  have hp₁ : p₁ ≠ 0 := by
    rintro rfl
    apply hp
    have : q₁ * p = 0 := by rw [← hpq]; ring
    exact (mul_eq_zero.1 this).resolve_left hq₁
  have hxF : (p : F) / q = (p₁ : F) / q₁ := by
    rw [div_eq_div_iff hQ hQ₁]; linear_combination -hMulEq_251
  have hSubDistinct_5 : q₁ - p₁ ≠ 0 := by
    intro h0
    apply hx1
    have e : (p₁ : F) = q₁ := by rw [sub_eq_zero] at h0; exact_mod_cast h0.symm
    rw [hxF, e, div_self hQ₁]
  set h := AbcStatement.ht ((p : F) / q) with hh
  have listHeightLog : 0 ≤ h := by rw [hh]; unfold AbcStatement.ht; positivity
  have hLogEqLogNonneg_77 : 0 ≤ Real.log (3 * finrankExp F) := Real.log_nonneg (by linarith)
  have hLogNonnegEq_2 : 0 ≤ varLocalHeight Δ := Real.log_nonneg (le_max_left _ _)
  have real32 : 0 ≤ ν := by linarith
  set θ := h + ν with hθ
  have hValuePos_26 : 0 ≤ θ := by linarith
  obtain ⟨M, hMdefA⟩ : ∃ M : InfinitePlace F → ℝ, M = fun w => max (w (p₁ : F)) (w (q₁ : F)) := ⟨_, rfl⟩
  have hENNRealEq : ∀ w, M w = max (w (p₁ : F)) (w (q₁ : F)) := fun w => by rw [hMdefA]
  have hM0Aux : ∀ w, 0 < M w := fun w => by rw [hENNRealEq]; exact lt_max_of_lt_right (valuePos_54 hq₁ w)
  have hP₁ : ∀ w, w (p₁ : F) ≤ M w := fun w => by rw [hENNRealEq]; exact le_max_left _ _
  have hLeMaxRightEq_37 : ∀ w, w (q₁ : F) ≤ M w := fun w => by rw [hENNRealEq]; exact le_max_right _ _
  have hM3 : ∀ w, M w ≤ 3 * finrankExp F * Real.exp h := fun w => by rw [hENNRealEq]; exact (hM w).2
  have hInfinitePlaceBound_2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) ≤
      finrank ℚ F * (Real.log (3 * finrankExp F) + h) := by
    rw [← hmult, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have e : Real.log (3 * finrankExp F) + h = Real.log (3 * finrankExp F * Real.exp h) := by
      rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [e]
    exact Real.log_le_log (hM0Aux w) (hM3 w)
  have hArithEq_2 := Arithmetic.AllDegreesForm.FpDual.Data.finrankFinrankPos_5 F Δ Δ hΔ hΔ
  have h4 : Real.log 4 ≤ 2 * Real.log (3 * finrankExp F) := by
    have := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ (3 * finrankExp F) ^ 2 by nlinarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  obtain ⟨u, hIsUnitEqWittVector, hu0, hubAux⟩ := infinitePlaceDistinct_3 hB hΔ (fun w => Real.exp θ / (4 * M w))
      (fun w => div_pos (Real.exp_pos _) (by linarith [hM0Aux w])) (by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (Real.exp θ / (4 * M w)) =
        (w.mult : ℝ) * (θ - Real.log 4) - (w.mult : ℝ) * Real.log (M w) := fun w => by
      rw [Real.log_div (Real.exp_pos _).ne' (by linarith [hM0Aux w]), Real.log_exp,
        Real.log_mul (by norm_num) (hM0Aux w).ne']; ring
    rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult]
    have hinAux : (Real.log (3 * finrankExp F) + logNorm Δ) + (Real.log (3 * finrankExp F) + h) ≤
        θ - Real.log 4 := by linarith [hArithEq_2.2.1]
    nlinarith [mul_le_mul_of_nonneg_left hinAux hd.le])
  have finsuppSingle_53 : ∀ (w : InfinitePlace F) (z : 𝓞 F), w (z : F) ≤ 4 * M w →
      w ((u * z : 𝓞 F) : F) ≤ Real.exp θ := by
    intro w z hz
    have e : ((u * z : 𝓞 F) : F) = (u : F) * z := by norm_cast
    rw [e, map_mul]
    calc w (u : F) * w (z : F) ≤ (Real.exp θ / (4 * M w)) * (4 * M w) :=
          mul_le_mul (hubAux w).2 hz (valueNonneg_135 w _) (by have := hM0Aux w; positivity)
      _ = Real.exp θ := div_mul_cancel₀ _ (mul_pos four_pos (hM0Aux w)).ne'
  have hbq : ∀ w : InfinitePlace F, w ((q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by linarith [hLeMaxRightEq_37 w, hM0Aux w]
  have hMulEq_268 : ∀ w : InfinitePlace F, w ((2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * p₁ : 𝓞 F) : F) = 2 * (p₁ : F) := by rw [← hc2Aux]; norm_cast
    rw [e, placeTwoMul]; linarith [hP₁ w, hM0Aux w]
  have hMulEq_391 : ∀ w : InfinitePlace F, w ((2 * q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * q₁ : 𝓞 F) : F) = 2 * (q₁ : F) := by rw [← hc2Aux]; norm_cast
    rw [e, placeTwoMul]; linarith [hLeMaxRightEq_37 w, hM0Aux w]
  have hMulEq_521 : ∀ w : InfinitePlace F, w ((2 * (q₁ - p₁) : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * (q₁ - p₁) : 𝓞 F) : F) = 2 * ((q₁ : F) - p₁) := by rw [← hc2Aux]; norm_cast
    rw [e, placeTwoMul]; linarith [hLeMaxRightEq_37 w, hP₁ w, subLeMax w (q₁ : F) (p₁ : F)]
  have hba : ∀ w : InfinitePlace F, w ((q₁ - 2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((q₁ - 2 * p₁ : 𝓞 F) : F) = (q₁ : F) - 2 * p₁ := by rw [← hc2Aux]; norm_cast
    rw [e]
    have := subLeMax w (q₁ : F) (2 * p₁)
    rw [placeTwoMul] at this
    linarith [hLeMaxRightEq_37 w, hP₁ w, hM0Aux w]
  have coordinates : ∀ j : Fin 3, linearFormValue j (u * (q₁ - 2 * p₁)) (u * q₁) =
      ![u * q₁, u * (2 * p₁), u * (2 * (q₁ - p₁))] j := by
    intro j; fin_cases j <;> simp [linearFormValue, down] <;> ring
  refine ⟨u * (q₁ - 2 * p₁), u * q₁, ⟨⟨?_, ?_⟩, ⟨dvd_mul_of_dvd_left hIsUnitEqWittVector _, dvd_mul_of_dvd_left hIsUnitEqWittVector _, hΔ, ?_⟩,
    ⟨logBound_46 hValuePos_26 fun w => finsuppSingle_53 w _ (hba w), ?_⟩, ?_⟩, ?_⟩
  · have e1 : ((u * q₁ - u * (q₁ - 2 * p₁) : 𝓞 F) : F) = 2 * ((u : F) * p₁) := by rw [← hc2Aux]; norm_cast; ring
    have e2 : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [hxF, e1, e2]; field_simp
  · intro j; rw [coordinates j]; fin_cases j
    exacts [mul_ne_zero hu0 hq₁, mul_ne_zero hu0 (mul_ne_zero h2 hp₁), mul_ne_zero hu0 (mul_ne_zero h2 hSubDistinct_5)]
  · linarith
  · intro j; rw [coordinates j]; fin_cases j
    exacts [logBound_46 hValuePos_26 fun w => finsuppSingle_53 w _ (hbq w), logBound_46 hValuePos_26 fun w => finsuppSingle_53 w _ (hMulEq_268 w),
      logBound_46 hValuePos_26 fun w => finsuppSingle_53 w _ (hMulEq_521 w)]
  · intro w
    have singleIdentity : ((u * (q₁ - 2 * p₁) : 𝓞 F) : F) = (u : F) * ((q₁ : F) - 2 * p₁) := by rw [← hc2Aux]; norm_cast
    have evalIdentity : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [singleIdentity, evalIdentity, map_mul, map_mul, ← mul_max_of_nonneg _ _ (valueNonneg_135 w _)]
    have hAevalEqZero : M w ≤ max (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)) := by
      rw [hENNRealEq]
      refine max_le ?_ (le_max_right _ _)
      have h1 := subLeMax w (q₁ : F) ((q₁ : F) - 2 * p₁)
      rw [sub_sub_cancel, placeTwoMul] at h1
      linarith [le_max_left (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)),
        le_max_right (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F))]
    have hNeEq := (hM0Aux w).ne'
    have hlowAux : Real.exp θ / 12 ≤ w (u : F) * M w := by
      calc Real.exp θ / 12 = Real.exp θ / (4 * M w) / 3 * M w := by field_simp; ring
        _ ≤ w (u : F) * M w := mul_le_mul_of_nonneg_right (hubAux w).1 (hM0Aux w).le
    calc Real.exp (θ - 5) = Real.exp θ / Real.exp 5 := Real.exp_sub _ _
      _ ≤ Real.exp θ / 12 := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) twelveLeExpFive
      _ ≤ w (u : F) * M w := hlowAux
      _ ≤ _ := mul_le_mul_of_nonneg_left hAevalEqZero (valueNonneg_135 w _)
  · have hSquareNonneg : u * (2 * q₁) ≠ 0 := mul_ne_zero hu0 (mul_ne_zero h2 hq₁)
    have hIdealEqBy_2 : Ideal.span {u * (2 * p₁), u * (2 * q₁)} ≤ Ideal.span {u * (q₁ - 2 * p₁), u * q₁} := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_pair.2 ⟨-1, 1, by ring⟩, Ideal.mem_span_pair.2 ⟨0, 2, by ring⟩⟩
    have hIdealEqBy : 0 < Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast Arithmetic.AllDegreesForm.FpDual.Data.NumFieldInfinitePlaceCond_10.idealStrictBound_2 hSquareNonneg
    have hNle : (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ) ≤
        Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast Nat.le_of_dvd hIdealEqBy (Ideal.absNorm_dvd_absNorm_of_le hIdealEqBy_2)
    have hpos : (0 : ℝ) < Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) :=
      Arithmetic.AllDegreesForm.FpDual.Data.NumFieldInfinitePlaceCond_10.idealStrictBound_2 (mul_ne_zero hu0 hq₁)
    have key := hP F (u * (2 * p₁)) (u * (2 * q₁)) hSquareNonneg
    have logHeightLeNum : ((u * (2 * p₁) : 𝓞 F) : F) / ((u * (2 * q₁) : 𝓞 F) : F) = (p : F) / q := by
      have e1 : ((u * (2 * p₁) : 𝓞 F) : F) = (u : F) * (2 * p₁) := by rw [← hc2Aux]; norm_cast
      have e2 : ((u * (2 * q₁) : 𝓞 F) : F) = (u : F) * (2 * q₁) := by rw [← hc2Aux]; norm_cast
      rw [div_eq_div_iff (by exact_mod_cast hSquareNonneg) hQ, e1, e2]; linear_combination (2 * (u : F)) * hMulEq_251
    rw [logHeightLeNum, ← hh] at key
    have hmax : ∀ w : InfinitePlace F,
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ θ := by
      intro w
      rw [Real.log_le_iff_le_exp (lt_max_of_lt_right (valuePos_54 hSquareNonneg w))]
      exact max_le (finsuppSingle_53 w _ (hMulEq_268 w)) (finsuppSingle_53 w _ (hMulEq_391 w))
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ finrank ℚ F * θ := by
      rw [← hmult, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hmax w) (Nat.cast_nonneg _)
    have hFinrankEq_4 : finrank ℚ F * θ = finrank ℚ F * h + finrank ℚ F * ν := by rw [hθ]; ring
    calc Real.log (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ)
        ≤ Real.log (Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) : ℝ) := Real.log_le_log hpos hNle
      _ ≤ finrank ℚ F * (ν + 1) := by nlinarith

end Arithmetic.Flat.One
end
end

section -- P.M89862
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.One
open NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain

namespace FiniteConstruction

variable {F : Type} [Field F] [NumberField F]

/-- 非零整元属于第 k 次素理想幂，当且仅当其重数至少为 k。 -/
theorem memPrimePowerIffLeOrder (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) (k : ℕ) :
    z ∈ v.asIdeal ^ k ↔ k ≤ valIdL v z := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton, valIdL]
  exact (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hs).pow_dvd_iff_le_multiplicity

/-- 用主理想的乘法性证明乘积的重数为重数之和。 -/
theorem orderEq_2 (v : HeightOneSpectrum (𝓞 F)) {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) :
    valIdL v (x * z) = valIdL v x + valIdL v z := by
  have hxz : x * z ≠ 0 := mul_ne_zero hx hz
  apply le_antisymm
  · by_contra h
    push Not at h
    have h1 : x * z ∈ v.asIdeal ^ (valIdL v x + valIdL v z + 1) := (memPrimePowerIffLeOrder v hxz _).2 h
    have hx1 : x ∉ v.asIdeal ^ (valIdL v x + 1) := fun hm => by
      have := (memPrimePowerIffLeOrder v hx _).1 hm; omega
    have hz1Aux : z ∉ v.asIdeal ^ (valIdL v z + 1) := fun hm => by
      have := (memPrimePowerIffLeOrder v hz _).1 hm; omega
    have hp := HeightOneSpectrum.prime v
    rw [← Ideal.dvd_span_singleton, ← Ideal.span_singleton_mul_span_singleton] at h1
    have hxs : ¬ v.asIdeal ^ (valIdL v x + 1) ∣ Ideal.span {x} := fun hd => hx1 (Ideal.dvd_span_singleton.1 hd)
    have hzs : ¬ v.asIdeal ^ (valIdL v z + 1) ∣ Ideal.span {z} := fun hd => hz1Aux (Ideal.dvd_span_singleton.1 hd)
    have hxd : v.asIdeal ^ valIdL v x ∣ Ideal.span {x} := Ideal.dvd_span_singleton.2 ((memPrimePowerIffLeOrder v hx _).2 le_rfl)
    have distMvPoly : v.asIdeal ^ valIdL v z ∣ Ideal.span {z} := Ideal.dvd_span_singleton.2 ((memPrimePowerIffLeOrder v hz _).2 le_rfl)
    obtain ⟨A, hA⟩ := hxd
    obtain ⟨B, hB⟩ := distMvPoly
    rw [hA, hB, show valIdL v x + valIdL v z + 1 = valIdL v x + valIdL v z + 1 from rfl] at h1
    have hA' : ¬ v.asIdeal ∣ A := fun hd => hxs (by rw [hA, pow_succ]; exact mul_dvd_mul_left _ hd)
    have hB' : ¬ v.asIdeal ∣ B := fun hd => hzs (by rw [hB, pow_succ]; exact mul_dvd_mul_left _ hd)
    have h2 : v.asIdeal ^ (valIdL v x + valIdL v z) * v.asIdeal ∣ v.asIdeal ^ (valIdL v x + valIdL v z) * (A * B) := by
      rw [← pow_succ]; convert h1 using 1; ring
    have hNeA : v.asIdeal ^ (valIdL v x + valIdL v z) ≠ 0 := pow_ne_zero _ (by rw [Ne, Ideal.zero_eq_bot]; exact v.ne_bot)
    have h3 := (mul_dvd_mul_iff_left hNeA).1 h2
    rcases hp.dvd_or_dvd h3 with h4 | h4
    · exact hA' h4
    · exact hB' h4
  · rw [← memPrimePowerIffLeOrder v hxz, pow_add]
    exact Ideal.mul_mem_mul ((memPrimePowerIffLeOrder v hx _).2 le_rfl) ((memPrimePowerIffLeOrder v hz _).2 le_rfl)

/-- 由重数可加性归纳得到幂的重数公式。 -/
theorem orderEq_3 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (k : ℕ) : valIdL v (x ^ k) = k * valIdL v x := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    apply Nat.eq_zero_of_le_zero
    by_contra h
    have := (memPrimePowerIffLeOrder v one_ne_zero 1).2 (by omega)
    rw [pow_one] at this
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  | succ k ih => rw [pow_succ, orderEq_2 v (pow_ne_zero _ hx) hx, ih]; ring

/-- 素理想的正幂严格递减，可选一个重数恰为 k 的代表元。 -/
theorem existsExactOrderRepresentative (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    ∃ c : 𝓞 F, c ∈ v.asIdeal ^ k ∧ c ∉ v.asIdeal ^ (k + 1) :=
  IsConcreteLE.exists_of_lt (Ideal.pow_right_strictAnti v.asIdeal v.ne_bot v.isPrime.ne_top (Nat.lt_succ_self k))

/-- 与该代表元模第 k+1 次幂同余的非零整元也有重数 k。 -/
theorem orderEqOfCongruence (v : HeightOneSpectrum (𝓞 F)) {z c : 𝓞 F} {k : ℕ} (hz : z ≠ 0) (hc : c ∈ v.asIdeal ^ k)
    (hc' : c ∉ v.asIdeal ^ (k + 1)) (h : z - c ∈ v.asIdeal ^ (k + 1)) : valIdL v z = k := by
  have hle : v.asIdeal ^ (k + 1) ≤ v.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
  have h1 : z ∈ v.asIdeal ^ k := by
    have := Ideal.add_mem _ (hle h) hc
    rwa [sub_add_cancel] at this
  have h2 : z ∉ v.asIdeal ^ (k + 1) := fun hm => hc' (by
    have := Ideal.sub_mem _ hm h
    rwa [sub_sub_cancel] at this)
  have a1 := (memPrimePowerIffLeOrder v hz _).1 h1
  have a2 : ¬ k + 1 ≤ valIdL v z := fun hh => h2 ((memPrimePowerIffLeOrder v hz _).2 hh)
  omega

/-- 按主理想中的精确重数取素理想幂，得到主理想的因子。 -/
theorem primePowOrderDvdSpan (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) :
    v.asIdeal ^ valIdL v z ∣ Ideal.span {z} :=
  Ideal.dvd_span_singleton.2 ((memPrimePowerIffLeOrder v hz _).2 le_rfl)

/-- 不同的非零素理想极大，故其任意幂互素。 -/
theorem distinctPrimePowersCoprime {v w : HeightOneSpectrum (𝓞 F)} (h : v ≠ w) (a b : ℕ) :
    IsCoprime (v.asIdeal ^ a) (w.asIdeal ^ b) := by
  apply IsCoprime.pow
  rw [Ideal.isCoprime_iff_sup_eq]
  exact Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => h (HeightOneSpectrum.ext e)

/-- 利用两两互素性，把各素理想幂分别整除的条件合并成乘积整除。 -/
theorem productPrimePowersDvd (S : Finset (HeightOneSpectrum (𝓞 F))) (k : HeightOneSpectrum (𝓞 F) → ℕ) (J : Ideal (𝓞 F))
    (h : ∀ v ∈ S, v.asIdeal ^ k v ∣ J) : ∏ v ∈ S, v.asIdeal ^ k v ∣ J :=
  Finset.prod_dvd_of_coprime (fun v _ w _ hvw => distinctPrimePowersCoprime hvw _ _) h

/-- 逐个素位比较主理想的重数，得到整元之间的整除关系。 -/
theorem dvdOfOrdersLe {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) (h : ∀ v, valIdL v x ≤ valIdL v z) : x ∣ z := by
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hs
  by_cases hfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) =>
      v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {x})).Finite
  · rw [finprod_eq_prod _ hfin] at hfac
    rw [← hfac]
    exact productPrimePowersDvd _ (fun v => valIdL v x) _ fun v _ => Ideal.dvd_span_singleton.2 ((memPrimePowerIffLeOrder v hz _).2 (h v))
  · rw [finprod_of_infinite_mulSupport hfin] at hfac
    rw [← hfac]
    exact one_dvd _

/-- 无穷位的绝对值非负。 -/
theorem valueNonneg_135 (w : InfinitePlace F) (x : F) : 0 ≤ w x := w.1.nonneg x

/-- 对有限个互素的素理想幂取范数，将加权重数和控制在主理想的对数范数内。 -/
theorem weightedOrdersLeLogNorm (S : Finset (HeightOneSpectrum (𝓞 F))) {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ v ∈ S, (valIdL v z : ℝ) * eNNRealLeMetric v ≤ Real.log (Ideal.absNorm (Ideal.span {z})) := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hRangeNotMem := productPrimePowersDvd S (fun v => valIdL v z) _ fun v _ => primePowOrderDvdSpan v hz
  have hpos : 0 < Ideal.absNorm (Ideal.span {z}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hN := Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hRangeNotMem)
  rw [map_prod] at hN
  simp only [map_pow] at hN
  have hvAux : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v => by
    exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  calc ∑ v ∈ S, (valIdL v z : ℝ) * eNNRealLeMetric v = Real.log (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ valIdL v z) := by
        rw [Real.log_prod (fun v _ => (pow_pos (hvAux v) _).ne')]
        exact Finset.sum_congr rfl fun v _ => by rw [Real.log_pow, eNNRealLeMetric]
    _ ≤ _ := Real.log_le_log (Finset.prod_pos fun v _ => pow_pos (hvAux v) _) (by exact_mod_cast hN)

/-- 按域次数估计各共轭的乘积，得到主理想对数范数的上界。 -/
theorem logNormLeDegreeMulHeight {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {z})) ≤ finrank ℚ F * varLocalHeight z := by
  obtain ⟨-, h1, -, -, h2⟩ := FpDual.Data.finrankFinrankPos_5 F z z hz hz
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, h2]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

/-- 乘法单位元的对数大小为零。 -/
theorem localHeightOne : varLocalHeight (1 : 𝓞 F) = 0 := by simp [varLocalHeight, NumberField.house]

/-- 对指数归纳，以原整元对数大小的 k 倍控制 k 次幂。 -/
theorem localHeightPowLe (x : 𝓞 F) (k : ℕ) : varLocalHeight (x ^ k) ≤ k * varLocalHeight x := by
  induction k with
  | zero => simp [localHeightOne]
  | succ k ih =>
    rw [pow_succ]
    have := (Arithmetic.AllDegreesForm.FpDual.arithmeticAllDegreesForm_7 F (x ^ k) x).1
    push_cast
    linarith

/-- 每个复嵌入的范数都受全部共轭绝对值的最大值控制。 -/
theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x w.embedding

/-- 从逐个无穷位的上界得到对全部共轭的统一上界。 -/
theorem houseLeOfPlaceBounds (x : F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  unfold house
  rw [pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [NumberField.canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

/-- 将绝对值的统一上界取对数，得到整元高度界。 -/
theorem logBound_46 {z : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (z : F) ≤ B) :
    varLocalHeight z ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le hB (houseLeOfPlaceBounds _ B (by linarith) h))

/-- 单个无穷位的对数正部也受整元高度控制。 -/
theorem placePosLogLeHeight (w : InfinitePlace F) (z : 𝓞 F) : Real.posLog (w (z : F)) ≤ varLocalHeight z := by
  rw [Real.posLog_eq_log_max_one (valueNonneg_135 w _)]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (houseBound w _))

/-- 幂的对数正部至多为指数乘以原数的对数正部。 -/
theorem posLogPowLe (x : ℝ) (k : ℕ) : Real.posLog (x ^ k) ≤ k * Real.posLog x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have := Real.posLog_mul (x := x ^ k) (y := x)
    push_cast
    linarith

/-- 将非零整元的范数展开为各无穷位绝对值的加权乘积并取对数。 -/
theorem logEqInfinitePlace_3 {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
  have h := InfinitePlace.prod_eq_abs_norm (z : F)
  have hq : ((Algebra.norm ℤ z : ℤ) : ℚ) = Algebra.norm ℚ (z : F) := Algebra.coe_norm_int z
  have hpos : ∀ w : InfinitePlace F, 0 < w (z : F) := fun w => w.pos_iff.mpr (by exact_mod_cast hz)
  have e : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (z : F) ^ w.mult := by
    rw [h, ← hq]
    push_cast
    rfl
  rw [e, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

/-- 各无穷位的重数之和为域次数，用它控制对数正部的加权和。 -/
theorem sumPlacePosLogLeDegreeMulHeight (z : 𝓞 F) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F)) ≤ finrank ℚ F * varLocalHeight z := by
  calc _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * varLocalHeight z :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (placePosLogLeHeight w z) (Nat.cast_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast InfinitePlace.sum_mult_eq

/-- 倒数的对数正部等于原数的对数正部减去原对数。加权后减去的正是非负的对数范数。 -/
theorem sumInversePosLogLeDegreeMulHeight {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F))⁻¹ ≤ finrank ℚ F * varLocalHeight z := by
  have h1 : ∀ w : InfinitePlace F, Real.posLog (w (z : F))⁻¹ = Real.posLog (w (z : F)) - Real.log (w (z : F)) :=
    fun w => by have := Real.posLog_sub_posLog_inv (x := w (z : F)); linarith
  simp only [h1, mul_sub, Finset.sum_sub_distrib]
  have h2 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
    rw [← logEqInfinitePlace_3 hz]
    obtain ⟨h0, -, -, -, h3⟩ := FpDual.Data.finrankFinrankPos_5 F z z hz hz
    rw [h3]
    exact mul_nonneg (Nat.cast_nonneg _) h0
  linarith [sumPlacePosLogLeDegreeMulHeight z]

end FiniteConstruction

open FiniteConstruction in
/-- 先按给定重数选取 Y，再按 Δ 的重数选取 n，并令 n 在其余素位消去 L/Y^e 的分母。由此得到 nL=Y^e E 和三个整元的高度界。 -/
theorem constructFinitePlaceFactors : FiniteConstruction := by
  intro hP F _ _ x Δ θ a b r f S y hb hf hS
  have he1 : 1 ≤ f.e := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · exact Nat.le_add_left 1 _
  have hw : f.heightWeight = ![4, 8 * f.e + 9, 12 * f.e + 8] := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · rfl
  set l : 𝓞 F := linearFormValue f.1 a b with hl
  have hAlgNeZero : l ≠ 0 := hb.eq.2 f.1
  obtain ⟨-, -, hValueNonneg_26, hθ⟩ := hb.mem
  have hPosLog_2 : varLocalHeight l ≤ θ := hb.le.2 f.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set L := Real.log (3 * finrankExp F) with hLdef
  have hμ : 1 ≤ 3 * finrankExp F := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have h2 : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp (valueNonneg_11 F)
    unfold finrankExp
    nlinarith
  have hL : 0 ≤ L := Real.log_nonneg hμ
  have hP0 : 0 ≤ varLocalHeight Δ := valueNonneg_7 Δ
  have hValuePos_26 : 0 ≤ θ := by linarith
  have hENNRealGt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ eNNRealLeMetric v := fun v => Real.log_natCast_nonneg _
  have hFinrankEqBy_37 : ∑ v ∈ S, (y v : ℝ) * eNNRealLeMetric v ≤ finrank ℚ F * θ := by
    calc ∑ v ∈ S, (y v : ℝ) * eNNRealLeMetric v ≤ ∑ v ∈ S, (valIdL v l : ℝ) * eNNRealLeMetric v := by
          refine Finset.sum_le_sum fun v hvAux => mul_le_mul_of_nonneg_right ?_ (hENNRealGt v)
          have h1 := (hS v hvAux).2.2
          have h2 : y v ≤ f.e * y v := Nat.le_mul_of_pos_left _ he1
          exact_mod_cast h2.trans h1
      _ ≤ Real.log (Ideal.absNorm (Ideal.span {l})) := weightedOrdersLeLogNorm S hAlgNeZero
      _ ≤ finrank ℚ F * varLocalHeight l := logNormLeDegreeMulHeight hAlgNeZero
      _ ≤ finrank ℚ F * θ := mul_le_mul_of_nonneg_left hPosLog_2 hd.le
  choose c hc using fun (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) => existsExactOrderRepresentative v k
  have hIdealDistinct_15 : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨Y, hY0Aux, hRangeIffAeval, hIdealSpan_4, topAux_64⟩ := hP F S (fun v => c v (y v)) (fun v => y v + 1) (Ideal.span {Δ}) 0
      (2 * θ + varLocalHeight Δ) hIdealDistinct_15 (by
        have h1 : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * eNNRealLeMetric v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * eNNRealLeMetric v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v hvAux => ?_
          have : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v hvAux).1
          push_cast
          nlinarith [hENNRealGt v]
        have h2 := logNormLeDegreeMulHeight hValueNonneg_26
        simp only [map_zero, Real.posLog_zero, mul_zero, Finset.sum_const_zero, add_zero]
        nlinarith)
  have hValEqEq_7 : ∀ v ∈ S, valIdL v Y = y v := fun v hvAux =>
    orderEqOfCongruence v hY0Aux (hc v (y v)).1 (hc v (y v)).2 (hRangeIffAeval v hvAux)
  have hCardEqBy_4 : varLocalHeight Y ≤ L + (2 * θ + varLocalHeight Δ) := by
    have hB : 1 ≤ 3 * finrankExp F * Real.exp (2 * θ + varLocalHeight Δ) := by
      have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * θ + varLocalHeight Δ)
      nlinarith
    have := logBound_46 hB fun w => by
      have h := topAux_64 w
      simp only [map_zero, max_eq_left (zero_le_one' ℝ), mul_one] at h
      exact h
    rwa [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at this
  have hPosLog_3 : Δ ∣ Y := dvdOfOrdersLe hValueNonneg_26 hY0Aux fun v => by
    by_cases hvAux : v ∈ S
    · rw [hValEqEq_7 v hvAux]; exact (hS v hvAux).2.1
    · exact (memPrimePowerIffLeOrder v hY0Aux _).1 (hIdealSpan_4 v hvAux _ (primePowOrderDvdSpan v hValueNonneg_26))
  have hPowNePowNeZero_17 : Y ^ f.e ≠ 0 := pow_ne_zero _ hY0Aux
  have hPowNeMulNeZero_4 : Δ * Y ^ f.e ≠ 0 := mul_ne_zero hValueNonneg_26 hPowNePowNeZero_17
  have edgeAux_8 : (Y : F) ≠ 0 := by exact_mod_cast hY0Aux
  set η : F := (l : F) / (Y : F) ^ f.e with hη
  set ν : ℝ := 3 * θ + varLocalHeight Δ + 2 * f.e * varLocalHeight Y with hν
  have hSubmodBound_3 : Ideal.span {Δ * Y ^ f.e} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hInfinitePlaceBound_6 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w η) ≤
      finrank ℚ F * varLocalHeight l + f.e * (finrank ℚ F * varLocalHeight Y) := by
    have h1 : ∀ w : InfinitePlace F,
        Real.posLog (w η) ≤ Real.posLog (w (l : F)) + f.e * Real.posLog (w (Y : F))⁻¹ := fun w => by
      rw [hη, map_div₀, map_pow, div_eq_mul_inv, ← inv_pow]
      have := posLogPowLe (w (Y : F))⁻¹ f.e
      have := Real.posLog_mul (x := w (l : F)) (y := (w (Y : F))⁻¹ ^ f.e)
      linarith
    have hi : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
    calc _ ≤ ∑ w : InfinitePlace F, ((w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ((w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹)) := Finset.sum_le_sum fun w _ => by
            have := mul_le_mul_of_nonneg_left (h1 w) (Nat.cast_nonneg (α := ℝ) w.mult)
            linarith
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹ := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
            have := sumPlacePosLogLeDegreeMulHeight l
            have := mul_le_mul_of_nonneg_left (sumInversePosLogLeDegreeMulHeight hY0Aux) hi
            linarith
  obtain ⟨n, hn0Aux, hnS, hExpEq_24, hValLeOne⟩ := hP F S (fun v => c v (valIdL v Δ)) (fun v => valIdL v Δ + 1)
      (Ideal.span {Δ * Y ^ f.e}) η ν hSubmodBound_3 (by
        have h1 : ∑ v ∈ S, ((valIdL v Δ + 1 : ℕ) : ℝ) * eNNRealLeMetric v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * eNNRealLeMetric v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v hvAux => ?_
          have h1 : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v hvAux).1
          have h2 : (valIdL v Δ : ℝ) ≤ y v := by exact_mod_cast (hS v hvAux).2.1
          push_cast
          nlinarith [hENNRealGt v]
        have h2 := logNormLeDegreeMulHeight hPowNeMulNeZero_4
        have h3 : varLocalHeight (Δ * Y ^ f.e) ≤ varLocalHeight Δ + f.e * varLocalHeight Y := by
          have := (Arithmetic.AllDegreesForm.FpDual.arithmeticAllDegreesForm_7 F Δ (Y ^ f.e)).1
          have := localHeightPowLe Y f.e
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hd.le
        have h5 := mul_le_mul_of_nonneg_left hPosLog_2 hd.le
        rw [hν]
        nlinarith)
  have hValEqEq_55 : ∀ v ∈ S, valIdL v n = valIdL v Δ := fun v hvAux =>
    orderEqOfCongruence v hn0Aux (hc v (valIdL v Δ)).1 (hc v (valIdL v Δ)).2 (hnS v hvAux)
  have hValEqEq_32 : ∀ v ∉ S, valIdL v Δ + f.e * valIdL v Y ≤ valIdL v n := fun v hvAux => by
    have := (memPrimePowerIffLeOrder v hn0Aux _).1 (hExpEq_24 v hvAux _ (primePowOrderDvdSpan v hPowNeMulNeZero_4))
    rwa [orderEq_2 v hValueNonneg_26 hPowNePowNeZero_17, orderEq_3 v hY0Aux] at this
  have hdivAux : Y ^ f.e ∣ n * l := dvdOfOrdersLe hPowNePowNeZero_17 (mul_ne_zero hn0Aux hAlgNeZero) fun v => by
    rw [orderEq_3 v hY0Aux, orderEq_2 v hn0Aux hAlgNeZero]
    by_cases hvAux : v ∈ S
    · rw [hValEqEq_7 v hvAux]
      have := (hS v hvAux).2.2
      generalize f.e * y v = P at *
      omega
    · have := hValEqEq_32 v hvAux
      generalize f.e * valIdL v Y = P at *
      omega
  obtain ⟨E, hE⟩ := hdivAux
  have hE0 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero hn0Aux hAlgNeZero hE
  have hEord : ∀ v, valIdL v n + valIdL v l = f.e * valIdL v Y + valIdL v E := fun v => by
    have := congrArg (valIdL v) hE
    rwa [orderEq_2 v hn0Aux hAlgNeZero, orderEq_2 v hPowNePowNeZero_17 hE0, orderEq_3 v hY0Aux] at this
  have hTotalDegreeLeE : Δ ∣ E := dvdOfOrdersLe hValueNonneg_26 hE0 fun v => by
    have h1 := hEord v
    by_cases hvAux : v ∈ S
    · rw [hValEqEq_55 v hvAux, hValEqEq_7 v hvAux] at h1
      have := (hS v hvAux).2.2
      generalize f.e * y v = P at *
      omega
    · have := hValEqEq_32 v hvAux
      generalize f.e * valIdL v Y = P at *
      omega
  have hPowBound_105 : Δ ∣ n := dvdOfOrdersLe hValueNonneg_26 hn0Aux fun v => by
    by_cases hvAux : v ∈ S
    · rw [hValEqEq_55 v hvAux]
    · have := hValEqEq_32 v hvAux
      omega
  have hB : 1 ≤ 3 * finrankExp F * Real.exp ν := by
    have : 0 ≤ ν := by
      rw [hν]
      have := valueNonneg_7 Y
      positivity
    have := Real.one_le_exp this
    nlinarith
  have hLogBound_43 : Real.log (3 * finrankExp F * Real.exp ν) = L + ν := by
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hnle : varLocalHeight n ≤ L + ν := by
    rw [← hLogBound_43]
    exact logBound_46 hB fun w =>
      le_trans (le_mul_of_one_le_right (valueNonneg_135 w _) (le_max_left _ _)) (hValLeOne w)
  have hEF : (E : F) = (n : F) * η := by
    have h : ((n * l : 𝓞 F) : F) = ((Y ^ f.e * E : 𝓞 F) : F) := by rw [hE]
    push_cast at h
    rw [hη, mul_div_assoc', eq_div_iff (pow_ne_zero _ edgeAux_8), h]
    ring
  have hEle : varLocalHeight E ≤ L + ν := by
    rw [← hLogBound_43]
    refine logBound_46 hB fun w => le_trans ?_ (hValLeOne w)
    rw [hEF, map_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (valueNonneg_135 w _)
  have hi0Aux : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
  have hprodA : (f.e : ℝ) * varLocalHeight Y ≤ f.e * (L + 2 * θ + varLocalHeight Δ) := mul_le_mul_of_nonneg_left (by linarith) hi0Aux
  have hAddEqMulLeMulOfNonnegLeft : (f.e : ℝ) * (L + varLocalHeight Δ) ≤ f.e * (θ / 32) := mul_le_mul_of_nonneg_left (by linarith) hi0Aux
  have hMulEqMulNonneg_83 : 0 ≤ (f.e : ℝ) * θ := mul_nonneg hi0Aux hValuePos_26
  have hν' : L + ν ≤ (8 * f.e + 9) * θ := by rw [hν]; nlinarith
  refine ⟨![Y, E, n], ?_, fun v hvAux => ⟨hValEqEq_7 v hvAux, hValEqEq_55 v hvAux⟩⟩
  unfold AuxiliaryTriple
  refine ⟨fun k => ?_, ?_⟩
  · rw [hw]
    fin_cases k
    · show Y ≠ 0 ∧ Δ ∣ Y ∧ varLocalHeight Y ≤ ((4 : ℕ) : ℝ) * θ
      refine ⟨hY0Aux, hPosLog_3, ?_⟩
      push_cast
      linarith
    · show E ≠ 0 ∧ Δ ∣ E ∧ varLocalHeight E ≤ ((8 * f.e + 9 : ℕ) : ℝ) * θ
      refine ⟨hE0, hTotalDegreeLeE, ?_⟩
      push_cast
      linarith
    · show n ≠ 0 ∧ Δ ∣ n ∧ varLocalHeight n ≤ ((12 * f.e + 8 : ℕ) : ℝ) * θ
      refine ⟨hn0Aux, hPowBound_105, ?_⟩
      push_cast
      nlinarith
  · show n * linearFormValue f.1 a b = Y ^ f.e * E
    exact hE

end Arithmetic.Flat.One
end
end

section -- P.M07568
open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.Flat.One
open NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain

namespace InfiniteFactorization

variable {F : Type} [Field F] [NumberField F]

/-- 把无穷位绝对值控制在共轭绝对值的最大值以内。 -/
private theorem houseBound (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

/-- 逐个复嵌入验证统一上界，得到对全部共轭的估计。 -/
private theorem houseLeR {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

/-- 对整元的对数大小界取指数，控制它在各无穷位的绝对值。 -/
private theorem placeLeExpOfHeightLe {x : 𝓞 F} {c : ℝ} (h : varLocalHeight x ≤ c) (v : InfinitePlace F) :
    v (x : F) ≤ Real.exp c := by
  unfold varLocalHeight at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (houseBound v _).trans ((le_max_right _ _).trans h)

omit [NumberField F] in
/-- 非零整元的每个共轭都非零，可以对其绝对值取对数。 -/
private theorem valuePos_54 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

/-- 由各无穷位的对数上界和上界的非负性恢复整元的高度界。 -/
private theorem heightLeOfPlaceLogBounds {x : 𝓞 F} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ c) : varLocalHeight x ≤ c := by
  unfold varLocalHeight
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc)
    (houseLeR fun v => (Real.log_le_iff_le_exp (valuePos_54 hx v)).1 (h v))

/-- 在半径的三分之一与半径之间取值，取对数后误差不超过 log 3。 -/
private theorem logBoundsWithinFactorThree {z s : ℝ} (hz : 0 < z) (h : Real.exp s / 3 ≤ z ∧ z ≤ Real.exp s) :
    s - Real.log 3 ≤ Real.log z ∧ Real.log z ≤ s := by
  constructor
  · rw [Real.le_log_iff_exp_le hz, Real.exp_sub, Real.exp_log (by norm_num)]; exact h.1
  · rw [Real.log_le_iff_le_exp hz]; exact h.2

omit [NumberField F] in
/-- 展开无穷位上非零乘积的对数。 -/
private theorem placeLogMul (v : InfinitePlace F) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (v ((x * y : 𝓞 F) : F)) = Real.log (v (x : F)) + Real.log (v (y : F)) := by
  have e : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := by norm_cast
  rw [e, map_mul, Real.log_mul (valuePos_54 hx v).ne' (valuePos_54 hy v).ne']

omit [NumberField F] in
/-- 把幂次作为因子从无穷位的对数中提出。 -/
private theorem placeLogPow (v : InfinitePlace F) (x : 𝓞 F) (n : ℕ) :
    Real.log (v ((x ^ n : 𝓞 F) : F)) = n * Real.log (v (x : F)) := by
  have e : ((x ^ n : 𝓞 F) : F) = (x : F) ^ n := by norm_cast
  rw [e, map_pow, Real.log_pow]

/-- 非零整元的绝对范数至少为一，故各无穷位的加权对数和非负。 -/
private theorem sumPlaceLogsNonneg {l : 𝓞 F} (hl : l ≠ 0) :
    0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) := by
  have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) =
      Real.log (∏ v : InfinitePlace F, v (l : F) ^ v.mult) := by
    rw [Real.log_prod (fun v _ => pow_ne_zero _ (valuePos_54 hl v).ne')]
    exact Finset.sum_congr rfl fun v _ => (Real.log_pow _ _).symm
  have hn : (1 : ℤ) ≤ |Algebra.norm ℤ l| := Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hl)
  have hn' : (1 : ℝ) ≤ |((Algebra.norm ℚ (l : F) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int]; exact_mod_cast hn
  rw [e, InfinitePlace.prod_eq_abs_norm]
  exact Real.log_nonneg (by push_cast; exact hn')

/-- 利用主分式理想中的逼近选定 c 的非零倍数，使各无穷位同时满足指定的上下界。 -/
private theorem infinitePlaceDistinct_3 (hB : NumFieldFractionalIdealCond) {c : 𝓞 F} (hc : c ≠ 0) (T : InfinitePlace F → ℝ)
    (hT : ∀ v, 0 < T v)
    (hsum : finrank ℚ F * (Real.log (3 * finrankExp F) + logNorm c) ≤ ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, c ∣ u ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hμ : 0 < finrankExp F := by linarith [(Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F).2.1]
  have h3μ : (0 : ℝ) < 3 * finrankExp F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * finrankExp F) with hXEq_2
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have hmult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : Ideal.span {c} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hnorm : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) = Real.exp (finrank ℚ F * logNorm c) := by
    have hpos : (0 : ℝ) < |((Algebra.norm ℤ c : ℤ) : ℝ)| :=
      abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
      ← Arithmetic.AllDegreesForm.FpDual.Data.NumFieldNormFinrankCond.logEqFinrank c hc, Real.exp_log hpos]
  have hprodA : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * finrankExp F) := by
      simp only [hXEq_2, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult]
    rw [hnorm, h1, h2]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((Ideal.span {c} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) hN
    (by rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]; exact hprodA)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have hvAux := hw v
    have e1 : finrankExp F * N v = T v / 3 := by simp only [hXEq_2]; field_simp
    have e2 : 3 * finrankExp F * N v = T v := by simp only [hXEq_2]; field_simp
    exact ⟨e1 ▸ hvAux.1, e2 ▸ hvAux.2⟩
  refine ⟨y, Ideal.mem_span_singleton.1 hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

/-- 将三写成二与二分之三的乘积，得到 log 3 ≤ 4/3。 -/
private theorem logThreeLeFourThirds : Real.log 3 ≤ 4 / 3 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have h2 := Real.log_two_lt_d9
  have e : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

end InfiniteFactorization

open InfiniteFactorization in
/-- 取 Y 的目标对数为 ((r−1)θ+log|L|)/r，再选 ΔY^r 的倍数 n。由 nL=Y^r E 得到 E 的高度至多为 2θ，且 log|n| 至少为 (r+1)θ−2r。 -/
theorem constructInfinitePlaceFactors : InfiniteConstruction := by
  intro hB F _ _ x Δ θ a b r j hr hθ hb
  obtain ⟨⟨-, hAlgNeZero⟩, ⟨-, -, hΔ, hInfinitePlace_28⟩, ⟨-, hll⟩, -⟩ := hb
  have hl : linearFormValue j a b ≠ 0 := hAlgNeZero j
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hμ : 2 ≤ finrankExp F := (Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F).2.1
  have hLogEqLogNonneg_77 : 0 ≤ Real.log (3 * finrankExp F) := Real.log_nonneg (by linarith)
  have hLogNonnegEq_2 : 0 ≤ varLocalHeight Δ := Real.log_nonneg (le_max_left _ _)
  have hValuePos_26 : 0 ≤ θ := by linarith
  have hL : ∀ v : InfinitePlace F, Real.log (v ((linearFormValue j a b : 𝓞 F) : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (valuePos_54 hl v)).2 (placeLeExpOfHeightLe (hll j) v)
  have hUnivEqLog := sumPlaceLogsNonneg hl
  have hmult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hArithEq_2 := Arithmetic.AllDegreesForm.FpDual.Data.finrankFinrankPos_5 F Δ Δ hΔ hΔ
  have realAux_36 : Real.log 3 ≤ 4 / 3 := logThreeLeFourThirds
  have hLamDistinct : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set s : InfinitePlace F → ℝ := fun v => (((r : ℝ) - 1) * θ + Real.log (v ((linearFormValue j a b : 𝓞 F) : F))) / r
    with hs
  have hrs : ∀ v : InfinitePlace F, (r : ℝ) * s v = ((r : ℝ) - 1) * θ + Real.log (v ((linearFormValue j a b : 𝓞 F) : F)) := fun v => by
    simp only [hs]; field_simp
  have hMinLeIffE : ∀ v : InfinitePlace F, s v ≤ θ := fun v => by
    have := hrs v; have := hL v; nlinarith
  obtain ⟨Y, hPosLog_3, hY0Aux, hYbEqLam⟩ := infinitePlaceDistinct_3 hB hΔ (fun v => Real.exp (s v)) (fun v => Real.exp_pos _) (by
    simp only [Real.log_exp]
    have e : ∀ v : InfinitePlace F, (v.mult : ℝ) * s v =
        ((v.mult : ℝ) * (((r : ℝ) - 1) * θ) + (v.mult : ℝ) * Real.log (v ((linearFormValue j a b : 𝓞 F) : F))) / r :=
      fun v => by simp only [hs]; ring
    rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, hmult,
      le_div_iff₀ (by linarith)]
    have hX : Real.log (3 * finrankExp F) + logNorm Δ ≤ θ / 32 := by linarith [hArithEq_2.2.1]
    have h1 : (Real.log (3 * finrankExp F) + logNorm Δ) * r ≤ ((r : ℝ) - 1) * θ := by
      nlinarith [mul_nonneg (sub_nonneg.2 hX) (by linarith : (0 : ℝ) ≤ r),
        mul_nonneg hValuePos_26 (by linarith : (0 : ℝ) ≤ 31 * r / 32 - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hd.le])
  have hLogEq_207 : ∀ v : InfinitePlace F, s v - Real.log 3 ≤ Real.log (v (Y : F)) ∧ Real.log (v (Y : F)) ≤ s v :=
    fun v => logBoundsWithinFactorThree (valuePos_54 hY0Aux v) (hYbEqLam v)
  have hCBoundEq : varLocalHeight Y ≤ θ := heightLeOfPlaceLogBounds hY0Aux hValuePos_26 fun v => (hLogEq_207 v).2.trans (hMinLeIffE v)
  have hc0 : Δ * Y ^ r ≠ 0 := mul_ne_zero hΔ (pow_ne_zero _ hY0Aux)
  have hNLePow_3 := Arithmetic.AllDegreesForm.FpDual.Data.finrankFinrankPos_5 F Δ (Y ^ r) hΔ (pow_ne_zero _ hY0Aux)
  have hArithEq_8 := Arithmetic.AllDegreesForm.FpDual.Data.finrankFinrankPos_5 F Y Y hY0Aux hY0Aux
  obtain ⟨n, hcnAux, hn0Aux, hnb⟩ := infinitePlaceDistinct_3 hB hc0
    (fun _ => Real.exp (((r : ℝ) + 1) * θ - r * Real.log 3)) (fun _ => Real.exp_pos _) (by
      simp only [Real.log_exp, ← Finset.sum_mul, hmult]
      rw [hNLePow_3.2.2.1, hArithEq_8.2.2.2.1 r]
      have h2 : (r : ℝ) * Real.log 3 ≤ r * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h3 : (r : ℝ) * logNorm Y ≤ r * θ := mul_le_mul_of_nonneg_left (hArithEq_8.2.1.trans hCBoundEq) (by linarith)
      have hinAux : Real.log (3 * finrankExp F) + (logNorm Δ + r * logNorm Y) ≤
          ((r : ℝ) + 1) * θ - r * Real.log 3 := by linarith [hArithEq_2.2.1]
      exact mul_le_mul_of_nonneg_left hinAux hd.le)
  have naturalAux_40 : ∀ v : InfinitePlace F, ((r : ℝ) + 1) * θ - r * Real.log 3 - Real.log 3 ≤ Real.log (v (n : F)) ∧
      Real.log (v (n : F)) ≤ ((r : ℝ) + 1) * θ - r * Real.log 3 :=
    fun v => logBoundsWithinFactorThree (valuePos_54 hn0Aux v) (hnb v)
  obtain ⟨ε, rfl⟩ := hcnAux
  have hε0 : ε ≠ 0 := right_ne_zero_of_mul hn0Aux
  set E : 𝓞 F := Δ * ε * linearFormValue j a b with hE
  have hE0 : E ≠ 0 := mul_ne_zero (mul_ne_zero hΔ hε0) hl
  have hrel : Δ * Y ^ r * ε * linearFormValue j a b = Y ^ r * E := by rw [hE]; ring
  have hLogEqBy_93 : ∀ v : InfinitePlace F, Real.log (v (E : F)) ≤ 2 * θ := by
    intro v
    have h := congrArg (fun z : 𝓞 F => Real.log (v (z : F))) hrel
    rw [placeLogMul v hn0Aux hl, placeLogMul v (pow_ne_zero _ hY0Aux) hE0, placeLogPow] at h
    have h4 := mul_le_mul_of_nonneg_left (hLogEq_207 v).1 (by linarith : (0 : ℝ) ≤ r)
    have := hrs v
    have := (naturalAux_40 v).2
    linarith
  have hw : FactorIndex.heightWeight ((j, none) : FactorIndex r) = ![1, 2, r + 1] := rfl
  have he : FactorIndex.e ((j, none) : FactorIndex r) = r := rfl
  refine ⟨![Y, E, Δ * Y ^ r * ε], ⟨fun i => ?_, ?_⟩, fun v => ⟨?_, ?_⟩⟩
  · rw [hw]
    fin_cases i
    · exact ⟨hY0Aux, hPosLog_3, by simpa using hCBoundEq⟩
    · exact ⟨hE0, (show Δ ∣ E from ⟨ε * linearFormValue j a b, by rw [hE]; ring⟩), by simpa using heightLeOfPlaceLogBounds hE0 (by linarith) hLogEqBy_93⟩
    · refine ⟨hn0Aux, (show Δ ∣ Δ * Y ^ r * ε from ⟨Y ^ r * ε, by ring⟩), ?_⟩
      have := heightLeOfPlaceLogBounds hn0Aux (by nlinarith : 0 ≤ ((r : ℝ) + 1) * θ) fun v =>
        (naturalAux_40 v).2.trans (by nlinarith)
      simpa using this
  · show Δ * Y ^ r * ε * linearFormValue j a b = Y ^ (FactorIndex.e ((j, none) : FactorIndex r)) * E
    rw [he, hrel]
  · show (r : ℝ) * Real.log (v (Y : F)) ≤ _
    have := mul_le_mul_of_nonneg_left (hLogEq_207 v).2 (by linarith : (0 : ℝ) ≤ r)
    linarith [hrs v]
  · show _ ≤ Real.log (v ((Δ * Y ^ r * ε : 𝓞 F) : F))
    have := (naturalAux_40 v).1
    nlinarith [mul_le_mul_of_nonneg_left realAux_36 (by linarith : (0 : ℝ) ≤ r + 1)]

end Arithmetic.Flat.One
end
end

section -- P.M41253
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.One
open NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
open Arithmetic.Flat.SlopeTwoReduction.NumFieldHeightOneSpectrum_6 (ordNonneg minLeValEq valuationEqEq_6 multiplicityEqLog valuationEqEqLog logEqInfinitePlace_3
  houseBound addBound_88 subLeMax)

namespace LocalHeightSums
variable {F : Type} [Field F] [NumberField F]

/-- 用两次比较从三个有限位重数中选取最大者的下标。 -/
def maxOrderIndex (o : Fin 3 → ℕ) : Fin 3 :=
  if o 1 ≤ o 0 then (if o 2 ≤ o 0 then 0 else 2) else (if o 2 ≤ o 1 then 1 else 2)

/-- 用两次比较从三个无穷位绝对值中选取最小者的下标。 -/
def minPlaceValueIndex (V : Fin 3 → ℝ) : Fin 3 :=
  if V 0 ≤ V 1 then (if V 0 ≤ V 2 then 0 else 2) else (if V 1 ≤ V 2 then 1 else 2)

/-- 按比较结果分情况，验证所选重数等于三项最大值。 -/
theorem orderAtMaxIndex (o : Fin 3 → ℕ) : o (maxOrderIndex o) = max (o 0) (max (o 1) (o 2)) := by
  unfold maxOrderIndex
  split_ifs <;> omega

/-- 第一项一次型的值为 b。 -/
theorem linearFormZero {R : Type} [CommRing R] (a b : R) : linearFormValue 0 a b = b := by simp [linearFormValue, down]

/-- 第二项一次型的值为 b−a。 -/
theorem linearFormOne {R : Type} [CommRing R] (a b : R) : linearFormValue 1 a b = b - a := by simp [linearFormValue, down]

/-- 第三项一次型的值为 b+a。 -/
theorem linearFormTwo {R : Type} [CommRing R] (a b : R) : linearFormValue 2 a b = b + a := by simp [linearFormValue, down]

/-- 乘积对应主理想的乘积，素理想重数相加。 -/
theorem orderEq_2 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valIdL v (x * y) = valIdL v x + valIdL v y := by
  unfold valIdL
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  rw [Ideal.span_singleton_mul_span_singleton]
  exact FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top)
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy)

/-- 整环中的常数二嵌入数域后仍为二。 -/
theorem coeTwoInNumberField : ((2 : 𝓞 F) : F) = 2 := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat]

/-- 每个无穷位均将常数二的绝对值取为二。 -/
theorem placeOfTwo (w : InfinitePlace F) : w (2 : F) = 2 := by
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

/-- 把 P ≤ 2 exp θ 与 P² ≤ 8AB 的对数界相加，控制三倍的 log P。 -/
theorem tripleLogLeOfProductBound {P A B θ : ℝ} (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (h1 : P ≤ 2 * Real.exp θ)
    (h2 : P * P ≤ 8 * (A * B)) : 3 * Real.log P ≤ Real.log A + Real.log B + θ + 4 := by
  have e1 : Real.log (2 * Real.exp θ) = Real.log 2 + θ := by
    rw [Real.log_mul two_ne_zero (Real.exp_pos θ).ne', Real.log_exp]
  have e2 : Real.log (8 * (A * B)) = 3 * Real.log 2 + (Real.log A + Real.log B) := by
    rw [Real.log_mul (by norm_num) (mul_pos hA hB).ne', Real.log_mul hA.ne' hB.ne',
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have e3A : Real.log (P * P) = 2 * Real.log P := by rw [Real.log_mul hP.ne' hP.ne']; ring
  have l1 := Real.log_le_log hP h1
  have l2A := Real.log_le_log (mul_pos hP hP) h2
  have h := Real.log_two_lt_d9
  rw [e1] at l1
  rw [e2, e3A] at l2A
  linarith

/-- 分别用 3A 和 2B 控制 P，得到平方的上界 8AB。 -/
theorem squareLeEightMul {P A B : ℝ} (hP : 0 ≤ P) (hA : P ≤ 3 * A) (hB : P ≤ 2 * B) : P * P ≤ 8 * (A * B) := by
  have hA0Aux : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have h := mul_le_mul hA hB hP (by linarith)
  have e : 3 * A * (2 * B) = 6 * (A * B) := by ring
  nlinarith [mul_nonneg hA0Aux hB0]

/-- 扣除绝对值最小项的对数，改以 θ 代替。由三个一次型间的三角不等式，所得和同时控制分式的高度并且至多为 3θ。 -/
theorem threeFormLogBounds (V : Fin 3 → ℝ) (θ : ℝ) (hV : ∀ i, 0 < V i) (h0 : 2 * V 0 ≤ V 1 + V 2)
    (h1 : V 1 ≤ 2 * V 0 + V 2) (h2 : V 2 ≤ 2 * V 0 + V 1) (hθ : ∀ i, V i ≤ Real.exp θ) :
    3 * Real.log (max (V 1) (2 * V 0)) ≤
      Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (minPlaceValueIndex V))) + 4 ∧
    Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (minPlaceValueIndex V))) ≤ 3 * θ := by
  have hl : ∀ i, Real.log (V i) ≤ θ := fun i => (Real.log_le_iff_le_exp (hV i)).2 (hθ i)
  have hP : 0 < max (V 1) (2 * V 0) := lt_max_of_lt_left (hV 1)
  have e0 := hθ 0
  have e1 := hθ 1
  have hE := Real.exp_pos θ
  have hPe : max (V 1) (2 * V 0) ≤ 2 * Real.exp θ := max_le (by linarith) (by linarith)
  have analyticAtA := hl 0
  have l1 := hl 1
  have l2A := hl 2
  have p0 := hV 0
  have p1 := hV 1
  have p2 := hV 2
  unfold minPlaceValueIndex
  split_ifs with c1 c2 c3A <;> (try push Not at *) <;>
    first
    | (have k := tripleLogLeOfProductBound hP p2 p1 hPe (squareLeEightMul hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := tripleLogLeOfProductBound hP p0 p1 hPe (squareLeEightMul hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := tripleLogLeOfProductBound hP p2 p0 hPe (squareLeEightMul hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)

end LocalHeightSums

open LocalHeightSums in
/-- 对三个一次型用乘积公式，把有限位最大重数与无穷位最小值对应的对数差合并。分别由根基与 Δ 的主理想范数控制有限位支撑及其附加重数。 -/
theorem combineLocalHeightSums : LocalHeightSums := by
  classical
  intro F _ _ x Δ θ a b hB
  obtain ⟨hx2, hl⟩ := hB.eq
  have hb : b ≠ 0 := by simpa [linearFormZero] using hl 0
  have hp : b - a ≠ 0 := by simpa [linearFormOne] using hl 1
  have hc : b + a ≠ 0 := by simpa [linearFormTwo] using hl 2
  have h2 : (2 : 𝓞 F) ≠ 0 := two_ne_zero
  have hq : (2 * b : 𝓞 F) ≠ 0 := mul_ne_zero h2 hb
  have hCardEq_5 : ((2 * b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hq
  have hx : x = ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
    rw [eq_div_iff hCardEq_5, ← hx2]
    push_cast [coeTwoInNumberField]
    ring
  subst hx
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hmn : ∀ w : InfinitePlace F, (0 : ℝ) ≤ w.mult := fun w => Nat.cast_nonneg _
  have hz : 2 * b * (b - a) * (b + a) ≠ 0 := mul_ne_zero (mul_ne_zero hq hp) hc
  have hI : Ideal.span {2 * b * (b - a) * (b + a)} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨T, yMemT⟩ : ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ v, v ∈ T ↔ 2 * b * (b - a) * (b + a) ∈ v.asIdeal :=
    ⟨(Ideal.finite_factors hI).toFinset, fun v => by
      rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
  have hHeightOneSpectrumAsIdeal_6 : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∈ v.asIdeal → v ∈ T := fun v h =>
    (yMemT v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h)))
  have hHeightOneSpectrumAsIdeal_2 : ∀ v : HeightOneSpectrum (𝓞 F), 2 * b ∈ v.asIdeal → v ∈ T := fun v h =>
    (yMemT v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have hHeightOneSpectrumAsIdeal_5 : ∀ v : HeightOneSpectrum (𝓞 F), b ∈ v.asIdeal → v ∈ T := fun v h =>
    hHeightOneSpectrumAsIdeal_2 v (Ideal.mul_mem_left _ _ h)
  have hHeightOneSpectrumAsIdeal_4 : ∀ v : HeightOneSpectrum (𝓞 F), b - a ∈ v.asIdeal → v ∈ T := fun v h =>
    (yMemT v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have hHeightOneSpectrumAsIdeal_3 : ∀ v : HeightOneSpectrum (𝓞 F), b + a ∈ v.asIdeal → v ∈ T := fun v h =>
    (yMemT v).2 (Ideal.mul_mem_left _ _ h)
  have submodSubmod_2 : ∀ z : 𝓞 F, z ≠ 0 → (∀ v : HeightOneSpectrum (𝓞 F), z ∈ v.asIdeal → v ∈ T) →
      ∑ v ∈ T, (valIdL v z : ℝ) * eNNRealLeMetric v = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) :=
    fun z hz hzT => (valuationEqEqLog hz T hzT).trans (logEqInfinitePlace_3 hz)
  have hSubmodSubmodEq_12 := submodSubmod_2 b hb hHeightOneSpectrumAsIdeal_5
  have hSubmodSubmodEq_7 := submodSubmod_2 (b - a) hp hHeightOneSpectrumAsIdeal_4
  have hSubmodSubmodEq_5 := submodSubmod_2 (b + a) hc hHeightOneSpectrumAsIdeal_3
  have hValEqEqLog : ∑ v ∈ T, (valIdL v (2 : 𝓞 F) : ℝ) * eNNRealLeMetric v = d * Real.log 2 := by
    rw [submodSubmod_2 2 h2 hHeightOneSpectrumAsIdeal_6, ← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [coeTwoInNumberField, placeOfTwo]
  have hwq : ∀ w : InfinitePlace F, w ((2 * b : 𝓞 F) : F) = 2 * w ((b : 𝓞 F) : F) := fun w => by
    rw [show ((2 * b : 𝓞 F) : F) = 2 * ((b : 𝓞 F) : F) by push_cast [coeTwoInNumberField]; ring, map_mul, placeOfTwo]
  have hpos : ∀ (w : InfinitePlace F) (z : 𝓞 F), z ≠ 0 → 0 < w (z : F) := fun w z hz =>
    w.pos_iff.mpr (by exact_mod_cast hz)
  have HH : d * AbcStatement.ht (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) +
      Real.log (Ideal.absNorm (Ideal.span {b - a, 2 * b})) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F))) := by
    have hunitAux_7 := Arithmetic.F.finrankCastPos_2 F (b - a) (2 * b) hq
    unfold Arithmetic.F.logNorm at hunitAux_7
    rw [logEqInfinitePlace_3 hq] at hunitAux_7
    rw [hunitAux_7, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : max 1 (w (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F))) =
        max (w ((b - a : 𝓞 F) : F)) (w ((2 * b : 𝓞 F) : F)) / w ((2 * b : 𝓞 F) : F) := by
      rw [map_div₀, ← max_div_div_right (hpos w _ hq).le, div_self (hpos w _ hq).ne', max_comm]
    rw [← mul_add, e, Real.log_div (lt_max_of_lt_right (hpos w _ hq)).ne' (hpos w _ hq).ne', hwq]
    ring
  have hspanA : Ideal.span {b - a, 2 * b} ≠ ⊥ := by
    intro h
    have hm : 2 * b ∈ Ideal.span {b - a, 2 * b} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hm
    exact hq hm
  have BinFm := multiplicityEqLog hspanA T
    (fun v hvAux => hHeightOneSpectrumAsIdeal_2 v ((Ideal.dvd_iff_le.mp hvAux) (Ideal.subset_span (by simp))))
  have hmult : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {b - a, 2 * b}) = min (valIdL v (b - a)) (valIdL v (2 * b)) := by
    intro v
    have h1 : Ideal.span {b - a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have h3 : Ideal.span {2 * b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Ideal.span_insert, HeightOneSpectrum.multiplicity_sup v h1 h3]
    rfl
  simp only [hmult] at BinFm
  have hvx : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = v.intValuation (b - a) / v.intValuation (2 * b) ∧
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) =
        v.intValuation (b + a) / v.intValuation (2 * b) := by
    intro v
    have e : ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1 = ((-(b + a) : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
      rw [div_sub_one hCardEq_5]
      congr 1
      push_cast [coeTwoInNumberField]
      ring
    rw [e, map_div₀, map_div₀]
    refine ⟨?_, ?_⟩ <;>
      simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
  have cardAux_125 : ∀ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) → v ∈ T := by
    intro v hvAux
    by_contra hvT
    have h := mt (yMemT v).2 hvT
    have h3 : b + a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
    have h1 : b - a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
    have h0 : 2 * b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
    rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h0 h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    rw [e1, e2, h0, h1, h3, div_one] at hvAux
    simp at hvAux
  have hunit : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = 1 →
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) = 1 →
      valIdL v (b - a) = valIdL v (2 * b) ∧ valIdL v (b + a) = valIdL v (2 * b) := by
    intro v h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    have hqv : v.intValuation (2 * b) ≠ 0 := v.intValuation_ne_zero _ hq
    rw [e1, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hp,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h1
    rw [e2, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hc,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h3
    unfold valIdL
    omega
  have hordAux : ∀ v : HeightOneSpectrum (𝓞 F),
      valIdL v (linearFormValue (maxOrderIndex fun i => valIdL v (linearFormValue i a b)) a b) = max (valIdL v b) (max (valIdL v (b - a)) (valIdL v (b + a))) ∧
      valIdL v (2 * b) = valIdL v 2 + valIdL v b ∧
      min (valIdL v (b - a)) (valIdL v (b + a)) ≤ valIdL v (2 * b) ∧
      min (valIdL v (2 * b)) (valIdL v (b - a)) ≤ valIdL v (b + a) ∧
      min (valIdL v (2 * b)) (valIdL v (b + a)) ≤ valIdL v (b - a) := by
    intro v
    refine ⟨?_, orderEq_2 v h2 hb, ?_, ?_, ?_⟩
    · have h := orderAtMaxIndex (fun i => valIdL v (linearFormValue i a b))
      simp only [linearFormZero, linearFormOne, linearFormTwo] at h
      exact h
    · have h := minLeValEq v hp hc (by rw [show b - a + (b + a) = 2 * b by ring]; exact hq)
      rwa [show b - a + (b + a) = 2 * b by ring] at h
    · have h := minLeValEq v hq (neg_ne_zero.mpr hp) (by rw [show 2 * b + -(b - a) = b + a by ring]; exact hc)
      rwa [valuationEqEq_6, show 2 * b + -(b - a) = b + a by ring] at h
    · have h := minLeValEq v hq (neg_ne_zero.mpr hc) (by rw [show 2 * b + -(b + a) = b - a by ring]; exact hp)
      rwa [valuationEqEq_6, show 2 * b + -(b + a) = b - a by ring] at h
  set S := T.filter (fun v => v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
    v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) with hSdef
  refine ⟨S, fun v => maxOrderIndex fun i => valIdL v (linearFormValue i a b),
    fun w => minPlaceValueIndex fun i => w ((linearFormValue i a b : 𝓞 F) : F), ?_⟩
  dsimp only
  have hprime : ∀ v ∈ T,
      (valIdL v b : ℝ) * eNNRealLeMetric v + (valIdL v (b - a) : ℝ) * eNNRealLeMetric v + (valIdL v (b + a) : ℝ) * eNNRealLeMetric v ≤
        (if v ∈ S then (valIdL v (linearFormValue (maxOrderIndex fun i => valIdL v (linearFormValue i a b)) a b) : ℝ) * eNNRealLeMetric v else 0) +
        3 * (((min (valIdL v (b - a)) (valIdL v (2 * b)) : ℕ) : ℝ) * eNNRealLeMetric v) + (valIdL v (2 : 𝓞 F) : ℝ) * eNNRealLeMetric v ∧
      (if v ∈ S then (valIdL v (linearFormValue (maxOrderIndex fun i => valIdL v (linearFormValue i a b)) a b) : ℝ) * eNNRealLeMetric v else 0) ≤
        (valIdL v b : ℝ) * eNNRealLeMetric v + (valIdL v (b - a) : ℝ) * eNNRealLeMetric v + (valIdL v (b + a) : ℝ) * eNNRealLeMetric v := by
    intro v hvAux
    obtain ⟨hM, hu, u1, primrecGtUnpair, wittVec⟩ := hordAux v
    have hm := ordNonneg v
    by_cases hvSImpl : v ∈ S
    · rw [ite_eq_left hvSImpl]
      have n1 : valIdL v b + valIdL v (b - a) + valIdL v (b + a) ≤
          valIdL v (linearFormValue (maxOrderIndex fun i => valIdL v (linearFormValue i a b)) a b) +
            3 * min (valIdL v (b - a)) (valIdL v (2 * b)) + valIdL v (2 : 𝓞 F) := by
        rw [hM]; omega
      have n2A : valIdL v (linearFormValue (maxOrderIndex fun i => valIdL v (linearFormValue i a b)) a b) ≤
          valIdL v b + valIdL v (b - a) + valIdL v (b + a) := by
        rw [hM]; omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      have r2 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n2A) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1 r2
      constructor <;> linarith
    · rw [ite_eq_right hvSImpl]
      rw [hSdef, Finset.mem_filter, not_and, not_or, not_not, not_not] at hvSImpl
      obtain ⟨e1, e2⟩ := hvSImpl hvAux
      obtain ⟨f1, f2⟩ := hunit v e1 e2
      have n1 : valIdL v b + valIdL v (b - a) + valIdL v (b + a) ≤
          3 * min (valIdL v (b - a)) (valIdL v (2 * b)) + valIdL v (2 : 𝓞 F) := by
        omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1
      have q1A : (0 : ℝ) ≤ (valIdL v b : ℝ) * eNNRealLeMetric v := mul_nonneg (Nat.cast_nonneg _) hm
      have q2A : (0 : ℝ) ≤ (valIdL v (b - a) : ℝ) * eNNRealLeMetric v := mul_nonneg (Nat.cast_nonneg _) hm
      have q3A : (0 : ℝ) ≤ (valIdL v (b + a) : ℝ) * eNNRealLeMetric v := mul_nonneg (Nat.cast_nonneg _) hm
      constructor <;> linarith
  have hLogEq_10 : ∑ v ∈ T, (if v ∈ S then (valIdL v (linearFormValue (maxOrderIndex fun i => valIdL v (linearFormValue i a b)) a b) : ℝ) * eNNRealLeMetric v
      else 0) = ∑ v ∈ S, (valIdL v (linearFormValue (maxOrderIndex fun i => valIdL v (linearFormValue i a b)) a b) : ℝ) * eNNRealLeMetric v := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp (hSdef ▸ h)).1, h⟩⟩
  have K1 := Finset.sum_le_sum fun v hvAux => (hprime v hvAux).1
  have K2 := Finset.sum_le_sum fun v hvAux => (hprime v hvAux).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at K1 K2
  rw [hLogEq_10] at K1 K2
  have hOverBd : ∀ w : InfinitePlace F,
      3 * ((w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F)))) ≤
        (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((linearFormValue (minPlaceValueIndex fun i => w ((linearFormValue i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) +
        4 * (w.mult : ℝ) ∧
      (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((linearFormValue (minPlaceValueIndex fun i => w ((linearFormValue i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) ≤
        3 * θ * (w.mult : ℝ) := by
    intro w
    have t0 : w ((2 * b : 𝓞 F) : F) ≤ w ((b - a : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((2 * b : 𝓞 F) : F) = ((b - a : 𝓞 F) : F) + ((b + a : 𝓞 F) : F) by push_cast [coeTwoInNumberField]; ring]
      exact addBound_88 w _ _
    have t1 : w ((b - a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((b - a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b + a : 𝓞 F) : F) by push_cast [coeTwoInNumberField]; ring]
      exact subLeMax w _ _
    have t2 : w ((b + a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b - a : 𝓞 F) : F) := by
      rw [show ((b + a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b - a : 𝓞 F) : F) by push_cast [coeTwoInNumberField]; ring]
      exact subLeMax w _ _
    rw [hwq] at t0 t1 t2
    have hV : ∀ i, 0 < (fun i => w ((linearFormValue i a b : 𝓞 F) : F)) i := fun i => hpos w _ (hl i)
    have hθ : ∀ i, (fun i => w ((linearFormValue i a b : 𝓞 F) : F)) i ≤ Real.exp θ := fun i =>
      ((houseBound w _).trans (le_max_right 1 _)).trans
        ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).1 (hB.le.2 i))
    have s0 : 2 * (fun i => w ((linearFormValue i a b : 𝓞 F) : F)) 0 ≤
        (fun i => w ((linearFormValue i a b : 𝓞 F) : F)) 1 + (fun i => w ((linearFormValue i a b : 𝓞 F) : F)) 2 := by
      simp only [linearFormZero, linearFormOne, linearFormTwo]; exact t0
    have s1 : (fun i => w ((linearFormValue i a b : 𝓞 F) : F)) 1 ≤
        2 * (fun i => w ((linearFormValue i a b : 𝓞 F) : F)) 0 + (fun i => w ((linearFormValue i a b : 𝓞 F) : F)) 2 := by
      simp only [linearFormZero, linearFormOne, linearFormTwo]; exact t1
    have s2 : (fun i => w ((linearFormValue i a b : 𝓞 F) : F)) 2 ≤
        2 * (fun i => w ((linearFormValue i a b : 𝓞 F) : F)) 0 + (fun i => w ((linearFormValue i a b : 𝓞 F) : F)) 1 := by
      simp only [linearFormZero, linearFormOne, linearFormTwo]; exact t2
    obtain ⟨k1A, k2A⟩ := threeFormLogBounds (fun i => w ((linearFormValue i a b : 𝓞 F) : F)) θ hV s0 s1 s2 hθ
    simp only [linearFormZero, linearFormOne, linearFormTwo] at k1A k2A
    have m1 := mul_le_mul_of_nonneg_left k1A (hmn w)
    have prodEqMul := mul_le_mul_of_nonneg_left k2A (hmn w)
    constructor <;> linarith
  have L1 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (hOverBd w).1
  have L2 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (hOverBd w).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at L1 L2
  rw [hsum] at L1 L2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Real.log_two_lt_d9
    have hDPos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
    have h' : d * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left (by linarith) hDPos.le
    linarith
  · linarith
  · have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}.Finite :=
      T.finite_toSet.subset fun v hvAux => cardAux_125 v hvAux
    have hSmallRadical : d * AbcStatement.logarithmicRadical (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) =
        ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
          v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
      have hd0Aux : d ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
      unfold AbcStatement.logarithmicRadical
      rw [← hd, mul_comm, div_mul_cancel₀ _ hd0Aux]
      rfl
    rw [hSmallRadical, finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hvAux => ?_) (fun v _ _ => ordNonneg v)
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp (hSdef ▸ hvAux)).2
  · have hΔ : Δ ≠ 0 := hB.mem.2.2.1
    have hIdealDistinct_11 : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨U, memU⟩ : ∃ U : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, v ∈ U ↔ Δ ∈ v.asIdeal :=
      ⟨(Ideal.finite_factors hIdealDistinct_11).toFinset, fun v => by
        rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
    calc ∑ v ∈ S, (valIdL v Δ : ℝ) * eNNRealLeMetric v ≤ ∑ v ∈ S ∪ U, (valIdL v Δ : ℝ) * eNNRealLeMetric v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (ordNonneg v))
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (Δ : F)) :=
          (valuationEqEqLog hΔ _ (fun v h => Finset.mem_union_right _ ((memU v).2 h))).trans (logEqInfinitePlace_3 hΔ)
      _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * varLocalHeight Δ :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (hpos w Δ hΔ) ((houseBound w _).trans (le_max_right 1 _))) (hmn w)
      _ = d * varLocalHeight Δ := by rw [← Finset.sum_mul, hsum]

end Arithmetic.Flat.One
end
end
