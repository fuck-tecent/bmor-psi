import Conjectures.Goldbach.AlreadSlopeTwo.SlopeTwoReduction3
import Conjectures.Goldbach.AlreadSlopeTwo.WittVectorReduction
import Conjectures.Goldbach.AlreadSlopeTwo.PrimeReduction
import Conjectures.Goldbach.AlreadSlopeTwo.SlopeTwoReduction4
import Conjectures.Goldbach.AlreadSlopeTwo.FieldInequality3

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

/-! 迭代多项式的消失条件，寻找使零空间中各式同时消失的素数。 在维特坐标的幺幂变换下比较纤维内的距离、内积与相对指数。 对整系数剪切变换取平均，控制互素条件与阿拉凯洛夫次数的变化。 -/

section -- P.M64616
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.ExpBd.HtsPminTheory
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
/-- 求出 J ^ ((m : ℝ) / 20) 的等价表达式。 -/ theorem powEq_259 {J : ℝ} (hJA : 0 ≤ J) (m : ℕ) : J ^ ((m : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJA]; congr 1; ring
/-- 逐步推得 SmBd S Z a y e' p m'。 -/ theorem unfoldMulLeMulOfNonnegRight {A : AGG} {d : ArakDeg A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (S : PrimesPmin d n)
    {Z : σ → sm16} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p m m' : ℝ}
    (h : SmBd S Z a y e p m) (he : e ≤ e') (hm : m ≤ m') : SmBd S Z a y e' p m' := by
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHt8 E hE => (hq P hP logHt8 E hE).trans he⟩
/-- 利用单调性证明 F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) 等条件。 -/ theorem sEval {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (b C : ℕ)
    (J t X : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ)
    (hN : PowSqLe S b J t) (hB : LogScale n b C S.c₀ J t) (hClBallMem : 0 ≤ X) (algebraicClosureAux_18 : X ≤ t)
    (ha : ∑ x, (a x : ℝ) ≤ X ^ 3) (hk0Aux : 0 < k) (real48 : (k : ℝ) ≤ X ^ 9) (hH : (H : ℝ) ≤ X ^ 10)
    (hρ : (ρ : ℝ) ≤ X ^ (b + 16)) (hD : d.D y ≤ J ^ (5 / 4 : ℝ)) (htsAux : ht s ≤ J ^ (3 / 2 : ℝ))
    (hENNRealGt : eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) ≤ n * S.κ)
    (hfin : d.D (F.rHBd s) ≤ F.suppLeUniv S + (k * ρ : ℝ) ^ 2 * ht s)
    (hrep : ∀ T : ℝ, ht s + Real.log (H + 1) ≤ T → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin → SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.rHBd s)
        ((k * e + √(4 * (k * ρ) * S.η)) / k + √(2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j))
          + S.srScale2 k (∑ x, (a x : ℝ))) / k)) (p - π') (m + 4 * (k * ρ) * F.suppLeUniv S / S.η + 2 * (k + 1) * T)) :
    F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.rHBd s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.rHBd s) (e + 1 + S.lam * √(n / k)) (p - π') (m + J ^ 5) := by
  have hByEq_5 : (20 : ℝ) ≤ J := hB.hJBound
  have hJ0Aux : (0 : ℝ) ≤ J := by linarith
  have hLog12 : (20 : ℝ) ≤ t := by
    have h1 := hB.hPowBd14.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have ht0Aux : (0 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ) with starProjectionAux
  have hu0 : 0 ≤ u := Real.rpow_nonneg hJ0Aux _
  have hpowA : ∀ j : ℕ, J ^ ((j : ℝ) / 20) = u ^ j := fun j => powEq_259 hJ0Aux j
  have formallyUnramifiedAux_5 : J = u ^ 20 := by rw [← hpowA 20]; norm_num
  have hLogEqLogLeSubOneOfPos : J ^ (5 / 4 : ℝ) = u ^ 25 := by rw [← hpowA 25]; norm_num
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← hpowA 30]; norm_num
  have hPowEq_382 : J ^ (1 / 10 : ℝ) = u ^ 2 := by rw [← hpowA 2]; norm_num
  have hJ2 : J ^ 2 = u ^ 40 := by rw [formallyUnramifiedAux_5]; ring
  have isCM4 : J ^ 5 = u ^ 100 := by rw [formallyUnramifiedAux_5]; ring
  have hValueNeZero_34 : J ^ 10 = u ^ 200 := by rw [formallyUnramifiedAux_5]; ring
  have hbig : t ^ (10 * (b + 30)) ≤ u ^ 20 := by rw [← formallyUnramifiedAux_5]; exact hB.hPowLeJ_3
  have htbAux : t ^ (b + 30) ≤ u ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ u ^ 20 := hbig
        _ = (u ^ 2) ^ 10 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have htu : t ^ 25 ≤ u := by
    have hb20 : 20 ≤ b := hB.hBBd2
    have h1 : (t ^ 25) ^ 20 ≤ u ^ 20 := by
      calc (t ^ 25) ^ 20 = t ^ 500 := by ring
        _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Aux (by omega)
        _ ≤ u ^ 20 := hbig
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have httAux : ∀ j : ℕ, j ≤ 25 → t ^ j ≤ u := fun j hj => (pow_le_pow_right₀ ht1Aux hj).trans htu
  have hLeAddSelfEq : (20 : ℝ) ≤ u := by
    have := httAux 1 (by norm_num); rw [pow_one] at this; linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hIdealGtElim : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have hUnderEq : ∀ j : ℕ, X ^ j ≤ t ^ j := fun j => pow_le_pow_left₀ hClBallMem algebraicClosureAux_18 j
  have hMatrixEq_3 : (0 : ℝ) ≤ k := k.cast_nonneg
  have kAux : (0 : ℝ) ≤ ρ := ρ.cast_nonneg
  have hH0 : (0 : ℝ) ≤ H := H.cast_nonneg
  have hku : (k : ℝ) ≤ u := real48.trans ((hUnderEq 9).trans (httAux 9 (by norm_num)))
  have valuationAeval : (H : ℝ) ≤ u := hH.trans ((hUnderEq 10).trans (httAux 10 (by norm_num)))
  have hau : ∑ x, (a x : ℝ) ≤ u := ha.trans ((hUnderEq 3).trans (httAux 3 (by norm_num)))
  have sqrt22 : (k : ℝ) * ρ ≤ u ^ 2 := by
    calc (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) := mul_le_mul (real48.trans (hUnderEq 9)) (hρ.trans (hUnderEq (b + 16))) kAux (by positivity)
      _ = t ^ (b + 25) := by ring
      _ ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1Aux (by omega)
      _ ≤ u ^ 2 := htbAux
  have hP0 : (0 : ℝ) ≤ (k : ℝ) * ρ := by positivity
  have hValueNonneg_53 : 0 ≤ Real.log (2 * H * (k * ρ)) := by
    have := Real.log_natCast_nonneg (2 * H * (k * ρ)); push_cast at this; exact this
  have hlg : Real.log (2 * H * (k * ρ)) ≤ 2 * u * u ^ 2 := by
    calc Real.log (2 * H * (k * ρ)) ≤ 2 * H * (k * ρ) := Real.log_le_self (by positivity)
      _ ≤ 2 * u * u ^ 2 := by gcongr
  have hc₀ : S.c₀ * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ)) ≤ 2 * u ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_right hN.c₀ (mul_nonneg (sq_nonneg ((k : ℝ) * ρ)) hValueNonneg_53)
    have h2 : t ^ 2 * (((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ))) ≤ u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) := by
      gcongr
      exact httAux 2 (by norm_num)
    have h3 : u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) = 2 * u ^ 8 := by ring
    linarith
  have hAddBound_22 : (k : ℝ) * d.D y ≤ u ^ 26 := by
    calc (k : ℝ) * d.D y ≤ k * u ^ 25 := mul_le_mul_of_nonneg_left (hD.trans hLogEqLogLeSubOneOfPos.le) hMatrixEq_3
      _ ≤ u * u ^ 25 := mul_le_mul_of_nonneg_right hku (by positivity)
      _ = u ^ 26 := by ring
  have hCardEq_17 : F.suppLeUniv S ≤ u ^ 30 := by
    unfold Datum.suppLeUniv
    have a1 := hIdealGtElim 26 29 (by norm_num)
    have a2 := hIdealGtElim 8 29 (by norm_num)
    have a3 : 3 * u ^ 29 ≤ u ^ 30 := by
      have : u ^ 30 = u * u ^ 29 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have coeff52 : F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) := h32 ▸ hCardEq_17
  have hts' : ht s ≤ u ^ 30 := h32 ▸ htsAux
  have hSLeUniv : d.D (F.rHBd s) ≤ J ^ 2 := by
    rw [hJ2]
    have h1 : ((k : ℝ) * ρ) ^ 2 * ht s ≤ (u ^ 2) ^ 2 * u ^ 30 := by
      calc ((k : ℝ) * ρ) ^ 2 * ht s ≤ ((k : ℝ) * ρ) ^ 2 * u ^ 30 := mul_le_mul_of_nonneg_left hts' (sq_nonneg _)
        _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    have h2 : (u ^ 2) ^ 2 * u ^ 30 = u ^ 34 := by ring
    have a1 := hIdealGtElim 30 39 (by norm_num)
    have a2 := hIdealGtElim 34 39 (by norm_num)
    have a3 : 2 * u ^ 39 ≤ u ^ 40 := by
      have : u ^ 40 = u * u ^ 39 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hMulEq_55 : ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by rw [hPowEq_382]; push_cast; exact sqrt22
  have hu2 : 20 * u ≤ u ^ 200 := by
    have : 20 * u ≤ u * u := mul_le_mul_of_nonneg_right hLeAddSelfEq hu0
    have h2 := hIdealGtElim 2 200 (by norm_num)
    calc 20 * u ≤ u * u := this
      _ = u ^ 2 := by ring
      _ ≤ u ^ 200 := h2
  have hpmAux : (u ^ 200 : ℝ) ≤ S.pmin := by rw [← hValueNeZero_34]; exact hN.pmin
  have hp1 : 2 * k + 8 ≤ S.pmin := by
    have : ((2 * k + 8 : ℕ) : ℝ) ≤ S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hp2 : 2 * H < S.pmin := by
    have : ((2 * H : ℕ) : ℝ) < S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hR := hrep _ le_rfl ⟨hp1, hp2⟩
  refine ⟨coeff52, hSLeUniv, hMulEq_55, unfoldMulLeMulOfNonnegRight S hR ?_ ?_⟩
  ·
    have hkAux : (0 : ℝ) < k := Nat.cast_pos.mpr hk0Aux
    have hk1Aux : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk0Aux
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, formallyUnramifiedAux_5, inv_pow, ← pow_mul]
    have hr : √(4 * (k * ρ) * S.η) ≤ 1 := by
      rw [Real.sqrt_le_one, hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have := hIdealGtElim 3 40 (by norm_num)
      have : 4 * u ^ 2 ≤ u ^ 3 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hδ : ((k : ℝ) * e + √(4 * (k * ρ) * S.η)) / k ≤ e + 1 := by
      rw [div_le_iff₀ hkAux]
      have h1 : (e + 1) * (k : ℝ) = k * e + k := by ring
      rw [h1]
      linarith only [hr, hk1Aux]
    obtain ⟨-, hκκ', -, hκ'⟩ := hN.zilberHeights
    obtain ⟨-, hcb⟩ := hN.srScale2 k (∑ x, (a x : ℝ)) (hku.trans (by rw [formallyUnramifiedAux_5]; simpa using hIdealGtElim 1 20 (by norm_num)))
      (Finset.sum_nonneg fun x _ => (a x).coe_nonneg) (hau.trans (by rw [formallyUnramifiedAux_5]; simpa using hIdealGtElim 1 20 (by norm_num)))
    have hL2 : (0 : ℝ) ≤ (S.lam : ℝ) ^ 2 := sq_nonneg _
    have hn0Aux : (0 : ℝ) ≤ n := n.cast_nonneg
    have hltA : 0 ≤ (n : ℝ) * (S.lam : ℝ) ^ 2 := mul_nonneg hn0Aux hL2
    have hc1 : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
      gcongr; nlinarith only [hLog12]
    have hc2Aux : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hκκ'.trans hκ') hn0Aux
    have hμ : 2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.srScale2 k (∑ x, (a x : ℝ)))
        ≤ (S.lam : ℝ) ^ 2 * n := by
      linarith only [hENNRealGt, hcb, hc1, hc2Aux, hltA]
    have hsq : √(2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j))
          + S.srScale2 k (∑ x, (a x : ℝ))) / k) ≤ S.lam * √(n / k) := by
      calc _ ≤ √((S.lam : ℝ) ^ 2 * n / k) := Real.sqrt_le_sqrt (by gcongr)
        _ = √((S.lam : ℝ) ^ 2 * (n / k)) := by rw [mul_div_assoc]
        _ = S.lam * √(n / k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (S.lam.coe_nonneg)]
    linarith only [hδ, hsq]
  ·
    rw [isCM4]
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, formallyUnramifiedAux_5, inv_pow, ← pow_mul]
    have h1 : 4 * ((k : ℝ) * ρ) * F.suppLeUniv S / S.η ≤ 4 * u ^ 72 := by
      rw [hη, div_inv_eq_mul]
      calc 4 * ((k : ℝ) * ρ) * F.suppLeUniv S * u ^ 40 ≤ 4 * ((k : ℝ) * ρ) * u ^ 30 * u ^ 40 := by gcongr
        _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
        _ = 4 * u ^ 72 := by ring
    have diffExp : Real.log ((H : ℝ) + 1) ≤ H := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity); linarith only [this]
    have hT : ht s + Real.log ((H : ℝ) + 1) ≤ 2 * u ^ 30 := by
      have := hIdealGtElim 1 30 (by norm_num); rw [pow_one] at this; linarith only [this, hts', diffExp, valuationAeval]
    have h2 : 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 8 * u ^ 31 := by
      calc 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 2 * ((k : ℝ) + 1) * (2 * u ^ 30) := by gcongr
        _ ≤ 2 * (u + u) * (2 * u ^ 30) := by gcongr
        _ = 8 * u ^ 31 := by ring
    have a1 := hIdealGtElim 72 99 (by norm_num)
    have a2 := hIdealGtElim 31 99 (by norm_num)
    have a3 : 12 * u ^ 99 ≤ u ^ 100 := by
      have : u ^ 100 = u * u ^ 99 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [hLeAddSelfEq]) (by positivity)
    linarith only [h1, h2, a1, a2, a3]
end Arithmetic.E.PminBigOperatorsTheory.ExpBd.HtsPminTheory
end
end

section -- P.M44601
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeNeZeroCond_65 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ),
    BaseSubmodZModBotData ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (j : Fin n) (N N' s : WittVectorSubfieldCarrier p), LocU (fun ω α => Z α ω) → IsFrame w → IsUnit (N - N') →
      (APF.RMA.box (ξ Z (matrixAux_190 N w) (arithmeticAllDegreesForm_4 j)) (ξ Z (matrixAux_190 N' w) (arithmeticAllDegreesForm_4 j))) = ξ Z (matrixAux_190 s w) (arithmeticAllDegreesForm_10 j)
/-- 规定半径所需满足的全称条件。 -/ def PrimeNeZeroCond_76 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ),
    BaseSubmodZModBotData ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (j : Fin n), LocU (fun ω α => Z α ω) → IsFrame w →
      radius (ξ Z w (arithmeticAllDegreesForm_4 j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      cPair (ξ Z w (arithmeticAllDegreesForm_4 j)) (ξ Z w (arithmeticAllDegreesForm_10 j)) = 2 * radius (ξ Z w (arithmeticAllDegreesForm_4 j)) ^ 2 - κ ∧
      cPair (ξ Z w (arithmeticAllDegreesForm_10 j)) (ξ Z w (arithmeticAllDegreesForm_10 j)) + 4 * radius (ξ Z w (arithmeticAllDegreesForm_4 j)) ^ 2 -
        4 * cPair (ξ Z w (arithmeticAllDegreesForm_4 j)) (ξ Z w (arithmeticAllDegreesForm_10 j)) = 2 * κ
/-- 要求 dist h ((c + 2) • z) ≤ √(2 * κ)。 -/ def PrimeNeZeroCond_74 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * radius z ^ 2 - κ ≤ cPair h z → dist h V ≤ c * radius z → cPair z V = 2 * radius z ^ 2 - κ →
    cPair V V + 4 * radius z ^ 2 - 4 * cPair z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)
/-- 规定半径所需满足的全称条件。 -/ def PrimeNeZeroCond_62 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ),
    BaseSubmodZModBotData ζ ξ κ → SubmodZModCond_15 ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0) (s : WittVectorSubfieldCarrier p),
      LocU (fun ω α => Z α ω) → IsFrame w → Function.Injective (fun v => (N v : ZMod p)) → (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * radius (ξ Z (matrixAux_190 s w) (arithmeticAllDegreesForm_4 j)) ^ 2 - κ ≤
        cPair (evalE7 p (fun v => oneCl (N v : ZMod p)) (fun v => c v • ξ Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j))
          (onePointSubfield_2 s)) (ξ Z (matrixAux_190 s w) (arithmeticAllDegreesForm_4 j))
/-- 要求以 ∑ v : Fin k, radius (u v.succ.succ) 为上界。 -/ def PrimeNeZeroCond_70 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F)
    (s : WittVectorSubfieldCarrier p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) (APF.RMA.box (u 0) (u 1)) ≤ ∑ v : Fin k, radius (u v.succ.succ)
/-- 要求满足 PrimeNeZeroCond_50。 -/
def ArithAllDegreesFormCond_69 : Prop := PrimeNeZeroCond_65 → PrimeNeZeroCond_76 → PrimeNeZeroCond_74 → PrimeNeZeroCond_62 → PrimeNeZeroCond_70 → PrimeNeZeroCond_50
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M69446
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_65
variable {p : ℕ} [Fact p.Prime]
/-- 根据条件分段定义 matrixAux_559。 -/
def matrixAux_559 {A : Type} (a b c d : WittVectorSubfieldCarrier p) (w : Matrix Bool A (WittVectorSubfieldCarrier p)) : Matrix Bool A (WittVectorSubfieldCarrier p) :=
  fun α l => if α then c * w false l + d * w true l else a * w false l + b * w true l
/-- 逐点验证 matrixAux_190 t w = matrixAux_559 1 t 0 1 w。 -/
theorem matrixEq_767 {A : Type} (t : WittVectorSubfieldCarrier p) (w : Matrix Bool A (WittVectorSubfieldCarrier p)) : matrixAux_190 t w = matrixAux_559 1 t 0 1 w := by
  funext α l
  cases α <;> simp [matrixAux_190, matrixAux_83, matrixAux_559]
/-- 逐点验证 IsFrame (matrixAux_559 a b c d w)。 -/
theorem matrixAux_550 {A : Type} {w : Matrix Bool A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) {a b c d : WittVectorSubfieldCarrier p}
    (h : IsUnit (a * d - b * c)) : IsFrame (matrixAux_559 a b c d w) := by
  have h0 : a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0 ≠ 0 := by
    have := (h.map (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p))).ne_zero
    simpa [map_sub, map_mul] using this
  unfold IsFrame at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have key := hw (fun α => if α then g true * d.coeff 0 + g false * b.coeff 0
      else g true * c.coeff 0 + g false * a.coeff 0) (by
    funext l
    have := congr_fun hg l
    simp only [Fintype.sum_bool, matrixAux_559, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false] at this ⊢
    linear_combination this)
  have k1A := key true
  have k2A := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at k1A k2A
  intro α
  cases α
  · have e : g false * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination d.coeff 0 * k2A - c.coeff 0 * k1A
    exact (mul_eq_zero.mp e).resolve_right h0
  · have e : g true * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination a.coeff 0 * k1A - b.coeff 0 * k2A
    exact (mul_eq_zero.mp e).resolve_right h0
variable {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ} {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}
/-- 化简后得到 ξ Z M a = ξ Z M' a。 -/
theorem hMPowZeroEq (hξ : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) {M M' : Matrix Bool A (WittVectorSubfieldCarrier p)}
    (hM : IsFrame M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : WittVectorSubfieldCarrier p) (hαγ : α ≠ γ)
    (hlev : ∀ m, subMemL (fun i => a (α, i)) m ≤ subMemL (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.mvPDvdEval Z M a α γ 0 χ hαγ hZImpl hM (fun m => by simpa using hlev m)
  simpa only [pow_zero, one_mul] using this.symm
/-- 证明 ξ Z M' a = ξ Z M a。 -/ theorem hMUnitEq (hξ : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) {M M' : Matrix Bool A (WittVectorSubfieldCarrier p)}
    (hM : IsFrame M) (a : Bool × Fin n → ℝ≥0) (u : Bool → WittVectorSubfieldCarrier p) (hu : ∀ α, IsUnit (u α))
    (hM' : M' = Matrix.of fun α l => u α * M α l) : ξ Z M' a = ξ Z M a := by
  subst hM'
  exact hξ.unit Z M a u hZImpl hM hu
/-- 分情况证明subMemL的比较关系。 -/ theorem subMembershipBound_6 (j : Fin n) (m : ℕ) :
    subMemL (fun i => arithmeticAllDegreesForm_4 j (true, i)) m ≤ subMemL (fun i => arithmeticAllDegreesForm_4 j (false, i)) m := by
  have hr : subMemL (fun i => arithmeticAllDegreesForm_4 j (false, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
    unfold subMemL arithmeticAllDegreesForm_4
    rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
    simp
  rw [hr]
  unfold subMemL arithmeticAllDegreesForm_4
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun i _ => by simp; omega)]
    exact zero_le
  · rw [Fintype.sum_eq_single (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin n) (fun i hi => ?_)]
    · simp only
      split_ifs <;> first | rfl | exact zero_le | omega
    · have : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
      simp [this]
/-- 逐点验证ξ的等式。 -/ theorem matrixEq_803 (hξ : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) {w : Matrix Bool A (WittVectorSubfieldCarrier p)}
    (hw : IsFrame w) (j : Fin n) {N N' : WittVectorSubfieldCarrier p} (h : IsUnit (N' - N)) :
    ξ Z (matrixAux_190 N w) (arithmeticAllDegreesForm_4 j) = ξ Z (matrixAux_559 1 N 1 N' w) (arithmeticAllDegreesForm_4 j) := by
  set χ : WittVectorSubfieldCarrier p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have hIsUnitEqUnit : IsUnit χ := h.unit⁻¹.isUnit
  rw [matrixEq_767]
  calc ξ Z (matrixAux_559 1 N 0 1 w) (arithmeticAllDegreesForm_4 j) = ξ Z (matrixAux_559 1 N χ (χ * N') w) (arithmeticAllDegreesForm_4 j) :=
        hMPowZeroEq (M := matrixAux_559 1 N 0 1 w) hξ hZImpl (matrixAux_550 hw (by simp)) _ true false χ (by decide)
          (subMembershipBound_6 j) (by
            funext α l
            cases α
            · simp [matrixAux_559, Matrix.updateRow_apply]
            · simp [matrixAux_559, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (matrixAux_559 1 N 1 N' w) (arithmeticAllDegreesForm_4 j) :=
        hMUnitEq (M := matrixAux_559 1 N 1 N' w) hξ hZImpl (matrixAux_550 hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [hIsUnitEqUnit])
          (by
            funext α l
            cases α
            · simp [matrixAux_559]
            · simp [matrixAux_559]
              ring)
/-- 逐点验证ξ的等式。 -/ theorem matrixEq_536 (hξ : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) {w : Matrix Bool A (WittVectorSubfieldCarrier p)}
    {N N' : WittVectorSubfieldCarrier p} (hM : IsFrame (matrixAux_559 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (matrixAux_559 1 N' 1 N w) a = ξ Z (matrixAux_559 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (matrixAux_559 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩ (fun q => a (!q.1, q.2)) hZImpl hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (matrixAux_559 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id = matrixAux_559 1 N' 1 N w := by
    funext α l
    cases α <;> simp [matrixAux_559]
  rw [hsub]
  congr 1
  funext q
  simp
/-- 逐点验证左端表达式等于 arithmeticAllDegreesForm_10 j。 -/ theorem addEq_396 (j : Fin n) :
    (arithmeticAllDegreesForm_4 j + fun q => arithmeticAllDegreesForm_4 j (!q.1, q.2)) = arithmeticAllDegreesForm_10 j := by
  funext q
  rcases q with ⟨α, i⟩
  cases α <;> simp [arithmeticAllDegreesForm_4, arithmeticAllDegreesForm_10, add_comm]
/-- 逐点验证ξ的等式。 -/ theorem matrixEq_679 (hξ : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) {w : Matrix Bool A (WittVectorSubfieldCarrier p)}
    (hw : IsFrame w) (j : Fin n) {N N' : WittVectorSubfieldCarrier p} (h : IsUnit (N' - N)) (s : WittVectorSubfieldCarrier p) :
    ξ Z (matrixAux_559 1 N 1 N' w) (arithmeticAllDegreesForm_10 j) = ξ Z (matrixAux_190 s w) (arithmeticAllDegreesForm_10 j) := by
  rw [matrixEq_767]
  calc ξ Z (matrixAux_559 1 N 1 N' w) (arithmeticAllDegreesForm_10 j) = ξ Z (matrixAux_559 1 N 0 (N' - N) w) (arithmeticAllDegreesForm_10 j) :=
        hMPowZeroEq (M := matrixAux_559 1 N 1 N' w) hξ hZImpl (matrixAux_550 hw (by convert h using 1; ring)) _ true
          false (-1) (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [matrixAux_559, Matrix.updateRow_apply]
            · simp [matrixAux_559, Matrix.updateRow_apply]
              ring)
    _ = ξ Z (matrixAux_559 1 N 0 1 w) (arithmeticAllDegreesForm_10 j) := hMUnitEq (M := matrixAux_559 1 N 0 1 w) hξ hZImpl (matrixAux_550 hw (by simp)) _
          (fun α => if α then N' - N else 1) (fun α => by cases α <;> simp [h]) (by
            funext α l
            cases α
            · simp [matrixAux_559]
            · simp [matrixAux_559])
    _ = ξ Z (matrixAux_559 1 s 0 1 w) (arithmeticAllDegreesForm_10 j) :=
        hMPowZeroEq (M := matrixAux_559 1 N 0 1 w) hξ hZImpl (matrixAux_550 hw (by simp)) _ false true (s - N)
          (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [matrixAux_559, Matrix.updateRow_apply]
              ring
            · simp [matrixAux_559, Matrix.updateRow_apply])
end PrimeNeZeroCond_65
open PrimeNeZeroCond_65 in
/-- 改写后证明条件 PrimeNeZeroCond_65。 -/ theorem isUnitNeg : PrimeNeZeroCond_65 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j N N' s hZImpl hw h
  have h' : IsUnit (N' - N) := by simpa using h.neg
  have hM : IsFrame (matrixAux_559 1 N 1 N' w) := matrixAux_550 hw (by convert h' using 1; ring)
  rw [matrixEq_803 hξ hZImpl hw j h', matrixEq_803 hξ hZImpl hw j h, matrixEq_536 hξ hZImpl hM, ← hξ.add Z _ _ _ hZImpl hM, addEq_396, matrixEq_679 hξ hZImpl hw j h' s]
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M29035
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_76
variable {n : ℕ}
/-- 用和式定义 extIffAux_2。 -/ def extIffAux_2 (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * cardEqT Bool n κ x y * b y
/-- 以 fun x => if x = q then 1 else 0 定义此量。 -/ def extIffAux_3 (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0
/-- 求出 extIffAux_2 κ (a + a') b 的等价表达式。 -/ theorem addEq_592 (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    extIffAux_2 κ (a + a') b = extIffAux_2 κ a b + extIffAux_2 κ a' b := by
  simp only [extIffAux_2, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
/-- 求出 extIffAux_2 κ a (b + b') 的等价表达式。 -/ theorem addEq_223 (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    extIffAux_2 κ a (b + b') = extIffAux_2 κ a b + extIffAux_2 κ a b' := by
  simp only [extIffAux_2, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
/-- 化简后得到左端表达式等于 cardEqT Bool n κ q r。 -/ theorem applyIteNNRealEq (κ : ℝ) (q r : Bool × Fin n) :
    extIffAux_2 κ (extIffAux_3 q) (extIffAux_3 r) = cardEqT Bool n κ q r := by
  simp only [extIffAux_2, extIffAux_3, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
/-- 逐点验证左端表达式等于 extIffAux_3 (false, ⟨0, h⟩)。 -/ theorem extIffEq (h : 0 < n) : arithmeticAllDegreesForm_4 (⟨0, h⟩ : Fin n) = extIffAux_3 (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_4, extIffAux_3, Fin.ext_iff]
/-- 逐点验证和的等式。 -/ theorem addEq_575 {k : ℕ} (h : k + 1 < n) :
    arithmeticAllDegreesForm_4 (⟨k + 1, h⟩ : Fin n) = extIffAux_3 (false, ⟨k + 1, h⟩) + extIffAux_3 (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_4, extIffAux_3, Fin.ext_iff]
/-- 逐点验证和的等式。 -/ theorem addEq_395 (h : 0 < n) :
    arithmeticAllDegreesForm_10 (⟨0, h⟩ : Fin n) = extIffAux_3 (false, ⟨0, h⟩) + extIffAux_3 (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_10, extIffAux_3, Fin.ext_iff]
/-- 逐点验证和的等式。 -/ theorem addEq_569 {k : ℕ} (h : k + 1 < n) :
    arithmeticAllDegreesForm_10 (⟨k + 1, h⟩ : Fin n) = (extIffAux_3 (false, ⟨k + 1, h⟩) + extIffAux_3 (true, ⟨k + 1, h⟩)) +
      (extIffAux_3 (false, ⟨k, by omega⟩) + extIffAux_3 (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_10, extIffAux_3, Fin.ext_iff]
end PrimeNeZeroCond_76
open PrimeNeZeroCond_76 in
/-- 改写后证明条件 PrimeNeZeroCond_76。 -/ theorem keyMatrix : PrimeNeZeroCond_76 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j hZImpl hw
  have key : ∀ a b, cPair (ξ Z w a) (ξ Z w b) = extIffAux_2 κ a b := fun a b => hξ.gram Z w a b hZImpl hw
  rw [← matEqPow, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [extIffEq hj, addEq_395 hj]
    simp only [addEq_592, addEq_223, applyIteNNRealEq]
    simp [cardEqT]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [addEq_575 hj, addEq_569 hj]
    simp only [addEq_592, addEq_223, applyIteNNRealEq]
    simp [cardEqT]
    exact ⟨by ring, by ring, by ring⟩
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M59810
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_62
variable {p : ℕ} [Fact p.Prime] [NeZero p]
omit [NeZero p] in
/-- 逐点验证 IsFrame (matrixAux_190 t w)。 -/
theorem matrixAux_297 {A : Type} (t : WittVectorSubfieldCarrier p) {w : Matrix Bool A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) : IsFrame (matrixAux_190 t w) := by
  unfold IsFrame at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (matrixAux_190 t w α l).coeff 0 = (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [matrixAux_190, matrixAux_83, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have bindEqAdd := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := bindEqAdd false
  have h1 := bindEqAdd true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1
/-- 改写后证明subMemL的比较关系。 -/ theorem subMembershipEq_24 {n : ℕ} (j : Fin n) (l : ℕ) :
    subMemL (fun i => arithmeticAllDegreesForm_4 j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold subMemL arithmeticAllDegreesForm_4
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp
/-- 分情况证明和的比较关系。 -/ theorem subMembershipEqAdd_3 {n : ℕ} (j : Fin n) (l : ℕ) :
    subMemL (fun i => arithmeticAllDegreesForm_4 j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold subMemL arithmeticAllDegreesForm_4
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have hNeA : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [hNeA]
/-- 分情况证明SubMem的等式。 -/ theorem falseEqTrueGt {n : ℕ} (j : Fin n) :
    SubMem (fun i => arithmeticAllDegreesForm_4 j (false, i)) fun i => arithmeticAllDegreesForm_4 j (true, i) := by
  intro l
  rw [subMembershipEq_24, subMembershipEq_24, subMembershipEqAdd_3]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
/-- 利用外延性证明差的等式。 -/ theorem subEq_169 {n : ℕ} (j : Fin n) (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (false, i)) - Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (true, i)) = κ := by
  have hX : Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold Ultralimits.eNNRealLeMetric arithmeticAllDegreesForm_4
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (true, i)) = (j : ℕ) * κ := by
    unfold Ultralimits.eNNRealLeMetric arithmeticAllDegreesForm_4
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have hNeA : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [hNeA]
  rw [hX, hY]; ring
/-- 改写后证明半径的等式。 -/ theorem gramHwEq {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}
    (hR : BaseSubmodZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n))
    {w w' : Matrix Bool A (WittVectorSubfieldCarrier p)} (j : Fin n) (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w) (hw' : IsFrame w') :
    radius (ξ Z w (arithmeticAllDegreesForm_4 j)) = radius (ξ Z w' (arithmeticAllDegreesForm_4 j)) := by
  have h := hR.gram Z w (arithmeticAllDegreesForm_4 j) (arithmeticAllDegreesForm_4 j) hZImpl hw
  have h' := hR.gram Z w' (arithmeticAllDegreesForm_4 j) (arithmeticAllDegreesForm_4 j) hZImpl hw'
  rw [ZeroSpace.matEqPow] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ZeroSpace.valNN _) (ZeroSpace.valNN _) two_ne_zero).1 h
/-- 改写后证明 dist (c • x) x = (1 - c) * radius x。 -/ theorem distEqMul_4 {X : Type*} [MetricSpace X] [RMA X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * radius x := by
  have h := RMA.dist_smul_smul_eq_abs_sub c 1 x
  rw [one_smul] at h
  rw [h, RMA.radius, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring
end PrimeNeZeroCond_62
open PrimeNeZeroCond_62 in
/-- 化简后得到条件 PrimeNeZeroCond_62。 -/ theorem injInjective_3 : PrimeNeZeroCond_62 := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s hZImpl hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (arithmeticAllDegreesForm_4 j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j)) s hZImpl hw inj
    (fun _ => falseEqTrueGt j) hN hs
  have dualAux_3 : ∀ t : WittVectorSubfieldCarrier p, radius (ξ Z (matrixAux_190 t w) (arithmeticAllDegreesForm_4 j)) = radius (ξ Z w (arithmeticAllDegreesForm_4 j)) :=
    fun t => gramHwEq hR Z j hZImpl (matrixAux_297 t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, subEq_169]
  change _ = ∑ v, radius (ξ Z w (arithmeticAllDegreesForm_4 j)) * (radius (ξ Z w (arithmeticAllDegreesForm_4 j)) -
    dist (c v • ξ Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j)) (ξ Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j))) - κ
  simp only [distEqMul_4 (hc _), dualAux_3, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M36033
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace ArithAllDegreesFormCond_69
variable {p : ℕ} [Fact p.Prime] {A : Type}
/-- 化简后得到系数的等式。 -/ theorem matrixEqCoeff_8 (t : WittVectorSubfieldCarrier p) (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (α : Bool) (l : A) :
    (matrixAux_190 t w α l).coeff 0 = (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [matrixAux_190, matrixAux_83, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
/-- 逐点验证 IsFrame (matrixAux_190 t w)。 -/ theorem matrixAux_297 (t : WittVectorSubfieldCarrier p) {w : Matrix Bool A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) :
    IsFrame (matrixAux_190 t w) := by
  unfold IsFrame at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, matrixEqCoeff_8] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption
/-- 改写后证明关于维特向量的断言。 -/ theorem isUnitAux_20 {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : WittVectorSubfieldCarrier p) - (b : WittVectorSubfieldCarrier p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (ResGeo.PFC p) (a : ZMod p) = algebraMap (ZMod p) (ResGeo.PFC p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (ResGeo.PFC p)).injective e'
end ArithAllDegreesFormCond_69
open ArithAllDegreesFormCond_69
/-- 逐步推得条件 ArithAllDegreesFormCond_69。 -/ theorem hunitDist : ArithAllDegreesFormCond_69 := by
  intro sigma5 fderivAux_19 hclosedAux_3 argumentAux_14 hunitAux_11 p _ _ W n ζ ξ κ _ _ _ _ hSubMemIdeal extAux_5 A _ _ Z w j k N c s hZImpl hw hinj hunit
    hc0 hc1 hcle
  show dist (evalE7 p (fun v => oneCl (N v : ZMod p)) (fun v => c v • ξ Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j))
      (onePointSubfield_2 s)) ((∑ v, c v) • ξ Z (matrixAux_190 s w) (arithmeticAllDegreesForm_4 j)) ≤ √(2 * κ)
  have hframe : ∀ t : WittVectorSubfieldCarrier p, IsFrame (matrixAux_190 t w) := fun t => matrixAux_297 t hw
  have sqrtLog_7 : ∀ v, radius (ξ Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j)) =
      radius (ξ Z (matrixAux_190 s w) (arithmeticAllDegreesForm_4 j)) := by
    intro v
    have h1 := (fderivAux_19 p W n ζ ξ κ hSubMemIdeal Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) j hZImpl (hframe _)).1
    have h2 := (fderivAux_19 p W n ζ ξ κ hSubMemIdeal Z (matrixAux_190 s w) j hZImpl (hframe s)).1
    exact (pow_left_inj₀ (RMA.valNN _) (RMA.valNN _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, contMap⟩ := fderivAux_19 p W n ζ ξ κ hSubMemIdeal Z (matrixAux_190 s w) j hZImpl (hframe s)
  have hNeA : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have pair27 := sigma5 p W n ζ ξ κ hSubMemIdeal Z w j (N 0) (N 1) s hZImpl hw (isUnitAux_20 hNeA)
  have hspecHineq := hunitAux_11 p W k N (fun v => c v • ξ Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j)) s hinj
  simp only [hc0, hc1, one_smul, pair27, RMA.val3, sqrtLog_7] at hspecHineq
  rw [← Finset.sum_mul] at hspecHineq
  have hPolyMembership := argumentAux_14 p W n ζ ξ κ hSubMemIdeal extAux_5 Z w j (k + 2) N c s hZImpl hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have hMinEqCard : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [hMinEqCard] at hPolyMembership
  rw [hsum]
  exact hclosedAux_3 p W _ _ _ _ κ hPolyMembership (by exact_mod_cast hspecHineq) g2 contMap
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M91549
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
/-- 逐步推得左端表达式等于 (APF.RMA.box a b)。 -/ private theorem evalEqCons {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) : evalE7 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = (APF.RMA.box a b) := by
  classical
  have h01Aux : N 0 ≠ N 1 := hN.ne (by simp)
  unfold evalE7
  refine (ResGeo.offRangeEq p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (ResGeo.injInjEq p _ s h01Aux).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl
/-- 给出 dist (evalE7 p N z s) (evalE7 p N z' s) 的上界。 -/ private theorem distBound_164 {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) : dist (evalE7 p N z s) (evalE7 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold evalE7
  refine (ResGeo.distBd8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]
/-- 逐步推得条件 PrimeNeZeroCond_70。 -/ theorem injectiveZMod_4 : PrimeNeZeroCond_70 := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => oneCl (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have pair27 := evalEqCons W hK (u 0) (u 1) (onePointSubfield_2 s)
  calc dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) (APF.RMA.box (u 0) (u 1))
      = dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s))
          (evalE7 p (fun v => oneCl (N v : ZMod p)) u' (onePointSubfield_2 s)) := by rw [pair27]
    _ ≤ ∑ v, dist (u v) (u' v) := distBound_164 W hK u u' _
    _ = ∑ v : Fin k, RMA.radius (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', RMA.radius]
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M76711
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF RMA
namespace PrimeNeZeroCond_74
variable {X : Type*} [MetricSpace X] [RMA X] [CAT0 X]
/-- 用多项式估计证明 dist h (APF.RMA.box (c • z) V) ≤ 0。 -/ theorem distNonpos_2 {h z V : X} {c : ℝ≥0} {κ : ℝ} (botAux_2 : (c + 2) * radius z ^ 2 - κ ≤ cPair h z)
    (hDistLeMul : dist h V ≤ c * radius z) (hzV : cPair z V = 2 * radius z ^ 2 - κ) : dist h (APF.RMA.box (c • z) V) ≤ 0 := by
  have hy := matBd h (c • z) V
  rw [matE2] at hy
  have hn := powEqMat (c • z) V
  rw [val3, mat4] at hn
  have hsq : dist h V ^ 2 ≤ (c * radius z) ^ 2 := pow_le_pow_left₀ dist_nonneg hDistLeMul 2
  rw [intIoi] at hsq
  have hd := intIoi h (APF.RMA.box (c • z) V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (APF.RMA.box (c • z) V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := (APF.RMA.box (c • z) V))]
/-- 改写后证明 dist V ((2 : ℝ≥0) • z) = √(2 * κ)。 -/ theorem distEqMul_6 {z V : X} {κ : ℝ} (hVV : cPair V V + 4 * radius z ^ 2 - 4 * cPair z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := intIoi V ((2 : ℝ≥0) • z)
  rw [val3, matE2, ← matEqPow, matE V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← hVV]
  ring_nf
/-- 以 dist V ((2 : ℝ≥0) • z) 为上界。 -/ theorem distBound_163 (z V : X) (c : ℝ≥0) : dist (APF.RMA.box (c • z) V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← add5 c 2 z]
  simpa using distBd (c • z) V (c • z) ((2 : ℝ≥0) • z)
end PrimeNeZeroCond_74
/-- 逐步推得条件 PrimeNeZeroCond_74。 -/ theorem distDistTriangle : PrimeNeZeroCond_74 := by
  intro p _ _ W h z V c κ botAux_2 hDistLeMul hzV hVV
  calc dist h ((c + 2) • z) ≤ dist h (APF.RMA.box (c • z) V) + dist (APF.RMA.box (c • z) V) ((c + 2) • z) := dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) := (add_le_add) (PrimeNeZeroCond_74.distNonpos_2 botAux_2 hDistLeMul hzV) (PrimeNeZeroCond_74.distBound_163 z V c)
    _ = √(2 * κ) := by rw [zero_add, PrimeNeZeroCond_74.distEqMul_6 hVV]
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M67265
namespace Arithmetic.AllDegreesForm
/-- 由 hunitDist 推出 PrimeNeZeroCond_50。 -/ theorem hunitDistKeyMatrix : PrimeNeZeroCond_50 :=
  ModuleRealization.SaturatedFil.hunitDist ModuleRealization.SaturatedFil.isUnitNeg ModuleRealization.SaturatedFil.keyMatrix ModuleRealization.SaturatedFil.distDistTriangle
    ModuleRealization.SaturatedFil.injInjective_3 ModuleRealization.SaturatedFil.injectiveZMod_4
end Arithmetic.AllDegreesForm
end

section -- P.M21579
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF.PPM (sm6 relativeFinrank)
variable [CardAbs]
namespace CardPrimeCond_4
section lists
/-- 求出 (L.map fun f => w f * c f).sum 的等价表达式。 -/ theorem sumEq_80 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]
/-- 求出 ((L.filter q).map a).sum 的等价表达式。 -/ theorem filterEqSum {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]
/-- 改写后证明和式的归属条件。 -/ theorem univEq_6 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum = ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [filterEqSum, Finset.sum_filter]
  exact Finset.sum_map_toList _ _
end lists
section specIdentity
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ} {y : V → ι → WittVectorSubfieldCarrier p}
/-- 证明 evalSubmodSubfield p dep N y x x' 非负。 -/ theorem depNonneg_3 (h1 : PrimeDepCond_7) (x x' : sm6 (IhCases ι V)) : 0 ≤ evalSubmodSubfield p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1
/-- 证明 evalSubmodSubfield p dep N y x x' = 0。 -/
theorem depEqZero_11 (h1 : PrimeDepCond_7) {x x' : sm6 (IhCases ι V)} (h : submodDep_8 p dep N y x' ≤ submodDep_8 p dep N y x) : evalSubmodSubfield p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h
/-- 给出 evalSubmodSubfield p dep N y x x'' 的上界。 -/ theorem depBound_19 (h1 : PrimeDepCond_7) (x x' x'' : sm6 (IhCases ι V)) :
    evalSubmodSubfield p dep N y x x'' ≤ evalSubmodSubfield p dep N y x x' + evalSubmodSubfield p dep N y x' x'' := (h1 p dep N y x x' x'').2.2.2.2.2.1
/-- 给出 evalSubmodSubfield p dep N y x (x' ⊓ x'') 的上界。 -/ theorem depBound_18 (h1 : PrimeDepCond_7) (x x' x'' : sm6 (IhCases ι V)) :
    evalSubmodSubfield p dep N y x (x' ⊓ x'') ≤ evalSubmodSubfield p dep N y x x' + evalSubmodSubfield p dep N y x x'' := (h1 p dep N y x x' x'').2.2.2.2.2.2.1
/-- 给出 submodDep_8 p dep N y (.atom (.t v T θ)) 的上界。 -/ theorem submodDepBound_9 (hloc : PrimeDepCond_4) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l = y w l) : submodDep_8 p dep N y (.atom (.t v T θ)) ≤ submodDep_8 p dep N y (.atom (.t w T' θ)) := by
  show (smDep4 dep _ (y v) (valLtOne2 T) (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype ≤
    (smDep4 dep _ (y w) (valLtOne2 T') (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype
  exact Submodule.comap_mono (hloc p dep (y v) (y w) T T' (θ * N) (fun l hl _ _ => by rw [hc l hl]) hT)
omit [Fintype ι] in
/-- 给出 submodDep_8 p dep N y (sm6.sm45 x₀ l) 的上界。 -/ theorem submodDepBound_11 {x₀ b : sm6 (IhCases ι V)} {l : List (sm6 (IhCases ι V))} (hb : b ∈ l) :
    submodDep_8 p dep N y (sm6.sm45 x₀ l) ≤ submodDep_8 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change submodDep_8 p dep N y a ⊓ submodDep_8 p dep N y (sm6.sm45 x₀ t) ≤ submodDep_8 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)
end specIdentity
/-- 改写后证明和的比较关系。 -/ theorem sumLeRel {ι V : Type} {len : sm6 (IhCases ι V) → sm6 (IhCases ι V) → ℝ} {r : SmRules ι V} {o : V}
    {dp : V → ι → ℝ} {e D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e)
    (hP : ∀ f ∈ r.pl, len r.S f.P = D) (hz : ∀ f ∈ r.pl, len r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + e := by
  have h : (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    sumEq_80 r.pl (fun f => dp r.z f.ϖ * f.g) (fun f => len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [h] at hR
  exact hR
section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
omit [Fintype ι] [Fintype κ] [Fintype φ] in
/-- 借助整数运算证明 subgroupAux_11 ι κ φ n s l ≤ n。 -/ theorem addBound_32 (hn : 0 < n) (l : sgA ι κ φ s) : subgroupAux_11 ι κ φ n s l ≤ n := by
  rcases l with m | c | castGt | matrixMvPoly | u <;> simp [subgroupAux_11]; omega
/-- 化简后得到inr的归属条件。 -/ theorem inrMemSubgroup (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : sgA ι κ φ s) ∈ (subgroupAux_10 κ i : Finset (sgA ι κ φ s)) := by
  simp [subgroupAux_10]
/-- 逐步推得subgroupAux_10的包含关系。 -/ theorem subgroupInclusion {i j : Fin s} (h : j ≤ i) : (subgroupAux_10 κ j : Finset (sgA ι κ φ s)) ⊆ subgroupAux_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupAux_10] at hl ⊢
  exact hl.trans h
/-- 化简后得到subgroupAux_29的包含关系。 -/ theorem subgroupInclusion_2 (i : Fin s) : (subgroupAux_29 κ : Finset (sgA ι κ φ s)) ⊆ subgroupAux_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupAux_10, subgroupAux_29] at hl ⊢
end spec
section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
omit [Fintype κ] in
/-- 化简后得到valuesAux的等式。 -/ theorem valuesValBound {z : ι → WittVectorSubfieldCarrier p} {ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)} {pl : ℕ → ι}
    {v w : elim6 ι s (trEnd ι n s k)} {l : sgA ι κ Unit s}
    (h : elimTraceEnd_2 (s := s) (k := k) n z ρ pl v l = elimTraceEnd_2 (s := s) (k := k) n z ρ pl w l) :
    valuesAux (s := s) (k := k) n z ρ pl v l = valuesAux (s := s) (k := k) n z ρ pl w l := by
  simp only [valuesAux, Pt.valBd3, h]
/-- 逐步推得elimTraceEnd_2的等式。 -/ theorem inrInl_29 (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) {i j : Fin s}
    (h : j ≤ i) (l : sgA ι κ Unit s) (hl : l ∈ (subgroupAux_10 κ j : Finset (sgA ι κ Unit s))) :
    elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l = elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u
  all_goals first
    | rfl
    | (simp [subgroupAux_10] at hl; simp [elimTraceEnd_2, hl, hl.trans h])
/-- 化简后得到elimTraceEnd_2的等式。 -/ theorem inlInr_67 (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i : Fin s)
    (l : sgA ι κ Unit s) (hl : l ∈ (subgroupAux_29 κ : Finset (sgA ι κ Unit s))) :
    elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inl ()) l = elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u <;> simp [subgroupAux_29] at hl <;> rfl
/-- 用sgA定义 subgroupMvPoly_2。 -/ def subgroupMvPoly_2 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i : Fin s) :
    sgA ι κ Unit s → MvPolynomial (Fin d) (WittVectorSubfieldCarrier p)
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, _))) => X (e (pl j))
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0
omit [Fintype κ] in
/-- 分情况证明维特向量的等式。 -/
theorem evalEq_162 {d : ℕ} (e : ι ≃ Fin d) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (trEnd ι n s k + 1)) (l : sgA ι κ Unit s) : eval (fun a => ((g (e.symm a) : ℕ) : WittVectorSubfieldCarrier p)) (subgroupMvPoly_2 e ρ pl i l) =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [subgroupMvPoly_2, elimTraceEnd_2] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]
omit [Fintype κ] in
/-- 分情况证明eval的等式。 -/ theorem evalEq_160 {d : ℕ} (e : ι ≃ Fin d) {z : ι → WittVectorSubfieldCarrier p} {ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)}
    (pl : ℕ → ι) (i : Fin s) (hρ : ∀ c, eval z (ρ c) = 0) (l : sgA ι κ Unit s) : eval (fun a => z (e.symm a)) (subgroupMvPoly_2 e ρ pl i l) =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [subgroupMvPoly_2, elimTraceEnd_2] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def, hρ]
end values
section main
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 证明submodDep_8的比较关系。 -/
theorem submodDepValues_2 (hloc : PrimeDepCond_4) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ)
    (i : Fin s) : submodDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (natAddZeta (ι := ι) (φ := Unit) (s := s) (k := k) κ n) ≤
      submodDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (submodSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  submodDepBound_9 hloc (subgroupInclusion_2 i) (fun l hl => valuesValBound (inlInr_67 z ρ pl i l hl))
/-- 证明submodDep_8的比较关系。 -/
theorem submodDepValues_3 (hloc : PrimeDepCond_4) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ)
    {i j : Fin s} (h : j ≤ i) :
    submodDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (submodSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n j) ≤
      submodDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (submodSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  submodDepBound_9 hloc (subgroupInclusion h) (fun l hl => valuesValBound (inrInl_29 z ρ pl h l hl))
/-- 分情况证明submodDep_8的比较关系。 -/ theorem submodDepValues (hspanA : PrimeDepCond_8 CardAbs.normLePow) (hL : toAffPt2 ι κ Unit n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → WittVectorSubfieldCarrier p} {ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)} (pl : ℕ → ι)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) (hp : CardAbs.sz k < p) {N : ℝ} (hN : (CardAbs.sz k : ℝ) ≤ N)
    (i : Fin s) : submodDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (singleLe (ι := ι) (φ := Unit) (k := k) κ n i) ≤
      submodDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (submodSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by have := CardAbs.facBd k; omega)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have hspecA : CardAbs.normLePow (Fintype.card ι) n (intermediateFieldAux_7 k s) < p := lt_trans hL.normLePow hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((intermediateFieldAux_7 k s : ℕ) : ℝ) * (intermediateFieldAux_2 k s * N) := by
    have h0 : (k : ℝ) / intermediateFieldAux_2 k s ≤ intermediateFieldAux_7 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  set e := Fintype.equivFin ι
  have hdegAux : ∀ l, (subgroupMvPoly_2 e ρ pl i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
    · simp only [subgroupMvPoly_2, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · simp only [subgroupMvPoly_2, totalDegree_X]; exact hk
    · simp only [subgroupMvPoly_2]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [subgroupMvPoly_2]
  intro q hq
  change (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
    (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl i))) (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldAux_2 k s * N)
  have hQ : (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) 1 N :=
    depIffSupp.2 fun a ha => (depIffSupp4.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ CardAbs.normLePow (Fintype.card ι) n (intermediateFieldAux_7 k s)) →
      (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
        (Pt.valBd3 (fun l => n - subgroupAux_11 ι κ Unit n s l) fun l => eval (fun a => ((ω a : ℤ) : WittVectorSubfieldCarrier p)) (subgroupMvPoly_2 e ρ pl i l))
        (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldAux_2 k s * N + intermediateFieldAux_2 k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (resultantIffRoots ι n s k + 1) := fun m =>
      ⟨(ω (e m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (trEnd ι n s k + 1) := traceEnd_2 g₀
    have hg : ∀ a, ((ω a : ℤ) : WittVectorSubfieldCarrier p) = ((g (e.symm a) : ℕ) : WittVectorSubfieldCarrier p) := by
      intro a
      have h0 : ((g (e.symm a) : ℕ) : ℤ) = ω a := by
        conv_rhs => rw [← e.apply_symm_apply a]
        exact Int.toNat_of_nonneg (hω _).1
      rw [← h0, Int.cast_natCast]
    have htRank : (fun l => eval (fun a => ((ω a : ℤ) : WittVectorSubfieldCarrier p)) (subgroupMvPoly_2 e ρ pl i l)) =
        elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) := by
      funext l
      simp only [hg]
      exact evalEq_162 e z ρ pl i g l
    rw [htRank]
    unfold singleLe at hq
    have hmem := submodDepBound_11 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N)
      (y := valuesAux (s := s) (k := k) n z ρ pl) (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
      (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))) (valLtOne2 (subgroupAux_10 κ i)) (2 * intermediateFieldAux_2 k s * N) at hmem
    rwa [show 2 * intermediateFieldAux_2 k s * N = intermediateFieldAux_2 k s * N + intermediateFieldAux_2 k s * N by ring] at hmem
  have key := hspanA (Fintype.card ι) n (intermediateFieldAux_7 k s) p hspecA (sgA ι κ Unit s) (subgroupAux_11 ι κ Unit n s)
    (subgroupMvPoly_2 e ρ pl i) k (subgroupAux_10 κ i) N (intermediateFieldAux_2 k s * N) (intermediateFieldAux_2 k s * N) q (addBound_32 hn) hdegAux
    (mul_pos hθ hNpos) hM hQ hgr (fun a => z (e.symm a))
  have hEvalEq_14 : (fun l => eval (fun a => z (e.symm a)) (subgroupMvPoly_2 e ρ pl i l)) = elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) :=
    funext (evalEq_160 e pl i fun c => (hρ c).2)
  rw [hEvalEq_14] at key
  exact key
end main
section valEqZero23
/-- 以 (k : ℝ) ^ 2 / (3 * eCImpl k) 定义此量。 -/ def mvPolyAux_82 (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * eCImpl k)
/-- 用商定义 lenAux_5。 -/ def lenAux_5 (k s : ℕ) : ℝ := 1 / ((CardAbs.sz k : ℝ) * (mvPolyBound k s 1 * eCImpl k))
/-- 证明 eCImpl k 为正。 -/ theorem valuePos_28 {k : ℕ} (hk : 1 ≤ k) : 0 < eCImpl k := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold eCImpl
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hk0Aux 2))
/-- 用多项式估计证明 eCImpl k / (k : ℝ) ^ 2 ≤ 1。 -/ theorem powLeOne {k : ℕ} (hk : 1 ≤ k) : eCImpl k / (k : ℝ) ^ 2 ≤ 1 := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1Aux
  rw [div_le_one (by linarith)]
  unfold eCImpl
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith
/-- 化简后得到 mvPolyBound k s j 为正。 -/ theorem valuePos_24 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < mvPolyBound k s j := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvPolyBound
  simp only [hj, ↓reduceIte]
  apply mul_pos
  · unfold mvPolyGt
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) hk0Aux))
  · exact pow_pos (div_pos (valuePos_28 hk) (pow_pos hk0Aux 2)) _
/-- 借助整数运算证明 mvPolyBound k s 1 ≤ mvPolyBound k s j。 -/ theorem unfoldIfNegLe {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : mvPolyBound k s 1 ≤ mvPolyBound k s j := by
  unfold mvPolyBound
  simp only [one_ne_zero, show j ≠ 0 by omega, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (by unfold mvPolyGt; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (valuePos_28 hk).le (sq_nonneg _)) (powLeOne hk) (by omega)
end valEqZero23
end CardPrimeCond_4
set_option maxHeartbeats 600000 in
open CardPrimeCond_4 in
/-- 改写后证明和式的比较关系。 -/ private theorem indexRuleBound {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} (x : CardZModCond ι Unit s k)
    (len : sm6 (IhCases (sgA ι κ Unit s) (elim6 ι s (trEnd ι n s k))) → sm6 (IhCases (sgA ι κ Unit s) (elim6 ι s (trEnd ι n s k))) → ℝ)
    (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ)
    (hInrEq_19 : ∀ (i : Fin s) (f : Unit), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (hR : E.RulesSumCond (subgroupElim_2 ι κ Unit n s k x) len dp (1 / (CardAbs.sz k : ℝ))) (i : Fin s)
    (hz : ∀ f : Unit, len (submodSubgroup_2 κ n i)
        (.atom (.t (.inr (.inl i)) {.inr (.inr (.inl (i, f)))} (intermediateFieldAux_2 k s))) = 0) : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) - intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)) *
          len (submodSubgroup_2 κ n i) (sgElim κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) *
          len (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n) + 1 / (CardAbs.sz k : ℝ) := by
    have hmem : subgroupElim_4 κ n x i (subgroupElim_3 κ n x i) ∈ (subgroupElim_2 ι κ Unit n s k x).rules := List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).pl.map fun f =>
        dp (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) := by
      simp only [subgroupElim_4, List.map_map, Function.comp_def, hInrEq_19]
      exact CardPrimeCond_4.univEq_6 _ _
    have hr := hR (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)) hmem
    have h := CardPrimeCond_4.sumLeRel (r := subgroupElim_4 κ n x i (subgroupElim_3 κ n x i))
        (len := len) (o := (subgroupElim_2 ι κ Unit n s k x).o)
        (dp := dp) (e := 1 / (CardAbs.sz k : ℝ))
        (D := len (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n)) hr
        (fun f hf => by obtain ⟨pairIdentity, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨pairIdentity, -, rfl⟩ := List.mem_map.1 hf
          exact hz pairIdentity)
    rw [hsum] at h
    exact h
set_option maxHeartbeats 500000 in
open CardPrimeCond_4 in
/-- 用归纳法证明条件 CardPrimeCond_4。 -/ theorem hspanValuePos : CardPrimeCond_4 := by
  intro h1 hloc hspanA ι κ _ _ n s k hι hκ hn hnk hL p _ z ρ pl x N dp dq hρ hp hN hPowBd4 hdpImpl hMatBd hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := valuePos_28 hk
  have hc1 : 0 < mvPolyBound k s 1 := valuePos_24 hk one_ne_zero
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by have := CardAbs.facBd k; omega)
  have hA : 0 ≤ mvPolyAux_82 k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ lenAux_5 k s := (one_div_pos.2 (mul_pos hR0Aux (mul_pos hc1 he))).le
  set Y := valuesAux (s := s) (k := k) n z ρ pl
  have hInrEq_19 : ∀ (i : Fin s) (f : Unit), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f := by
    intro i f
    cases f
    exact hdpImpl i
  let r : ℕ → ℝ := fun j =>
    if h : j < s then evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n ⟨j, h⟩) (sgElim κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (sgElim κ n x i) :=
    fun i => by simp only [r, i.2, ↓reduceDIte]
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact depNonneg_3 h1 _ _
    · exact le_rfl
  have hSYImpl : ∀ i : Fin s, evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (natAddZeta κ n) = 0 :=
    fun i => depEqZero_11 h1 (submodDepValues_2 hloc z ρ pl N i)
  have ext4 : ∀ i j : Fin s, j ≤ i → evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (submodSubgroup_2 κ n j) = 0 :=
    fun i j h => depEqZero_11 h1 (submodDepValues_3 hloc z ρ pl N h)
  have hSLeSubmodCompletion : ∀ i : Fin s, evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (singleLe κ n i) = 0 :=
    fun i => depEqZero_11 h1 (submodDepValues hspanA hL hk hn pl hρ hp hN i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (hSYImpl i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [subgroupElim_3]
      simp only [hjs, ↓reduceDIte]
      rw [Finset.sum_range_succ]
      refine (depBound_18 h1 _ _ _).trans ?_
      have h2' := depBound_19 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N) (y := Y) h1 (submodSubgroup_2 κ n i)
        (submodSubgroup_2 κ n ⟨j, hjs⟩) (sgElim κ n x ⟨j, hjs⟩)
      rw [ext4 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have hstepA : ∀ i : Fin s, r i ≤ mvPolyAux_82 k * ∑ j ∈ Finset.range i, r j + lenAux_5 k s := by
    intro i
    rw [hrj i]
    have hD : evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (depBound_18 h1 _ _ _).trans ?_
      rw [hSYImpl i, add_zero]
      refine (depBound_18 h1 _ _ _).trans ?_
      rw [hSLeSubmodCompletion i, add_zero]
      exact hpre i i le_rfl
    have hD0 := depNonneg_3 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N) (y := Y) h1 (submodSubgroup_2 κ n i)
      (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n)
    have hClBallMem := depNonneg_3 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N) (y := Y) h1 (submodSubgroup_2 κ n i) (sgElim κ n x i)
    have hrule : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) - intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)) *
          evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (sgElim κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) *
          evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n) + 1 / (CardAbs.sz k : ℝ) := by
      apply indexRuleBound (κ := κ) (n := n) x (evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y) dp dq hInrEq_19 hR i
      intro f
      exact depEqZero_11 h1 (submodDepBound_9 hloc (Finset.singleton_subset_iff.2 (inrMemSubgroup i i f))
        (fun l _ => rfl))
    have hXAux_2 := hMatBd.2.2 i
    have hc : mvPolyBound k s 1 ≤ mvPolyBound k s (i + 1) := unfoldIfNegLe hk (by omega)
    have hcpos : 0 < mvPolyBound k s (i + 1) := valuePos_24 hk (by omega)
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)
    set X := evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (sgElim κ n x i)
    set D := evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n)
    set sr5 := ∑ j ∈ Finset.range i, r j
    set c := mvPolyBound k s (i + 1)
    have h3 : c * eCImpl k * X ≤ c * (k : ℝ) ^ 2 / 3 * sr5 + 1 / (CardAbs.sz k : ℝ) := by
      have h4 : c * eCImpl k * X ≤ (S0 - intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith only [hMatBd.2.1 i]) hClBallMem
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * sr5 := mul_le_mul hXAux_2 hD hD0 (div_nonneg (mul_nonneg hcpos.le (sq_nonneg _)) (by norm_num))
      exact h4.trans (hrule.trans (add_le_add h5 le_rfl))
    have hce : 0 < c * eCImpl k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * eCImpl k * (mvPolyAux_82 k * sr5 + lenAux_5 k s) = c * (k : ℝ) ^ 2 / 3 * sr5 + c / ((CardAbs.sz k : ℝ) * mvPolyBound k s 1) := by
      have heAux : eCImpl k ≠ 0 := he.ne'
      have hOneLeC_3 : mvPolyBound k s 1 ≠ 0 := hc1.ne'
      have hR' : (CardAbs.sz k : ℝ) ≠ 0 := hR0Aux.ne'
      unfold mvPolyAux_82 lenAux_5
      field_simp
    have e2 : 1 / (CardAbs.sz k : ℝ) ≤ c / ((CardAbs.sz k : ℝ) * mvPolyBound k s 1) := by
      rw [div_le_div_iff₀ hR0Aux (mul_pos hR0Aux hc1)]
      nlinarith
    rw [e1]
    exact h3.trans (add_le_add le_rfl e2)
  have hExp4 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + lenAux_5 k s ≤ (mvPolyAux_82 k + 2) ^ j * lenAux_5 k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ mvPolyAux_82 k * ∑ j' ∈ Finset.range j, r j' + lenAux_5 k s := hstepA ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ mvPolyAux_82 k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := hstepA i
  have h6Aux := hExp4 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left h6Aux (by linarith : (0 : ℝ) ≤ mvPolyAux_82 k + 2)
  have bAux_3 : arTuple k s i / (CardAbs.sz k : ℝ) = (mvPolyAux_82 k + 2) ^ ((i : ℕ) + 1) * lenAux_5 k s := by
    unfold arTuple mvPolyAux_82 lenAux_5
    rw [mul_one_div, div_div]
    ring
  rw [bAux_3, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]
end Arithmetic.ConstTuple.RuleSystem.Over
end
end

section -- P.M60106
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF MvPolynomial Arithmetic.E Arithmetic.E.ConstStmt
/-- 逐步推得关于互素性的断言。 -/ theorem leTransLtOfLtOfLe_2 [CardAbs] (span : C2Impl) {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k Q : ℕ}
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hL : toAffPt2 ι κ φ n s k)
    (hF : ∀ x : CardZModCond ι φ s k, (subgroupElim_2 ι κ φ n s k x).ArBd → (∀ l, (subgroupElim_2 ι κ φ n s k x).τ l ≤ 1) →
      PrimeZMODCondCond (subgroupElim_2 ι κ φ n s k x) Q Q) : PairwiseIsCoprime ι κ φ n s k ((Q + 1) * CardAbs.sz k) ((Q + 1) * CardAbs.sz k) := by
  intro J pl w g τ γ M hJA hτ hplAux hM hMJ
  have hs := hL.le
  have hk1Aux : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := factorialBoundMulLeMul ι κ φ n s k hι hκ hφ hn hnk hL
  have hLeTransEq_20 : 1 ≤ CardAbs.sz k := le_trans hk1Aux hk.le
  have hIdealEqBy : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hLeTransEq_20) hJA
  obtain ⟨x, hA, hG, -⟩ := oneLePow_2 ι φ s k hι hφ hk1Aux hs g τ γ (fun j f => intHt (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hplAux j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hIdealEqBy.le, by
      rw [div_le_iff₀ hIdealEqBy]; linarith [((hplAux j hj).1 f).2.2.2]⟩, (hplAux j hj).2.2.1, (hplAux j hj).2.2.2⟩)
  have hM' : intHt M ≤ ((subgroupElim_2 ι κ φ n s k x).k : ℝ) * J := hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hIdealEqBy.le)
  have hJ0Aux : (Q : ℝ) ≤ J := by
    refine le_trans ?_ hJA
    exact_mod_cast (show Q ≤ (Q + 1) * CardAbs.sz k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hLeTransEq_20))
  obtain ⟨q, hq, hMBd, hq2Aux, hallAux⟩ := hF x (hwf x) (constantSizeCUnfold ι κ φ n s k x hk1Aux) J hJ0Aux M hM hM'
  refine ⟨q, hq, hMBd, hq2Aux, ?_⟩
  intro y e ρ hyeImpl hρ hQQ_2
  obtain ⟨p, hp, N, hHkillMvPoly, hkp, hkN, hPowBd4, hThree⟩ := hallAux _ _
    (hJAux leTransMulNonneg ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y e ρ x hJA hτ
      (fun j hj => ⟨(hplAux j hj).1, (hplAux j hj).2.1⟩) hMBd hyeImpl (fun i => (hρ i).1) hQQ_2 hA)
  refine ⟨p, hp, hHkillMvPoly, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hHkillMvPoly (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hdivAux⟩ := arithmeticAux_68 ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) hQQ_2 hz
  exact hcongAux coeffEqConstantCoeff depSubmodDep depAux_27 span (hkOneLeCast depAux_27 ltOfLtOfLeUnfold mvPolyCastRingHom sizedSupLeSupRight sizedSupLeSupRight_2 hcongSupEq) valuePosOneNeZero ι κ φ n s k hι hκ hφ hn hnk hL z ρ (fun j f => X (pl j f)) g τ γ x p N
    (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => intHt (elimTraceEnd_4 (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => intHt (w i f) / J)
    (fun c => ⟨(hρ c).1.1, hdivAux c⟩) (fun j _ f => by rw [totalDegree_X]; exact hk1Aux) hkp hkN hPowBd4
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (hThree _ hrep) hA
end Arithmetic.ConstTuple.RuleSystem
end
end

section -- P.M88330
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion ConstTuple.ContainsSpecialLinearNumField
open APF.PPM (sm6 relativeFinrank)
variable [CardAbs]
namespace ArithAllDegreesFormCond_40
/-- 改写后证明 ψ B ∈ Z。 -/ theorem zMembership_9 {K σ A : Type} [Field K] [CommRing A] [Algebra K A] (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)
section CMProps
variable {L V : Type} [Fintype L] [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ} {y : V → L → WittVectorSubfieldCarrier p}
/-- 用submodDep_8定义 submodSubfield_18。 -/
def submodSubfield_18 (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → WittVectorSubfieldCarrier p) (w : sm6 (IhCases L V)) :
    Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) dep) := (submodDep_8 p dep N y w).map (smDep5 p dep (ResGeo.PFC p) N).subtype
omit [Fintype L] in
/-- 证明子域的等价条件。 -/ theorem submodSubfieldIffDep_2 {w : sm6 (IhCases L V)} {Q : psIdl (ResGeo.PFC p) dep} :
    Q ∈ submodSubfield_18 p dep N y w ↔ DepSubmodDepCond p dep N y w Q := ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
omit [Fintype L] in
/-- 求出 submodSubfield_18 p dep N y (w ⊓ w') 的等价表达式。 -/ theorem submodSubfieldEq_3 (w w' : sm6 (IhCases L V)) :
    submodSubfield_18 p dep N y (w ⊓ w') = submodSubfield_18 p dep N y w ⊔ submodSubfield_18 p dep N y w' := Submodule.map_sup _ _ _
omit [Fintype L] in
/-- 用归纳法证明左端元素属于 submodSubfield_18 p dep N y (.sm45 w l)。 -/
theorem qMemSubmodSubfield {w : sm6 (IhCases L V)} {l : List (sm6 (IhCases L V))} {Q : psIdl (ResGeo.PFC p) dep}
    (h : Q ∈ submodSubfield_18 p dep N y w) (hl : ∀ x ∈ l, Q ∈ submodSubfield_18 p dep N y x) : Q ∈ submodSubfield_18 p dep N y (.sm45 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := submodSubfieldIffDep_2.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := submodSubfieldIffDep_2.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact submodSubfieldIffDep_2.2 ⟨h1, h2, h3⟩
end CMProps
/-- 用归纳法证明子域的比较关系。 -/ theorem submodSubfieldBound_3 {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → WittVectorSubfieldCarrier p} (x : CardZModCond ι Unit s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) :
    submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y (sgElim κ n x j) ≤ submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y (subgroupElim_3 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [subgroupElim_3]
    split_ifs with h'
    · rw [submodSubfieldEq_3]
      exact le_sup_right
    · exact absurd j.2 h'
  | succ i _ ih =>
    rw [subgroupElim_3]
    split_ifs
    · rw [submodSubfieldEq_3]
      exact le_sup_of_le_left ih
    · exact ih
end ArithAllDegreesFormCond_40
open ArithAllDegreesFormCond_40
/-- 用归纳法证明条件 ArithAllDegreesFormCond_40。 -/ theorem cardHk : ArithAllDegreesFormCond_40 := by
  intro cAux_3 mulNegOfNegOfPos_3 mulNegOfNegOfPos_2 mulNegOfNegOfPos_4 mulNegOfNegOfPos_5 mulNegOfNegOfPos_6 ι κ _ _ n s k c1 c2 ofNatH ofNat2 hAddLeL p _ z ρ pl g τ γ x N hA hρ _ hN _
  have dvdRflAlg := hAddLeL.le
  have hk : 1 ≤ k := by omega
  have c3A : Fintype.card Unit ≤ k := by simpa using hk
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := intermediateFieldPos (s := s) hk
  have hNBound_7 : 3 ≤ intermediateFieldAux_2 k s * N := hAddLeL.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have inlInr : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : mvPolyGt k = k * k + k := by rw [mvPolyGt]; ring
  have hkkImpl : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨logDetGt, derivationAddSubmonoid⟩ := mulNegOfNegOfPos_2 ι κ n s k p ρ pl ofNatH hk hρ
  obtain ⟨r, hr⟩ : ∃ r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n), r = evalWittVector p n ρ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Unit → psIdl (ResGeo.PFC p) fun _ : ι => n,
    U = fun j (_ : Unit) => grpOver p _ _ (X (pl j)) ^ g j := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → WittVectorSubfieldCarrier p,
    y' = valuesAux (s := s) (k := k) n z ρ pl := ⟨_, rfl⟩
  have hY := mulNegOfNegOfPos_4 cAux_3 ι κ n s k c1 c2 ofNatH ofNat2 dvdRflAlg p z ρ pl N hρ
  have hπ := mulNegOfNegOfPos_5 cAux_3 ι κ n s k c1 c2 ofNatH ofNat2 dvdRflAlg p z ρ pl N
  have hcp := mulNegOfNegOfPos_6 cAux_3 ι κ n s k c1 c2 ofNatH ofNat2 dvdRflAlg p z ρ pl N
  have hCutEqMin := mulNegOfNegOfPos_3 ι κ Unit n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg (fun j _ => g j) τ γ x p N hA hN
  rw [← hr] at derivationAddSubmonoid hY ⊢
  rw [← hy'] at hY hπ hcp ⊢
  rw [← hU]
  have hm : ∀ j, (max6 k s (j + 1) N : ℝ) ≤ mvPolyBound k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (valuePos_24 hk j) inlInr).le
  have hprodA : ∀ (j : ℕ) (P : Fin (max6 k s (j + 1) N) → psIdl (ResGeo.PFC p) fun _ : ι => n), (∀ a, P a ∈ submodSubfield_8 p n k r τ γ U j) →
      ∏ a, supId (κ := κ) (φ := Unit) (s := s) p n (P a) ∈ smDep p (subgroupAux_11 ι κ Unit n s) _ 1 (N / 4) := fun j P hP => by
    rw [← map_prod, supEq_3]
    refine depBound_3 ?_ (powLeDep (infLeLeftNullLe j) _ (prodMemPow hP))
    have h1 := mul_le_mul_of_nonneg_right (mulBoundAux_25 (s := s) hk (j + 1)) inlInr.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ mvPolyGt k by linarith) (by linarith) (mul_pos (valuePos_24 hk j) inlInr).le
    linarith
  have hI : sm15 p (ResGeo.PFC p) n k r ≤ smDep p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine zMembership_9 (ev (ResGeo.PFC p) (fun _ : κ => n) r) fun a ha => depBound_3 ?_ (supEq_3.1 (derivationAddSubmonoid a))
    exact mul_le_mul_of_nonneg_left (depIffSupp.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j → ∀ P : Fin (max6 k s (i + 1) N) → psIdl (ResGeo.PFC p) fun _ : ι => n, (∀ a, P a ∈ submodSubfield_8 p n k r τ γ U i) →
      ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s), R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ smDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) → (∏ a, supId (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈
          submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (sgElim κ n x i) from
    fun i P hP R h1 h2 => submodSubfieldIffDep_2.1 (H _ i rfl P hP R h1 h2)
  intro j
  -- 对 j 作归纳，分别处理初始情形与归纳步骤。
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 hR2Impl
  subst hij
  have hs : 0 < s := i.pos
  have hNe2 := mul_le_mul_of_nonneg_right (sqrtBound_5 hk hs (show (i : ℕ) + 1 ≤ s from i.2)) inlInr.le
  have hValuePos_28 := mul_le_mul_of_nonneg_right (sqrtBound_5 hk hs i.2.le) inlInr.le
  have hqm : mvPolyGt k * max6 k s (i + 1) N + intermediateFieldIoc_2 k s (i + 1) * N ≤ intermediateFieldIoc_2 k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (valuePos_40 hk).le
    rw [addEq_93 i.2]
    linarith
  have hOT : (∏ a, supId (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈ smDep5 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) N :=
    SigDep.qDep3 (mulDep (hprodA i P hP) hR2Impl) (by linarith)
  refine qMemSubmodSubfield (submodSubfieldIffDep_2.2 ⟨hOT, hCutEqMin i _ P (hm i) (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨inrAevalIff, hplAux, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hplAux
  obtain ⟨hDLeG, submonoidAux⟩ := hA.1 i f (List.mem_filter.1 hf).2
  replace hDLeG : (x.2.2.1 i f : ℕ) = g i := hDLeG
  have matrixAux_61 : g i ≤ k := hDLeG ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have hOneLeCastEq : (1 : ℝ) ≤ g i := Nat.one_le_cast.2 submonoidAux
  have hCastLeEq : (g i : ℝ) ≤ k := Nat.cast_le.2 matrixAux_61
  show _ ∈ submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (((subgroupElim_3 κ n x i ⊓ singleLe κ n i) ⊓ natAddZeta κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (x.2.2.1 i f) + intermediateFieldAux_2 k s)))
  rw [submodSubfieldEq_3, submodSubfieldEq_3, submodSubfieldEq_3, hDLeG]
  obtain ⟨Z₀, dependsOnAux_13⟩ : ∃ Z₀, Z₀ = submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (subgroupElim_3 κ n x i) ⊔
    submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (singleLe κ n i) ⊔ submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (natAddZeta κ n) ⊔
    submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (g i) + intermediateFieldAux_2 k s))) := ⟨_, rfl⟩
  have aevalEqAeval : submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (subgroupElim_3 κ n x i) ≤ Z₀ :=
    dependsOnAux_13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have hLeSupOfLeLeftEq_2 : submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (singleLe κ n i) ≤ Z₀ :=
    dependsOnAux_13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have hLeSupOfLeLeftEq : submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (natAddZeta κ n) ≤ Z₀ := dependsOnAux_13 ▸ le_sup_of_le_left le_sup_right
  have valueNonpos : submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (g i) + intermediateFieldAux_2 k s))) ≤ Z₀ := dependsOnAux_13 ▸ le_sup_right
  rw [← dependsOnAux_13]
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ supId (κ := κ) (φ := Unit) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (supId (κ := κ) (φ := Unit) (s := s) p n).toLinearMap), fun _ => Iff.rfl⟩
  rw [← map_prod, ← hZImpl]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * intermediateFieldAux_2 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, max6 k s (a + 1) N := ⟨_, rfl⟩
  have b1A : 3 * intermediateFieldAux_2 k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have b2A : (b : ℝ) ≤ 3 * intermediateFieldAux_2 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * intermediateFieldAux_2 k s * N by positivity)]
  have hAddEqBy : (c : ℝ) ≤ 1 + 2 * mvPolyBound k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (rangeLeMul hk i.2.le) inlInr.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : mvPolyBound k s (i + 1) * N < max6 k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := mulLeAdd_8 hk i.2
  have s2 := lamBound_18 hk i.2
  have hMulLeMulOfNonnegRightEq_7 := mul_le_mul_of_nonneg_right s1 inlInr.le
  have hMulLeMulOfNonnegRightEq_8 := mul_le_mul_of_nonneg_right s2 inlInr.le
  obtain ⟨E, hE⟩ : ∃ E, max6 k s (i + 1) N = E + b + c := by
    have : b + c ≤ max6 k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ max6 k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨max6 k s (i + 1) N - (b + c), by omega⟩
  have hEImpl : (max6 k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have subalgebraAux_4 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have b0A : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hEImpl, hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ sm15 p _ n k r ⊔ null p _ n k r τ γ U i) * smDep p _ _ 1 k) ^ max6 k s (i + 1) N ≤ Z := by
    rw [hE]
    refine pSExpand (y := k * k) ?_ hI ((nullBound_3 i).trans (depBound_3 hkkImpl)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact depBound_3 (mul_le_mul_of_nonneg_right hCastLeEq (by linarith)) (powDep (supEq_3.1 (logDetGt i i.2)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((hZImpl _).2 ?_)
      have hg : maxIntermediateField k s (i + 1) (g i) = g i * (mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s) - 4 * intermediateFieldAux_2 k s := by
        rw [maxIntermediateField, maxAux_7, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s by linarith) hOneLeCastEq
        linarith
      have := submodSubfieldIffDep_2.2 (hπ i (maxIntermediateField k s (i + 1) (g i)) (g i * E) _ _ (le_max_left _ _) (by
        have h1 : (mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i)
        rw [hg]; push_cast; linarith) (mulDep (supEq_3.2 hC) hR2Impl) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCastLeEq subalgebraAux_4) (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [submodSubfieldEq_3] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le hLeSupOfLeLeftEq_2 valueNonpos this
    · rw [sm15, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine zMembership_9 (ev (ResGeo.PFC p) (fun _ : κ => n) r) (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (hZImpl _).2 ?_
      have h1 := depIffSupp3.1 (powLeDep_2 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (depIffSupp.1 (powLeDep inf_le_right b hB) a ha) (by linarith : (0 : ℝ) ≤ k)
      have := submodSubfieldIffDep_2.2 (hY i a _ _ (by linarith) (mulDep (supEq_3.2 hC) hR2Impl) (by push_cast; linarith))
      rw [submodSubfieldEq_3] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le hLeSupOfLeLeftEq_2 hLeSupOfLeLeftEq this
    · rw [hc]
      refine nullLeZ (fun a => max6 k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine powLeZ (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (hZImpl _).2 ?_) ha
      have hC' : C ∈ smDep p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine depBound_3 ?_ hC
        have := mul_le_mul_of_nonneg_left hkkImpl c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (mulDep (hprodA j P' hP') hR2Impl) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (supId p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J hJA => ?_)).1 (hLeSupOfLeLeftEq_2 (submodSubfieldIffDep_2.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine aevalEqAeval (submodSubfieldBound_3 x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ (⟨j, hjs⟩ : Fin s))) (intermediateFieldIoc k s (i + 1) * N) := depIffSupp.2 fun a ha =>
          (suppLeSumLe (memFilterMemUnivLe (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans (depIffSupp.1 hR1 a ha)
        refine depBound_3 ?_ (mulDep ((hS J hJA).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (intermediateFieldBound_4 hk (show j + 1 < i + 1 by omega) i.2) inlInr.le
        show _ ≤ intermediateFieldIoc k s (j + 1) * N
        linarith
      · refine depBound_3 ?_ (mulDep (hS J hJA).2.1 hR2Impl)
        have := mul_le_mul_of_nonneg_right (leInductionBaseLe hk (show j + 1 ≤ i from hj) i.2.le) inlInr.le
        show _ ≤ intermediateFieldIoc_2 k s (j + 1) * N
        linarith
  exact hle (prodMemPow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)
end Arithmetic.ConstTuple.RuleSystem.Over
end
end

section -- P.M40846
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion DivLeDivOfNonnegLeftHQTheory modularCard
open APF.PPM (sm6 relativeFinrank)
variable [CardAbs]
namespace NumFieldCardCond_5
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明 varLocalHeight (a : 𝓞 F) = intHt a。 -/ theorem arithmeticEqLog (a : ℤ) : varLocalHeight (a : 𝓞 F) = intHt a := by
  unfold varLocalHeight intHt
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]
/-- 改写后证明 varLocalHeight (0 : 𝓞 F) = 0。 -/ theorem valueEqZero_33 : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, valueEqZero_128]
/-- 给出 varLocalHeight (a : 𝓞 F) 的上界。 -/ theorem logBound_133 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    varLocalHeight (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : varLocalHeight (a : 𝓞 F) = intHt (a : ℤ) := by rw [← arithmeticEqLog (F := F), Int.cast_natCast]
  rw [e]; exact logBound_44 k h
/-- 逐步推得 Q * a ≤ J。 -/ theorem mulLeJ {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hJA : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith
end NumFieldCardCond_5
/-- 用存在条件刻画与对数有关的性质。 -/
def NumFieldCardCond_35 : Prop := ArithAllDegreesFormCond_7 → NumFieldMvPolyCond_24 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : CardZModCond ι Unit s k), (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) * (varLocalHeight (y l) - e l * Real.log q) ≤ J) →
    (∀ i, TotalDegreeCoeffCond k ((Q + 1) * CardAbs.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → MaxSubgroupCond x (fun j _ => g j) τ γ →
    logFinrank_4 n F ≤ J → (∀ l, logFinrank_4 n F ≤ τ l * J ∧ RedBaseCond n (y l)) → (∀ i, ∃ P : MvPolynomial ι ℤ, ρ i = MvPolynomial.map (Int.castRingHom _) P) →
    AdmLogSmallMachineData (subgroupElim_2 ι κ Unit n s k x) Q J q M (elimTraceEnd (s := s) (k := k) n y ρ pl)
      (elimTraceEnd_3 (s := s) (k := k) n e pl)
open NumFieldCardCond_5 in
/-- 分情况证明条件 NumFieldCardCond_35。 -/ theorem flatHJ : NumFieldCardCond_35 := by
  intro flat mulNegOfNegOfPos F _ _ ι κ _ _ n s k c1 c2 c3A ofNatH hAddLeL Q J pl w g τ γ M q y e ρ x hJA hτ hw hyeImpl hρ hQQ_2 hA hF hy hint
  have hk : 1 ≤ k := by omega
  obtain ⟨hHQQ_5, he2Impl, hOneDivEq, hL⟩ := valEqZero23 hAddLeL hk
  have hIdealEqPosOfNeZero : (0:ℝ) < CardAbs.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (CardAbs.sz k : ℝ) ≤ J := by exact_mod_cast hJA
  have hAevalGtElim : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hRLeJ : (CardAbs.sz k : ℝ) ≤ J := by nlinarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  have hJ0Aux : (0:ℝ) ≤ J := hIdealEqBy.le
  have he1 : 1 / (CardAbs.sz k : ℝ) ≤ eCImpl k / k := by
    have : 1 / (CardAbs.sz k : ℝ) ≤ 2 / (CardAbs.sz k : ℝ) := by gcongr; norm_num
    linarith
  have hAddEqLeRfl : ((Q:ℝ) + 1) * (CardAbs.sz k : ℝ) ≤ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) := by nlinarith
  have hQPos : 0 < (Q + 1) * CardAbs.sz k := Nat.mul_pos (Nat.succ_pos Q) (by have := CardAbs.facBd k; omega)
  have inl57 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have htMImpl : ∀ m, 1 / (CardAbs.sz k : ℝ) ≤ (maxSubgroup x m : ℝ) := fun m => by linarith [(hA2 m).1, inl57 m]
  have htT : ∀ l, 1 / (CardAbs.sz k : ℝ) ≤ (subgroupAux_14 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (CardAbs.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hIdealEqPosOfNeZero]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact htMImpl m
    · exact h1
    · exact h1
    · exact htMImpl m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (trEnd ι n s k + 1)) m, ((gp m : ℕ)) ≤ gBA (Fintype.card ι) n k s := fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have htLeRk : ∀ l, (Q:ℝ) * (varLocalHeight (y l) - e l * Real.log q) ≤ J := fun l =>
    mulLeJ hAevalGtElim hQQ' hJ0Aux (hyeImpl l).2
  have hz0Aux : ∀ l : sgA ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤ ((subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (CardAbs.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJ0Aux
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * varLocalHeight a ≤ J → (Q:ℝ) * (varLocalHeight a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hNormStrictBound : (Q:ℝ) * varLocalHeight (0 : 𝓞 F) ≤ J := by rw [valueEqZero_33, mul_zero]; exact hJ0Aux
  have hnatImpl : ∀ a : ℕ, a ≤ gBA (Fintype.card ι) n k s → (Q:ℝ) * varLocalHeight (a : 𝓞 F) ≤ J := fun a ha =>
    intermediateFieldBound hAevalGtElim (logBound_133 k ha) hL hOneDivEq hIdealEqPosOfNeZero hJ'
  have hplAux : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (hyeImpl (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 hJ0Aux
    linarith
  have finsuppSingle_53 : ∀ v, (∀ i, v ≠ .inr (.inl i)) → ∀ l, ∃ c : ℤ, elimTraceEnd (s := s) (k := k) n y ρ pl v l = c := by
    intro v hvAux l
    rcases v with _ | i | ⟨i, gp⟩
    · exact ⟨0, Int.cast_zero.symm⟩
    · exact absurd rfl (hvAux i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact ⟨(gp m : ℕ), (Int.cast_natCast _).symm⟩
      · obtain ⟨P, hP⟩ := hint c
        refine ⟨eval (fun m => ((gp m : ℕ) : ℤ)) P, ?_⟩
        change eval (fun m => ((gp m : ℕ) : 𝓞 F)) (ρ c) = Int.castRingHom _ _
        rw [hP, eval_map, eval₂_comp]
        exact congrArg (eval₂ _ · P) (funext fun m => (Int.cast_natCast _).symm)
      · exact ⟨(gp (pl j) : ℕ), (Int.cast_natCast _).symm⟩
      · by_cases hji : j ≤ i
        · exact ⟨(gp m : ℕ), (ite_eq_left hji).trans (Int.cast_natCast _).symm⟩
        · exact ⟨0, (ite_eq_right hji).trans Int.cast_zero.symm⟩
      · exact ⟨0, Int.cast_zero.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hF, fun l => ?_, fun v l => ?_, finsuppSingle_53⟩
  · funext l; rfl
  · intro v l
    change ((elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤ ((subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (CardAbs.sz k : ℝ)) * J ∧
      (Q : ℝ) * (varLocalHeight (elimTraceEnd (s := s) (k := k) n y ρ pl v l) - ((elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hasDerivAtGtAeval hJ0Aux (hyeImpl m).1 (hA2 m).1 he1, htLeRk m⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨arrEq NNReal.coe_one hJ0Aux (hplAux j) hHQQ_5, htLeRk (pl j)⟩
    · by_cases hji : j ≤ i
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m := ite_eq_left hji
        have htRank : elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = e m := ite_eq_left hji
        rw [hvAux, htRank]; exact ⟨hasDerivAtGtAeval hJ0Aux (hyeImpl m).1 (hA2 m).1 he1, htLeRk m⟩
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 := ite_eq_right hji
        have htRank : elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 := ite_eq_right hji
        rw [hvAux, htRank]; exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ (hnatImpl _ (hgp gp m))⟩
    · exact ⟨hz0Aux _, hs0 _ (valuationBound_18 hAevalGtElim (mulNegOfNegOfPos F ι k _ (gBA (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        hQPos (hgp gp) (hρ c)) hAddEqLeRfl hHQQ_5 hL hOneDivEq hJ')⟩
    · exact ⟨hz0Aux _, hs0 _ (hnatImpl _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ (hnatImpl _ (hgp gp m))⟩
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 := ite_eq_right hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
  · intro v hvAux
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hvAux i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change subgroupAux_25 κ x i l = subgroupAux_14 (κ := κ) x l ∨ (subgroupAux_25 κ x i l = 0 ∧ elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i)) l = 0)
    unfold subgroupAux_25
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [subgroupAux_10, h])
        exact ite_eq_right hji
      · exact absurd (by simp [subgroupAux_10]) hl
  · intro r hr f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    change y (pl i) ∣ M ∧ 2 * logNorm (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (CardAbs.sz k : ℝ)) * J
    obtain ⟨-, hWMemM, hwJ⟩ := hw i i.2
    rw [hQQ_2 i i.2]
    exact ⟨hWMemM, mulBoundAux_16 NNReal.coe_one hJ0Aux hwJ hHQQ_5⟩
  · have main : ∀ m, logFinrank_4 n F ≤ (maxSubgroup x m : ℝ) * J := fun m => (hy m).1.trans
      (mul_le_mul_of_nonneg_right (by linarith [(hA2 m).1, one_div_pos.2 hIdealEqPosOfNeZero]) hJ0Aux)
    have one : logFinrank_4 n F ≤ ((1 : ℝ≥0) : ℝ) * J := by rwa [NNReal.coe_one, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    exacts [main m, one, one, main m, one]
  · have zero : RedBaseCond n (0 : 𝓞 F) := Int.cast_zero (R := 𝓞 F) ▸ (flat (𝓞 F) n).1 0
    by_cases hvAux : ∀ i, v ≠ .inr (.inl i)
    · obtain ⟨c, hc⟩ := finsuppSingle_53 v hvAux l
      exact hc ▸ (flat (𝓞 F) n).1 c
    · obtain ⟨i, rfl⟩ : ∃ i, v = .inr (.inl i) := by simpa using hvAux
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact (hy m).2
      · exact zero
      · exact (hy (pl j)).2
      · change RedBaseCond n (if j ≤ i then y m else 0)
        split_ifs
        exacts [(hy m).2, zero]
      · exact zero
/-- 逐步推得条件 RulesCondSubgroupElimCond。 -/ theorem memMapLengthMap : RulesCondSubgroupElimCond := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp
end Arithmetic.ConstTuple.RuleSystem.Over
end
end

section -- P.M32224
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF.PPM (sm6 relativeFinrank)
open Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.CardPrimeCond_8 in
/-- 分情况证明条件 CardPrimeCond_8。 -/ theorem transLeSubgroup [CardAbs] : CardPrimeCond_8 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (sgA ι κ Unit s)) l, 0 ≤ valLtOne2 T l := fun T l => by unfold valLtOne2; split_ifs <;> norm_num
  rw [← subfieldEqSupEq (s := s) p ρ B, mulEqSupp2 _ _ A (fun a => intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_23 κ)) a)]
  set G := ev (ResGeo.PFC p) (fun _ : κ => n) (subfieldAux_53 κ n p) (monomial B 1) with hG
  set σ := ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) with hσ
  set y := valuesAux (s := s) (k := k) n z ρ pl with hy
  have hdegAux : ∀ a ∈ G.support, idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a = idlEqP p 1 B := fun a ha => by
    have e1 : idlEqP p (1 : κ → ℝ) B = idlEqP p (valLtOne2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [valLtOne2]
    rw [e1, finsuppEq_12 (p := p) (dep := depAux_58 κ n) (n := n) (fun _ => le_rfl) _ a,
      finsuppEq_12 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, finsuppEq_37 p B a ha]
  have hOT : ∀ S : Finset (ProjH (depAux_58 κ n)), S ⊆ G.support → ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ smDep5 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := subfieldSubfieldSubgroup (s := s) p hn hk ρ hρ a
      rw [hdegAux a (hS ha)] at h1
      have h2 := mulDep (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact depIffSupp4.2 fun b hb => (depIffSupp.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_23 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (y (.inl ()))
          (valLtOne2 (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ)) (intermediateFieldAux_2 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, depE9]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha2Aux := (Finset.mem_filter.1 ha).2
    have h1 := subfieldSubfieldSubgroup_2 (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ smDep7 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
        (valLtOne2 (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ)) (intermediateFieldAux_2 k s * N) := depIffSupp5.2 fun b hb => ha2Aux.trans_le (depIffSupp3.1 h1 b hb)
    have h3 := mulDep6 h2 (depIffSupp3.2 fun b _ => degNonneg (hω _) b : A ∈ smDep3 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hspecA : ∀ g : ι → Fin (trEnd ι n s k + 1), ∑ a ∈ G.support.filter (fun a => ¬ intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_23 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (y (.inr (.inr (i, g))))
          (valLtOne2 (subgroupAux_10 (ι := ι) (φ := Unit) κ i)) (2 * intermediateFieldAux_2 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨ha1Aux, ha2Aux⟩ := Finset.mem_filter.1 ha
    have hsplit : idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a = idlEqP p (valLtOne2 (univFilter_23 κ)) a + idlEqP p (valLtOne2 (univFilter_24 κ)) a := by
      rw [← addEq_111]; congr 1; funext toAffPt
      rcases toAffPt with ⟨b, c⟩; cases b <;> simp [valLtOne2, univFilter_23, univFilter_24]
    have hE : 2 * intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_24 κ)) a := by
      have := hdegAux a ha1Aux; push Not at ha2Aux; linarith
    have h1 := subgroupSubfield_2 (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (y (.inr (.inr (i, g))))
        (valLtOne2 (subgroupAux_10 (ι := ι) (φ := Unit) κ i)) (2 * intermediateFieldAux_2 k s * N) :=
      Submodule.mem_comap.2 (depIffSupp5.2 fun b hb => hE.trans_le (depIffSupp3.1 h1 b hb))
    have h3 := mulDep5 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold DepSubmodDepCond
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submodDep_8 p (subgroupAux_11 ι κ Unit n s) N y (singleLe κ n i) ⊔ submodDep_8 p (subgroupAux_11 ι κ Unit n s) N y (natAddZeta κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold singleLe
  refine qMemSubmodDep_7 p _ N y _ _ (hspecA _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hspecA _
open APF.PPM.WCP.SuppWt (qMemDep2 valNonneg21) in
/-- 借助整数运算证明条件 CardPrimeCond_7。 -/ theorem supEqSubfield [CardAbs] : CardPrimeCond_7 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A ElimCardValSubringCond DA _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hZModEq_7 : supId (κ := κ) (φ := Unit) (s := s) p (m + 1) C = ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support,
        subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
          ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) := by
    rw [← RenameXSupportMonomSubsetTheory.inlGt_2 (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← RenameXSupportMonomSubsetTheory.pointSubmod_3 (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i, eval10 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [RenameXSupportMonomSubsetTheory.pointSubmodGt]
  have hdegAux : ∀ J : ProjH (fun _ : ι => m + 1), subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
        ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈ smDep p _ _ 1 ElimCardValSubringCond := by
    intro J
    have hB := RenameXSupportMonomSubsetTheory.depMembership_18 (IntegerPrimeVanishingCriterion.CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (RenameXSupportMonomSubsetTheory.depUniv (p := p) i) (depMem J hC)
    have hH := RenameXSupportMonomSubsetTheory.monomialMemDep_2 (IntegerPrimeVanishingCriterion.CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s))
      (RenameXSupportMonomSubsetTheory.depAux_42 (p := p) Finset.univ i) J 1
    rw [RenameXSupportMonomSubsetTheory.pointSubmodGt, APF.PPM.WCP.SuppWt.univEqOne] at hB
    rw [APF.PPM.WCP.SuppWt.univEqOne] at hH
    exact qMemDep2 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mulDep hB hH)
  have hoff : ∀ J : ProjH (fun _ : ι => m + 1), idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N → ∀ i' : Fin s, i' < i →
      subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
        ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        smDep p _ _ (valLtOne2 (subgroupAux_10 κ i')) (2 * intermediateFieldAux_2 k s * N) := by
    intro J hJA i' hi'
    have hB := RenameXSupportMonomSubsetTheory.depMembership_18 (IntegerPrimeVanishingCriterion.CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s)) le_rfl
      (RenameXSupportMonomSubsetTheory.depPointSubmod (p := p) hi') (depMem J hC)
    have hH := RenameXSupportMonomSubsetTheory.monomialMemDep_2 (IntegerPrimeVanishingCriterion.CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s))
      (RenameXSupportMonomSubsetTheory.depAux_42 (p := p) (subgroupAux_10 κ i') i) J 1
    rw [RenameXSupportMonomSubsetTheory.pointSubmodGt] at hB
    exact qMemDep2 (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hJA) (mulDep hB hH)
  refine ⟨(isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), fun J hJA => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJA).2
    exact ⟨hJ', hdegAux J, hoff J hJ'⟩
  ·
    have hsplit : supId (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A - ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A := by
      rw [hZModEq_7, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hOT : ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        smDep5 p (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) N :=
      Submodule.sum_mem _ fun J _ => depIffSupp4.2 fun a ha => (depIffSupp.1 (mulDep (hdegAux J) hA) a ha).trans_lt hN
    have hptAux : ∀ g : ι → Fin (trEnd ι (m + 1) s k + 1), ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        smDep4 (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) (valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (valLtOne2 (subgroupAux_10 κ i)) (2 * intermediateFieldAux_2 k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J hJA => ?_
      have hJ' : 2 * intermediateFieldAux_2 k s * N < idlEqP p 1 J := not_le.1 (Finset.mem_filter.1 hJA).2
      have hI := RenameXSupportMonomSubsetTheory.monomialMemDep (IntegerPrimeVanishingCriterion.CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s))
        (IntegerPrimeVanishingCriterion.CardPrimeCond_7.depInl (p := p) i _ (IntegerPrimeVanishingCriterion.CardPrimeCond_7.valuesAux_2 (m + 1) z ρ pl i g)) hJ'
      have := mulDep5 (valNonneg21 _) hI (subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold singleLe
    refine IntegerPrimeVanishingCriterion.CardPrimeCond_7.qMemSubmodDep_7 _ _ (hptAux _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hptAux _
end Arithmetic.ConstTuple.RuleSystem.Over
end
end

section -- P.M78966
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
/-- 要求满足 SubmodZModCond_15 ξ κ。 -/
def PrimeNeZeroCond_36 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmodZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmodZModBotData ζ ξ κ → SubmodZModCond_26 ξ κ → SubmodZModCond_15 ξ κ
/-- 要求满足 SubmodZModCond_26 ξ κ。 -/
def PrimeNeZeroCond_44 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmodZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmodZModBotData ζ ξ κ → SubmodZModCond_27 ξ κ → SubmodZModCond_26 ξ κ
/-- 规定维特向量所需满足的全称条件。 -/
def PrimeNeZeroCond_84 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmodZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmodZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M),
    LocU (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    SubmodZModMatrixBotData ξ κ Z w top bot N s a b₁ c₁ → SubmodZModMatrixBotData ξ κ Z w top bot N s a b₂ c₂ →
    SubmodZModMatrixBotData ξ κ Z w top bot N s a (b₁ + b₂) (APF.RMA.box c₁ c₂)
/-- 规定维特向量所需满足的全称条件。 -/
def PrimeNeZeroCond_22 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmodZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmodZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a b : σ × Fin n → ℝ≥0), LocU (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) → (∀ β j, b (top β, j) = b (bot β, j)) →
    SubmodZModMatrixBotData ξ κ Z w top bot N s a b (BinFm.monEnd.coeffEqSupp (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) (ξ Z w b))
open Classical in
/-- 规定维特向量所需满足的全称条件。 -/
def PrimeNeZeroCond_51 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmodZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmodZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a : σ × Fin n → ℝ≥0) (β : B) (c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M),
    LocU (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) → IsUnitRelativeInequalityAtCond ξ κ Z w (top β) (bot β) (subAux_51 (top β) (bot β) a)
      (insert ((s.coeff 0 : ResGeo.PFC p)) (Finset.univ.image fun v => ((N v : WittVectorSubfieldCarrier p).coeff 0 : ResGeo.PFC p))) c →
    SubmodZModMatrixBotData ξ κ Z w top bot N s a (subAux_51 (top β) (bot β) a) c
/-- 用存在条件刻画与维特向量有关的性质。 -/ def SubmodZModCond_28 : Prop := PrimeSubfieldCond_2 → ModuleRealization.ArithAllDegreesFormCond_9 →
  PrimeNeZeroCond_5 fun {p} _ _ {_} {n} ζ ξ κ => SubmodZModCond_4 ξ → BaseSubmodZModBotData ζ ξ κ → SubmodZModCond_8 ζ ξ κ →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (ResGeo.PFC p)), α ≠ γ →
      LocU (fun ω α => Z α ω) → IsFrame w → (∀ l j, l ≠ α → l ≠ γ → e (l, j) = 0) →
      SubMem (fun j => e (α, j)) (fun j => e (γ, j)) → ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z w α γ e F c
/-- 要求满足 PrimeNeZeroCond_28。 -/
def ArithAllDegreesFormCond_101 : Prop := PrimeNeZeroCond_36 → PrimeNeZeroCond_44 → PrimeNeZeroCond_84 → PrimeNeZeroCond_22 → PrimeNeZeroCond_51 →
  SubmodZModCond_28 → ModuleRealization.ArithAllDegreesFormCond_9 → PrimeNeZeroCond_28
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M09817
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
/-- 规定维特向量所需满足的全称条件。 -/
def PrimeNeZeroCond_54 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmodZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmodZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M),
    LocU (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) → Function.Injective (fun v => (N v : ZMod p)) →
    SubmodZModMatrixBotData ξ κ Z w top bot N s a b₁ c₁ → SubmodZModMatrixBotData ξ κ Z w top bot N s a b₂ c₂ →
    SubmodZModMatrixBotData ξ κ Z w top bot N s a (b₁ + b₂) (APF.RMA.box c₁ c₂)
/-- 要求满足 PrimeNeZeroCond_28。 -/
def ArithAllDegreesFormCond_100 : Prop := PrimeNeZeroCond_36 → PrimeNeZeroCond_44 → PrimeNeZeroCond_54 → PrimeNeZeroCond_22 → PrimeNeZeroCond_51 →
  SubmodZModCond_28 → ModuleRealization.ArithAllDegreesFormCond_9 → PrimeNeZeroCond_28
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end
