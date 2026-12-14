import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget_P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedRemainder
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgression_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RightHalfPlaneLandau
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RectangleResidueMultiplicity
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.MellinDirichletIdentity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore_P02

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical Topology

open Complex MeasureTheory Set Filter ArithmeticFunction

noncomputable section

private lemma integral_logDeriv_gammaFactor_left_eq_zero {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    ∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
      trapezoidLaplace a b wLo wHi (((-1 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) = 0 := by
  let H : ℝ → ℂ := fun y =>
    trapezoidLaplace a b wLo wHi (((-1 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hH_int : Integrable H volume := by
    have h := integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (-1 / 2) t
    exact h.congr (Eventually.of_forall fun y => by dsimp [H]; norm_num)
  have hH_zero : ∫ y : ℝ, H y = 0 := by
    have h := integral_trapezoidLaplace_vertical_eq_zero hwLo hwHi hlo hab (-1 / 2) t
    simpa [H, show (((-1 / 2 : ℝ) : ℂ)) = (-1 / 2 : ℂ) by norm_num] using h
  let aψ : ℝ := if ψ⁻¹ (-1) = 1 then 0 else 1
  let zArg : ℝ → ℂ := fun y => (((3 / 2 : ℂ) - (y : ℂ) * I) + (aψ : ℂ)) / 2
  have hz_re : ∀ y : ℝ, (zArg y).re = (3 / 2 + aψ) / 2 := fun y => by
    dsimp [zArg]; norm_num
  have hz_im : ∀ y : ℝ, (zArg y).im = -y / 2 := fun y => by
    dsimp [zArg]; norm_num
  have haψ_bd : 0 ≤ aψ ∧ aψ ≤ 1 := by dsimp [aψ]; split_ifs <;> norm_num
  have hz_pos : ∀ y : ℝ, 0 < (zArg y).re := fun y => by rw [hz_re y]; linarith [haψ_bd.1]
  have hpt : ∀ y : ℝ,
      (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) * H y =
      ((-(Real.log Real.pi : ℂ) / 2 - (Real.eulerMascheroniConstant : ℂ) / 2) * H y) +
      ∑' k : ℕ, ((1 / 2 : ℂ) * digammaTerm k (zArg y) * H y) := by
    intro y
    have hre : 0 < ((3 / 2 : ℂ) - (y : ℂ) * I).re := by norm_num
    rw [logDeriv_gammaFactor_eq ψ⁻¹ hre]
    have harg : (if ψ⁻¹ (-1) = 1 then ((3 / 2 : ℂ) - (y : ℂ) * I) / 2
        else (((3 / 2 : ℂ) - (y : ℂ) * I) + 1) / 2) = zArg y := by
      dsimp [zArg, aψ]; split_ifs <;> simp
    have hdg : (if ψ⁻¹ (-1) = 1 then
        -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((3 / 2 : ℂ) - (y : ℂ) * I) / 2)
        else -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((((3 / 2 : ℂ) - (y : ℂ) * I) + 1) / 2)) =
        -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (zArg y) := by
      split_ifs with h <;> simp [zArg, aψ, h]
    rw [hdg, digamma_eq_digammaSeries (hz_pos y), digammaSeries]
    have hsum_k := summable_digammaTerm (hz_pos y)
    have hts : (1 / 2 : ℂ) * (∑' k : ℕ, digammaTerm k (zArg y)) * H y =
        ∑' k : ℕ, ((1 / 2 : ℂ) * digammaTerm k (zArg y) * H y) := by
      rw [← tsum_mul_left, ← tsum_mul_right]
    linear_combination hts
  let F : ℕ → ℝ → ℂ := fun k y => (1 / 2 : ℂ) * digammaTerm k (zArg y) * H y
  have hsqrt_int : Integrable (fun y : ℝ => Real.sqrt (1 + |y|) * ‖H y‖) volume := by
    have h := integrable_sqrt_mul_trapezoidLaplace hwLo hwHi hlo hab (-1 / 2) t
    exact h.congr (Eventually.of_forall fun y => by dsimp [H]; norm_num)
  have hsum_F : ∑' k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ ≠ ⊤ := by
    have hle_k : ∀ k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ ≤
        ENNReal.ofReal (2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) *
          ∫⁻ y : ℝ, ENNReal.ofReal (Real.sqrt (1 + |y|) * ‖H y‖) := by
      intro k
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      dsimp [F]
      rw [← ofReal_norm, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have ham := norm_digammaTerm_le_amgm (z := zArg y) (by rw [hz_re]; linarith [haψ_bd.1])
        (by rw [hz_re]; linarith [haψ_bd.2]) k
      have h2im : 2 * |(zArg y).im| = |y| := by
        rw [hz_im, abs_div, abs_neg, abs_two]; ring
      rw [h2im] at ham
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := mul_le_mul_of_nonneg_right ham (norm_nonneg (H y))
      have h2 : (1 / 2 : ℝ) * (4 * Real.sqrt (1 + |y|) / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * ‖H y‖) =
          2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * (Real.sqrt (1 + |y|) * ‖H y‖) := by ring
      linarith
    have hsum_p : Summable (fun k : ℕ => 2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
      have h := (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)).comp_injective Nat.succ_injective
      simpa [Function.comp_def, div_eq_mul_inv] using h.mul_left 2
    have htsum_le : (∑' k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ) ≤
        (∑' k : ℕ, ENNReal.ofReal (2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)))) *
          ∫⁻ y : ℝ, ENNReal.ofReal (Real.sqrt (1 + |y|) * ‖H y‖) := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hle_k
    have h2_ne : ∫⁻ y : ℝ, ENNReal.ofReal (Real.sqrt (1 + |y|) * ‖H y‖) ≠ ⊤ := by
      refine (lt_of_le_of_lt (lintegral_mono fun y => ?_) hsqrt_int.2).ne
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ h2_ne) htsum_le
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_p]
    exact ENNReal.ofReal_ne_top
  have hmeas_F : ∀ k : ℕ, AEStronglyMeasurable (F k) volume := fun k => by
    have hz_cont : Continuous zArg :=
      (((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).add continuous_const).div_const 2)
    have hdt_cont : Continuous (fun y : ℝ => digammaTerm k (zArg y)) := by
      unfold digammaTerm
      refine continuous_const.sub ((hz_cont.add continuous_const).inv₀ fun y => ?_)
      exact Complex.ne_zero_of_re_pos (by simp; linarith [hz_pos y, Nat.cast_nonneg (α := ℝ) k])
    have hH_cont : Continuous H :=
      (differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
    exact ((continuous_const.mul hdt_cont).mul hH_cont).aestronglyMeasurable
  have hterm_zero : ∀ k : ℕ, ∫ y : ℝ, F k y = 0 := by
    intro k
    set c : ℝ := 2 * (k : ℝ) + aψ + 3 / 2
    have hc_pos : 0 < c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) k, haψ_bd.1]
    have hsplit : ∀ y : ℝ, F k y =
        (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y - ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y := by
      intro y
      dsimp [F, digammaTerm, zArg, c]
      have hzk : (((3 / 2 : ℂ) - (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ)) =
          ((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) / 2 - (y : ℂ) * I / 2 := by push_cast; ring
      have hinv2 : (1 / 2 : ℂ) * (((3 / 2 : ℂ) - (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ))⁻¹ =
          (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) - (y : ℂ) * I)⁻¹ := by
        have hne : (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) - (y : ℂ) * I) ≠ 0 :=
          Complex.ne_zero_of_re_pos (by simp; linarith [hc_pos])
        have h2 : (((3 / 2 : ℂ) - (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ)) =
            (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) - (y : ℂ) * I) / 2 := by push_cast; ring
        rw [h2, inv_div]; field_simp [hne]
      calc (1 / 2 : ℂ) * ((((k + 1 : ℕ) : ℂ))⁻¹ - (((3 / 2 : ℂ) - (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ))⁻¹) * H y
          = ((1 / 2 : ℂ) * (((k + 1 : ℕ) : ℂ))⁻¹) * H y -
              ((1 / 2 : ℂ) * (((3 / 2 : ℂ) - (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ))⁻¹) * H y := by ring
        _ = (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y -
              (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) - (y : ℂ) * I)⁻¹ * H y := by rw [hinv2]; ring
    have hi1 : Integrable (fun y : ℝ => (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y) volume :=
      hH_int.const_mul _
    have hi2 : Integrable (fun y : ℝ => ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y) volume := by
      have hcont : Continuous (fun y : ℝ => ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y) := by
        have h1 : Continuous (fun y : ℝ => ((c : ℂ) - (y : ℂ) * I)⁻¹) :=
          (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).inv₀ fun y =>
            Complex.ne_zero_of_re_pos (by simp [hc_pos])
        have h2 : Continuous H :=
          (differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
        exact h1.mul h2
      refine (hH_int.norm.const_mul (1 / c)).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, norm_inv]
      have hge : c ≤ ‖(c : ℂ) - (y : ℂ) * I‖ := by
        simpa using Complex.re_le_norm ((c : ℂ) - (y : ℂ) * I)
      exact mul_le_mul_of_nonneg_right
        (by rw [one_div]; exact inv_anti₀ hc_pos hge) (norm_nonneg _)
    calc ∫ y : ℝ, F k y
        = ∫ y : ℝ, ((1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y - ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y) :=
          integral_congr_ae (Eventually.of_forall hsplit)
      _ = (∫ y : ℝ, (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y) -
            (∫ y : ℝ, ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y) := integral_sub hi1 hi2
      _ = 0 := by
          rw [integral_const_mul, hH_zero, mul_zero, zero_sub, neg_eq_zero]
          have h := integral_inv_sub_I_mul_trapezoidLaplace hwLo hwHi hlo hab (-1 / 2) t hc_pos
          simpa [H, show (((-1 / 2 : ℝ) : ℂ)) = (-1 / 2 : ℂ) by norm_num] using h
  have hsum_int : Integrable (fun y : ℝ => ∑' k : ℕ, F k y) volume := by
    have hmeas_tsum : AEStronglyMeasurable (fun y : ℝ => ∑' k : ℕ, F k y) volume :=
      AEStronglyMeasurable.tsum hmeas_F
    refine ⟨hmeas_tsum, ?_⟩
    have hpt_le : ∀ y : ℝ, ‖∑' k : ℕ, F k y‖ₑ ≤ ∑' k : ℕ, ‖F k y‖ₑ := fun y => eNorm_tsum_le_tsum_eNorm
    calc ∫⁻ y : ℝ, ‖∑' k : ℕ, F k y‖ₑ
        ≤ ∫⁻ y : ℝ, ∑' k : ℕ, ‖F k y‖ₑ := lintegral_mono hpt_le
      _ = ∑' k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ := lintegral_tsum fun k => (hmeas_F k).eNorm
      _ < ⊤ := lt_top_iff_ne_top.mpr hsum_F
  calc ∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) * H y
      = ∫ y : ℝ, ((-(Real.log Real.pi : ℂ) / 2 - (Real.eulerMascheroniConstant : ℂ) / 2) * H y +
          ∑' k : ℕ, F k y) := integral_congr_ae (Eventually.of_forall hpt)
    _ = (∫ y : ℝ, (-(Real.log Real.pi : ℂ) / 2 - (Real.eulerMascheroniConstant : ℂ) / 2) * H y) +
          (∫ y : ℝ, ∑' k : ℕ, F k y) := integral_add (hH_int.const_mul _) hsum_int
    _ = 0 := by
        rw [integral_const_mul, hH_zero, mul_zero, zero_add,
          MeasureTheory.integral_tsum hmeas_F hsum_F]
        simp [hterm_zero]

private lemma norm_integral_logDeriv_gammaFactor_right_le {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    ‖(1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) *
        trapezoidLaplace a b wLo wHi (((3 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
      windowIntegral a b wLo wHi * (Real.exp (-(a - wLo) / 2) / (1 - Real.exp (-2 * (a - wLo)))) := by
  let H : ℝ → ℂ := fun y =>
    trapezoidLaplace a b wLo wHi (((3 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hH_int : Integrable H volume := by
    have h := integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (3 / 2) t
    exact h.congr (Eventually.of_forall fun y => by dsimp [H]; norm_num)
  have hH_zero : ∫ y : ℝ, H y = 0 := by
    have h := integral_trapezoidLaplace_vertical_eq_zero hwLo hwHi hlo hab (3 / 2) t
    simpa [H, show (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) by norm_num] using h
  let aψ : ℝ := if ψ (-1) = 1 then 0 else 1
  let zArg : ℝ → ℂ := fun y => (((3 / 2 : ℂ) + (y : ℂ) * I) + (aψ : ℂ)) / 2
  have hz_re : ∀ y : ℝ, (zArg y).re = (3 / 2 + aψ) / 2 := fun y => by dsimp [zArg]; norm_num
  have hz_im : ∀ y : ℝ, (zArg y).im = y / 2 := fun y => by dsimp [zArg]; norm_num
  have haψ_bd : 0 ≤ aψ ∧ aψ ≤ 1 := by dsimp [aψ]; split_ifs <;> norm_num
  have hz_pos : ∀ y : ℝ, 0 < (zArg y).re := fun y => by rw [hz_re y]; linarith [haψ_bd.1]
  have hpt : ∀ y : ℝ,
      (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) * H y =
      ((-(Real.log Real.pi : ℂ) / 2 - (Real.eulerMascheroniConstant : ℂ) / 2) * H y) +
      ∑' k : ℕ, ((1 / 2 : ℂ) * digammaTerm k (zArg y) * H y) := by
    intro y
    have hre : 0 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by norm_num
    rw [logDeriv_gammaFactor_eq ψ hre]
    have hdg : (if ψ (-1) = 1 then
        -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((3 / 2 : ℂ) + (y : ℂ) * I) / 2)
        else -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((((3 / 2 : ℂ) + (y : ℂ) * I) + 1) / 2)) =
        -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (zArg y) := by
      split_ifs with h <;> simp [zArg, aψ, h]
    rw [hdg, digamma_eq_digammaSeries (hz_pos y), digammaSeries]
    have hts : (1 / 2 : ℂ) * (∑' k : ℕ, digammaTerm k (zArg y)) * H y =
        ∑' k : ℕ, ((1 / 2 : ℂ) * digammaTerm k (zArg y) * H y) := by
      rw [← tsum_mul_left, ← tsum_mul_right]
    linear_combination hts
  let F : ℕ → ℝ → ℂ := fun k y => (1 / 2 : ℂ) * digammaTerm k (zArg y) * H y
  have hsqrt_int : Integrable (fun y : ℝ => Real.sqrt (1 + |y|) * ‖H y‖) volume := by
    have h := integrable_sqrt_mul_trapezoidLaplace hwLo hwHi hlo hab (3 / 2) t
    exact h.congr (Eventually.of_forall fun y => by dsimp [H]; norm_num)
  have hsum_F : ∑' k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ ≠ ⊤ := by
    have hle_k : ∀ k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ ≤
        ENNReal.ofReal (2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) *
          ∫⁻ y : ℝ, ENNReal.ofReal (Real.sqrt (1 + |y|) * ‖H y‖) := by
      intro k
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      dsimp [F]
      rw [← ofReal_norm, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have ham := norm_digammaTerm_le_amgm (z := zArg y) (by rw [hz_re]; linarith [haψ_bd.1])
        (by rw [hz_re]; linarith [haψ_bd.2]) k
      have h2im : 2 * |(zArg y).im| = |y| := by
        rw [hz_im, abs_div, abs_two]; ring
      rw [h2im] at ham
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := mul_le_mul_of_nonneg_right ham (norm_nonneg (H y))
      have h2 : (1 / 2 : ℝ) * (4 * Real.sqrt (1 + |y|) / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * ‖H y‖) =
          2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * (Real.sqrt (1 + |y|) * ‖H y‖) := by ring
      linarith
    have hsum_p : Summable (fun k : ℕ => 2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
      have h := (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)).comp_injective Nat.succ_injective
      simpa [Function.comp_def, div_eq_mul_inv] using h.mul_left 2
    have htsum_le : (∑' k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ) ≤
        (∑' k : ℕ, ENNReal.ofReal (2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)))) *
          ∫⁻ y : ℝ, ENNReal.ofReal (Real.sqrt (1 + |y|) * ‖H y‖) := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hle_k
    have h2_ne : ∫⁻ y : ℝ, ENNReal.ofReal (Real.sqrt (1 + |y|) * ‖H y‖) ≠ ⊤ := by
      refine (lt_of_le_of_lt (lintegral_mono fun y => ?_) hsqrt_int.2).ne
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ h2_ne) htsum_le
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_p]
    exact ENNReal.ofReal_ne_top
  have hmeas_F : ∀ k : ℕ, AEStronglyMeasurable (F k) volume := fun k => by
    have hz_cont : Continuous zArg :=
      (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const).div_const 2)
    have hdt_cont : Continuous (fun y : ℝ => digammaTerm k (zArg y)) := by
      unfold digammaTerm
      refine continuous_const.sub ((hz_cont.add continuous_const).inv₀ fun y => ?_)
      exact Complex.ne_zero_of_re_pos (by simp; linarith [hz_pos y, Nat.cast_nonneg (α := ℝ) k])
    have hH_cont : Continuous H :=
      (differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
    exact ((continuous_const.mul hdt_cont).mul hH_cont).aestronglyMeasurable
  have hterm_val : ∀ k : ℕ,
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F k y =
        -(∫ u in (a - wLo)..(b + wHi),
            ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
              Complex.exp (-((2 * (k : ℝ) + aψ + 1 / 2 : ℝ) : ℂ) * (u : ℂ) - I * (t : ℂ) * (u : ℂ))) := by
    intro k
    set c : ℝ := 2 * (k : ℝ) + aψ + 3 / 2
    have hc_pos : 0 < c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) k, haψ_bd.1]
    have hsplit : ∀ y : ℝ, F k y =
        (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y - ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y := by
      intro y
      dsimp [F, digammaTerm, zArg, c]
      have hinv2 : (1 / 2 : ℂ) * (((3 / 2 : ℂ) + (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ))⁻¹ =
          (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := by
        have hne : (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) ≠ 0 :=
          Complex.ne_zero_of_re_pos (by simp; linarith [hc_pos])
        have h2 : (((3 / 2 : ℂ) + (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ)) =
            (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) / 2 := by push_cast; ring
        rw [h2, inv_div]; field_simp [hne]
      calc (1 / 2 : ℂ) * ((((k + 1 : ℕ) : ℂ))⁻¹ - (((3 / 2 : ℂ) + (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ))⁻¹) * H y
          = ((1 / 2 : ℂ) * (((k + 1 : ℕ) : ℂ))⁻¹) * H y -
              ((1 / 2 : ℂ) * (((3 / 2 : ℂ) + (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ))⁻¹) * H y := by ring
        _ = (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y -
              (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ * H y := by rw [hinv2]; ring
    have hi1 : Integrable (fun y : ℝ => (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y) volume :=
      hH_int.const_mul _
    have hi2 : Integrable (fun y : ℝ => ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y) volume := by
      have hcont : Continuous (fun y : ℝ => ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y) := by
        have h1 : Continuous (fun y : ℝ => ((c : ℂ) + (y : ℂ) * I)⁻¹) :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ fun y =>
            Complex.ne_zero_of_re_pos (by simp [hc_pos])
        have h2 : Continuous H :=
          (differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
        exact h1.mul h2
      refine (hH_int.norm.const_mul (1 / c)).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, norm_inv]
      have hge : c ≤ ‖(c : ℂ) + (y : ℂ) * I‖ := by
        simpa using Complex.re_le_norm ((c : ℂ) + (y : ℂ) * I)
      exact mul_le_mul_of_nonneg_right
        (by rw [one_div]; exact inv_anti₀ hc_pos hge) (norm_nonneg _)
    have hsub_eq : ∫ y : ℝ, F k y = -(∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y) := by
      calc ∫ y : ℝ, F k y
          = ∫ y : ℝ, ((1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y - ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y) :=
            integral_congr_ae (Eventually.of_forall hsplit)
        _ = (∫ y : ℝ, (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y) -
              (∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y) := integral_sub hi1 hi2
        _ = -(∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y) := by
            rw [integral_const_mul, hH_zero, mul_zero, zero_sub]
    rw [hsub_eq, mul_neg]
    congr 1
    have h := integral_inv_add_I_mul_trapezoidLaplace hwLo hwHi hlo hab (3 / 2) t hc_pos
    have hc_sub : c - 3 / 2 + 1 / 2 = 2 * (k : ℝ) + aψ + 1 / 2 := by dsimp [c]; ring
    rw [hc_sub] at h
    simpa [H, show (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) by norm_num] using h
  have hterm_norm : ∀ k : ℕ,
      ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F k y‖ ≤
        windowIntegral a b wLo wHi * Real.exp (-(a - wLo) / 2) * (Real.exp (-2 * (a - wLo))) ^ k := by
    intro k
    rw [hterm_val k, norm_neg]
    have hle : a - wLo ≤ b + wHi := by linarith
    have hint_win : IntervalIntegrable (fun u : ℝ => trapezoidWindow a b wLo wHi u / u) volume (a - wLo) (b + wHi) :=
      ((continuous_trapezoidWindow hwLo hwHi).continuousOn.div continuousOn_id fun u hu => by
        rw [Set.uIcc_of_le hle] at hu; dsimp only [id]; linarith [hu.1]).intervalIntegrable
    have hcont_c : ContinuousOn
        (fun u : ℝ => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
          Complex.exp (-((2 * (k : ℝ) + aψ + 1 / 2 : ℝ) : ℂ) * (u : ℂ) - I * (t : ℂ) * (u : ℂ)))
        (Set.uIcc (a - wLo) (b + wHi)) :=
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuous_trapezoidWindow hwLo hwHi).continuousOn.div continuousOn_id fun u hu => by
          rw [Set.uIcc_of_le hle] at hu; dsimp only [id]; linarith [hu.1])).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).sub
            (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    have hexp_eq : Real.exp (-(a - wLo) / 2) * (Real.exp (-2 * (a - wLo))) ^ k =
        Real.exp (-(2 * (k : ℝ) + 1 / 2) * (a - wLo)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    calc ‖∫ u in (a - wLo)..(b + wHi),
            ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
              Complex.exp (-((2 * (k : ℝ) + aψ + 1 / 2 : ℝ) : ℂ) * (u : ℂ) - I * (t : ℂ) * (u : ℂ))‖
        ≤ ∫ u in (a - wLo)..(b + wHi),
            ‖((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
              Complex.exp (-((2 * (k : ℝ) + aψ + 1 / 2 : ℝ) : ℂ) * (u : ℂ) - I * (t : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ u in (a - wLo)..(b + wHi),
            (trapezoidWindow a b wLo wHi u / u) * Real.exp (-(2 * (k : ℝ) + 1 / 2) * (a - wLo)) := by
          refine intervalIntegral.integral_mono_on hle hcont_c.norm.intervalIntegrable
            (hint_win.mul_const _) fun u hu => ?_
          have hu_pos : 0 < u := lt_of_lt_of_le hlo hu.1
          have hnn : 0 ≤ trapezoidWindow a b wLo wHi u / u :=
            div_nonneg (trapezoidWindow_nonneg _ _ _ _ _) hu_pos.le
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, Complex.norm_exp]
          have hre : (-((2 * (k : ℝ) + aψ + 1 / 2 : ℝ) : ℂ) * (u : ℂ) - I * (t : ℂ) * (u : ℂ)).re =
              -(2 * (k : ℝ) + aψ + 1 / 2) * u := by simp
          rw [hre]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hnn
          have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith [haψ_bd.1, hu.1]
      _ = (∫ u in (a - wLo)..(b + wHi), trapezoidWindow a b wLo wHi u / u) *
            Real.exp (-(2 * (k : ℝ) + 1 / 2) * (a - wLo)) := intervalIntegral.integral_mul_const _ _
      _ = windowIntegral a b wLo wHi * Real.exp (-(a - wLo) / 2) * (Real.exp (-2 * (a - wLo))) ^ k := by
          rw [integral_trapezoidWindow_div_eq hwLo hwHi hlo hab, ← hexp_eq]; ring
  have hsum_int : Integrable (fun y : ℝ => ∑' k : ℕ, F k y) volume := by
    have hmeas_tsum : AEStronglyMeasurable (fun y : ℝ => ∑' k : ℕ, F k y) volume :=
      AEStronglyMeasurable.tsum hmeas_F
    refine ⟨hmeas_tsum, ?_⟩
    have hpt_le : ∀ y : ℝ, ‖∑' k : ℕ, F k y‖ₑ ≤ ∑' k : ℕ, ‖F k y‖ₑ := fun y => eNorm_tsum_le_tsum_eNorm
    calc ∫⁻ y : ℝ, ‖∑' k : ℕ, F k y‖ₑ
        ≤ ∫⁻ y : ℝ, ∑' k : ℕ, ‖F k y‖ₑ := lintegral_mono hpt_le
      _ = ∑' k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ := lintegral_tsum fun k => (hmeas_F k).eNorm
      _ < ⊤ := lt_top_iff_ne_top.mpr hsum_F
  have hrew : (1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) * H y =
      ∑' k : ℕ, (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F k y := by
    have hint_eq : ∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) * H y =
        ∑' k : ℕ, ∫ y : ℝ, F k y := by
      calc _ = ∫ y : ℝ, ((-(Real.log Real.pi : ℂ) / 2 - (Real.eulerMascheroniConstant : ℂ) / 2) * H y +
              ∑' k : ℕ, F k y) := integral_congr_ae (Eventually.of_forall hpt)
        _ = (∫ y : ℝ, (-(Real.log Real.pi : ℂ) / 2 - (Real.eulerMascheroniConstant : ℂ) / 2) * H y) +
              (∫ y : ℝ, ∑' k : ℕ, F k y) := integral_add (hH_int.const_mul _) hsum_int
        _ = ∑' k : ℕ, ∫ y : ℝ, F k y := by
            rw [integral_const_mul, hH_zero, mul_zero, zero_add,
              MeasureTheory.integral_tsum hmeas_F hsum_F]
    rw [hint_eq, ← tsum_mul_left]
  rw [hrew]
  have hr_lt1 : Real.exp (-2 * (a - wLo)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_geom : Summable (fun k : ℕ =>
      windowIntegral a b wLo wHi * Real.exp (-(a - wLo) / 2) * (Real.exp (-2 * (a - wLo))) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt1).mul_left _
  have hsum_norm : Summable (fun k : ℕ => ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F k y‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm hsum_geom
  calc ‖∑' k : ℕ, (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F k y‖
      ≤ ∑' k : ℕ, ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F k y‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, windowIntegral a b wLo wHi * Real.exp (-(a - wLo) / 2) * (Real.exp (-2 * (a - wLo))) ^ k :=
        hsum_norm.tsum_le_tsum hterm_norm hsum_geom
    _ = windowIntegral a b wLo wHi * Real.exp (-(a - wLo) / 2) * (1 - Real.exp (-2 * (a - wLo)))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt1]
    _ = windowIntegral a b wLo wHi * (Real.exp (-(a - wLo) / 2) / (1 - Real.exp (-2 * (a - wLo)))) := by
        ring

private lemma exists_good_shift_height_completedLFunction_log {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {M : ℕ} (hM : 4 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), -1 / 2 ≤ x → x ≤ 3 / 2 → (y = T' ∨ y = -T') →
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I)‖ ≤
            3010 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
  have hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine :=
    CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2 :=
    fun s h1 h2 h0 => hPrimLine f ψ hprim s h1 h2 h0
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by lia : 2 ≤ M)
  obtain ⟨T', hT1, hT2, hgood⟩ := SmoothExplicitFormula.exists_good_shift_height_LFunction ψ hψ hLine hM2
  refine ⟨T', hT1, hT2, fun x y hx1 hx2 hy => ?_⟩
  set s : ℂ := (x : ℂ) + (y : ℂ) * I
  set Lmax : ℝ := Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  have hLmax_ge6 : 6 ≤ Lmax := by
    have h680 : Real.exp 6 ≤ 680 * ((M : ℝ) + 3) := by
      have he1 := Real.exp_one_lt_d9
      have he6 : Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [he6]
      have hp : (Real.exp 1) ^ (6 : ℕ) ≤ (2.72 : ℝ) ^ (6 : ℕ) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 6
      norm_num at hp; linarith
    have hl2 : 6 ≤ Real.log (680 * ((M : ℝ) + 3)) := (Real.le_log_iff_exp_le (by positivity)).mpr h680
    dsimp [Lmax]; linarith
  have hy_abs : |y| = T' := by
    rcases hy with rfl | rfl
    · exact abs_of_pos (lt_of_lt_of_le (by positivity) hT1)
    · rw [abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) hT1)]
  have hs_ne0 : DirichletCharacter.completedLFunction ψ s ≠ 0 := by
    intro hc0
    rcases (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s).mp hc0 with ⟨hhalf, hLz⟩
    have hx_eq : x = 1 / 2 := by simpa [s] using hhalf
    exact (hgood x y (by linarith) hx2 hy).1 hLz
  refine ⟨hs_ne0, ?_⟩
  have hnorm_s : ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 3 / 2 →
      6 + (5 / 2 : ℝ) * Real.log (2 + ‖(u : ℂ) + (y : ℂ) * I‖) ≤ 10 * Lmax := by
    intro u hu1 hu2
    have hns : 2 + ‖(u : ℂ) + (y : ℂ) * I‖ ≤ 680 * ((M : ℝ) + 3) := by
      have htri := Complex.norm_le_abs_re_add_abs_im ((u : ℂ) + (y : ℂ) * I)
      have hre : |((u : ℂ) + (y : ℂ) * I).re| = u := by simp [abs_of_pos (by linarith : 0 < u)]
      have him : |((u : ℂ) + (y : ℂ) * I).im| = T' := by simp [hy_abs]
      rw [hre, him] at htri
      linarith [hT2, hM2]
    have hlog := Real.log_le_log (by positivity) hns
    have hle_L : Real.log (680 * ((M : ℝ) + 3)) ≤ Lmax := by dsimp [Lmax]; linarith
    linarith
  rcases le_or_gt (1 / 2 : ℝ) x with hxhalf | hxhalf
  · obtain ⟨hL_ne, hL_bd⟩ := hgood x y (by linarith) hx2 hy
    rw [completedLFunction_logDeriv_eq_right' ψ hψ (by dsimp [s]; simp; linarith) hL_ne]
    have hg_bd := (norm_logDeriv_gammaFactor_le_log ψ (s := s) (by dsimp [s]; simp; linarith)).trans
      (hnorm_s x hxhalf hx2)
    have htri := norm_add_le
      (deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)
      (deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s)
    nlinarith
  ·
    have h1x_lo : 1 / 2 ≤ 1 - x := by linarith
    have h1x_hi : 1 - x ≤ 3 / 2 := by linarith
    have h1s_eq : 1 - s = ((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
      dsimp [s]; push_cast; ring
    have hconj_1s : starRingEnd ℂ (1 - s) = ((1 - x : ℝ) : ℂ) + (y : ℂ) * I := by
      rw [h1s_eq, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    obtain ⟨hL_ne_conj, hL_bd_conj⟩ := hgood (1 - x) y (by linarith) h1x_hi hy
    have hL_inv_ne : DirichletCharacter.LFunction ψ⁻¹ (1 - s) ≠ 0 := by
      rw [LFunction_inv_eq_conj ψ hψ (1 - s), hconj_1s]
      exact (map_ne_zero (starRingEnd ℂ)).mpr hL_ne_conj
    have hL_inv_bd : ‖deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) /
        DirichletCharacter.LFunction ψ⁻¹ (1 - s)‖ ≤ 3000 * Lmax ^ 2 := by
      rw [logDeriv_LFunction_inv_eq_conj ψ hψ (1 - s), hconj_1s, Complex.norm_conj]
      exact hL_bd_conj
    have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hs_ne0
    rw [← norm_neg, hfe, completedLFunction_logDeriv_eq_right' ψ⁻¹ (inv_ne_one.mpr hψ)
      (by rw [h1s_eq]; simp; linarith) hL_inv_ne]
    have hg_bd : ‖deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) /
        DirichletCharacter.gammaFactor ψ⁻¹ (1 - s)‖ ≤ 10 * Lmax := by
      have h1 := norm_logDeriv_gammaFactor_le_log ψ⁻¹ (s := 1 - s) (by rw [h1s_eq]; simp; linarith)
      have hne_norm : ‖1 - s‖ = ‖((1 - x : ℝ) : ℂ) + (y : ℂ) * I‖ := by
        rw [← hconj_1s, Complex.norm_conj]
      rw [hne_norm] at h1
      exact h1.trans (hnorm_s (1 - x) h1x_lo h1x_hi)
    have htri1 := norm_add_le (Real.log (f : ℝ) : ℂ)
      (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s) +
        deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s))
    have htri2 := norm_add_le
      (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s))
      (deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s))
    have hlf : ‖(Real.log (f : ℝ) : ℂ)‖ ≤ Lmax := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn]
      dsimp [Lmax]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 680 * ((M : ℝ) + 3) by linarith)]
    nlinarith

private lemma tendsto_log_sq_div_sub_sq_zero (c₁ c₂ : ℝ) :
    Tendsto (fun M : ℕ => (c₁ + Real.log (680 * ((M : ℝ) + 3))) ^ 2 / ((M : ℝ) - c₂) ^ 2)
      atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun M : ℕ => Real.log (680 * ((M : ℝ) + 3)) / ((M : ℝ) - c₂)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have harg : Tendsto (fun M : ℕ => 680 * ((M : ℝ) + 3)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hratio : Tendsto (fun M : ℕ => (680 * ((M : ℝ) + 3)) / ((M : ℝ) - c₂)) atTop (𝓝 680) := by
      have hev : (fun M : ℕ => (680 * ((M : ℝ) + 3)) / ((M : ℝ) - c₂)) =ᶠ[atTop]
          fun M : ℕ => (680 * (1 + 3 / (M : ℝ))) / (1 - c₂ / (M : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
        have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
        field_simp [hM0]
      refine Tendsto.congr' hev.symm ?_
      have h3 : Tendsto (fun M : ℕ => 3 / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hc : Tendsto (fun M : ℕ => c₂ / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hnum : Tendsto (fun M : ℕ => 680 * (1 + 3 / (M : ℝ))) atTop (𝓝 (680 * (1 + 0))) :=
        (tendsto_const_nhds.add h3).const_mul (680 : ℝ)
      rw [add_zero, mul_one] at hnum
      have hden : Tendsto (fun M : ℕ => 1 - c₂ / (M : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hc
      rw [sub_zero] at hden
      have hdiv : Tendsto (fun M : ℕ => (680 * (1 + 3 / (M : ℝ))) / (1 - c₂ / (M : ℝ))) atTop (𝓝 (680 / 1)) :=
        hnum.div hden one_ne_zero
      simpa using hdiv
    have hprod := (h1.comp harg).mul hratio
    simp only [zero_mul, Function.comp_def] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
    have hpos : 680 * ((M : ℝ) + 3) ≠ 0 := by positivity
    field_simp [hpos]
  have hc1_div : Tendsto (fun M : ℕ => c₁ / ((M : ℝ) - c₂)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsum : Tendsto (fun M : ℕ => (c₁ + Real.log (680 * ((M : ℝ) + 3))) / ((M : ℝ) - c₂)) atTop (𝓝 0) := by
    simpa [add_div] using hc1_div.add hlog_div
  simpa [div_pow] using hsum.pow 2

private lemma integrable_log_mul_trapezoidLaplace {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (σ t : ℝ) :
    Integrable (fun y : ℝ => Real.log (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) *
      ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖) volume := by
  have hsqrt := integrable_sqrt_mul_trapezoidLaplace hwLo hwHi hlo hab σ t
  have hcont : Continuous (fun y : ℝ => Real.log (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) *
      ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖) :=
    ((continuous_const.add
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm).log
        (fun y => (by positivity : (0 : ℝ) < 2 + ‖(σ : ℂ) + (y : ℂ) * I‖).ne')).mul
      ((differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)).norm
  let C : ℝ := 2 + 2 * Real.sqrt (2 + |σ|)
  refine (hsqrt.const_mul C).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hlog_nn : 0 ≤ Real.log (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) :=
    Real.log_nonneg (by linarith [norm_nonneg ((σ : ℂ) + (y : ℂ) * I)])
  rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (norm_nonneg _))]
  have hlog_le : Real.log (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) ≤ C * Real.sqrt (1 + |y|) := by
    have htri := Complex.norm_le_abs_re_add_abs_im ((σ : ℂ) + (y : ℂ) * I)
    have hre : |((σ : ℂ) + (y : ℂ) * I).re| = |σ| := by simp
    have him : |((σ : ℂ) + (y : ℂ) * I).im| = |y| := by simp
    rw [hre, him] at htri
    have h1 : Real.log (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) ≤ 2 * Real.sqrt (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) := by
      have hpos : 0 < 2 + ‖(σ : ℂ) + (y : ℂ) * I‖ := by positivity
      have hls := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
      have hlog_sq : Real.log (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) =
          2 * Real.log (Real.sqrt (2 + ‖(σ : ℂ) + (y : ℂ) * I‖)) := by
        rw [Real.log_sqrt hpos.le]; ring
      linarith
    have h2 : Real.sqrt (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) ≤ Real.sqrt (2 + |σ|) + Real.sqrt (1 + |y|) := by
      have hsq : 2 + ‖(σ : ℂ) + (y : ℂ) * I‖ ≤ (Real.sqrt (2 + |σ|) + Real.sqrt (1 + |y|)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [Real.sqrt_nonneg (2 + |σ|), Real.sqrt_nonneg (1 + |y|)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hsr1 : 1 ≤ Real.sqrt (1 + |y|) :=
      Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith [abs_nonneg y]))
    dsimp [C]; nlinarith [Real.sqrt_nonneg (2 + |σ|)]
  calc Real.log (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) *
        ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖
      ≤ (C * Real.sqrt (1 + |y|)) *
          ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ :=
        mul_le_mul_of_nonneg_right hlog_le (norm_nonneg _)
    _ = C * (Real.sqrt (1 + |y|) *
          ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖) := by ring

private lemma differentiableOn_gammaFactor_re_pos {f : ℕ} (ψ : DirichletCharacter ℂ f) :
    DifferentiableOn ℂ (DirichletCharacter.gammaFactor ψ) {z : ℂ | 0 < z.re} := by
  have hGammaR : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ Gammaℝ w := fun w hw => by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) w :=
      ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi))
    have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) w :=
      (Complex.differentiableAt_Gamma (w / 2) fun m => by
        intro heq; have hre := congrArg Complex.re heq
        simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]).comp w (differentiableAt_id.div_const 2)
    exact (h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun z => Gammaℝ_def z)
  rcases ψ.even_or_odd with hψe | hψo
  · have hfun : DirichletCharacter.gammaFactor ψ = Gammaℝ := funext hψe.gammaFactor_def
    rw [hfun]
    exact fun z hz => (hGammaR z hz).differentiableWithinAt
  · have hfun : DirichletCharacter.gammaFactor ψ = fun z => Gammaℝ (z + 1) := funext hψo.gammaFactor_def
    rw [hfun]
    intro z hz
    have h1 : 0 < (z + 1).re := by simp; linarith [show (0 : ℝ) < z.re from hz]
    exact ((hGammaR (z + 1) h1).comp z (differentiableAt_id.add (differentiableAt_const 1))).differentiableWithinAt

private lemma integrable_completedLogDeriv_mul_H_right
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1) (t : ℝ) :
    Integrable (fun y : ℝ =>
      (-(deriv (DirichletCharacter.completedLFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
        trapezoidLaplace a b wLo wHi (((3 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))) volume := by
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  let Hc : ℂ → ℂ := fun s => trapezoidLaplace a b wLo wHi (s - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hHc_diff : Differentiable ℂ Hc :=
    (differentiable_trapezoidLaplace hwLo hwHi hlo hab).comp (differentiable_id.sub (differentiable_const _))
  have hL_bd : ∀ y : ℝ,
      ‖-(deriv (DirichletCharacter.completedLFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))‖ ≤
        26 + (5 / 2 : ℝ) * Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) := by
    intro y
    set s : ℂ := (3 / 2 : ℂ) + (y : ℂ) * I
    have hsre : 3 / 2 ≤ s.re := by dsimp [s]; norm_num
    have hL_ne : DirichletCharacter.LFunction ψ s ≠ 0 := hGRH f ψ s (by linarith) (Or.inl hψ)
    rw [norm_neg, completedLFunction_logDeriv_eq_right' ψ hψ (by linarith) hL_ne]
    have h1 := norm_logDeriv_LFunction_three_halves_le ψ hsre
    have h2 := norm_logDeriv_gammaFactor_le_log ψ (by linarith : 1 / 2 ≤ s.re)
    have hs_eq : s = ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by dsimp [s]; norm_num
    rw [← hs_eq]
    exact (norm_add_le _ _).trans (by linarith)
  have hcont : Continuous (fun y : ℝ =>
      (-(deriv (DirichletCharacter.completedLFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
        Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    have hC_ne : ∀ y : ℝ, DirichletCharacter.completedLFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I) ≠ 0 := fun y hc0 => by
      have h := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine _).mp hc0).1; norm_num at h
    have hC_diff : Differentiable ℂ (DirichletCharacter.completedLFunction ψ) :=
      DirichletCharacter.differentiable_completedLFunction hψ
    have hd_cont : Continuous (deriv (DirichletCharacter.completedLFunction ψ)) :=
      continuousOn_univ.mp (hC_diff.differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn
    have hline : Continuous (fun y : ℝ => (3 / 2 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (((hd_cont.comp hline).div (hC_diff.continuous.comp hline) hC_ne).neg).mul
      (hHc_diff.continuous.comp hline)
  have hH_norm : Integrable (fun y : ℝ => ‖Hc ((3 / 2 : ℂ) + (y : ℂ) * I)‖) volume :=
    (integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (3 / 2) t).norm.congr
      (Eventually.of_forall fun y => by dsimp [Hc]; norm_num)
  have hlog_int : Integrable (fun y : ℝ => Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) *
      ‖Hc ((3 / 2 : ℂ) + (y : ℂ) * I)‖) volume :=
    (integrable_log_mul_trapezoidLaplace hwLo hwHi hlo hab (3 / 2) t).congr
      (Eventually.of_forall fun y => by dsimp [Hc]; norm_num)
  refine ((hH_norm.const_mul 26).add (hlog_int.const_mul (5 / 2))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  dsimp only [Pi.add_apply]; rw [norm_mul]
  have := mul_le_mul_of_nonneg_right (hL_bd y) (norm_nonneg (Hc ((3 / 2 : ℂ) + (y : ℂ) * I)))
  linarith

private lemma integrable_completedLogDeriv_mul_H_left
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1) (t : ℝ) :
    Integrable (fun y : ℝ =>
      (-(deriv (DirichletCharacter.completedLFunction ψ) ((-1 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((-1 / 2 : ℂ) + (y : ℂ) * I))) *
        trapezoidLaplace a b wLo wHi (((-1 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))) volume := by
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  let Hc : ℂ → ℂ := fun s => trapezoidLaplace a b wLo wHi (s - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hHc_diff : Differentiable ℂ Hc :=
    (differentiable_trapezoidLaplace hwLo hwHi hlo hab).comp (differentiable_id.sub (differentiable_const _))
  have hL_bd : ∀ y : ℝ,
      ‖-(deriv (DirichletCharacter.completedLFunction ψ) ((-1 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((-1 / 2 : ℂ) + (y : ℂ) * I))‖ ≤
        (Real.log (f : ℝ) + 26) + (5 / 2 : ℝ) * Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) := by
    intro y
    set s : ℂ := (-1 / 2 : ℂ) + (y : ℂ) * I
    have hc_ne : DirichletCharacter.completedLFunction ψ s ≠ 0 := fun hc0 => by
      have h := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s).mp hc0).1; dsimp [s] at h; norm_num at h
    rw [completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hc_ne]
    have h1s : 1 - s = (3 / 2 : ℂ) - (y : ℂ) * I := by dsimp [s]; ring
    have h1s_re : 3 / 2 ≤ (1 - s).re := by rw [h1s]; norm_num
    have hL_ne : DirichletCharacter.LFunction ψ⁻¹ (1 - s) ≠ 0 :=
      hGRH f ψ⁻¹ (1 - s) (by linarith) (Or.inl (inv_ne_one.mpr hψ))
    rw [completedLFunction_logDeriv_eq_right' ψ⁻¹ (inv_ne_one.mpr hψ) (by linarith) hL_ne]
    have h1 := norm_logDeriv_LFunction_three_halves_le ψ⁻¹ h1s_re
    have h2 := norm_logDeriv_gammaFactor_le_log ψ⁻¹ (by linarith : 1 / 2 ≤ (1 - s).re)
    have hnorm_eq : ‖1 - s‖ = ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
      have hconj : starRingEnd ℂ (1 - s) = ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by
        rw [h1s, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
        simp only [map_div₀, map_ofNat]; push_cast; ring
      rw [← hconj, Complex.norm_conj]
    rw [hnorm_eq] at h2
    have htri1 := norm_add_le (Real.log (f : ℝ) : ℂ)
      (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s) +
        deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s))
    have htri2 := norm_add_le
      (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s))
      (deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s))
    have hlf : ‖(Real.log (f : ℝ) : ℂ)‖ = Real.log (f : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn]
    linarith
  have hcont : Continuous (fun y : ℝ =>
      (-(deriv (DirichletCharacter.completedLFunction ψ) ((-1 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((-1 / 2 : ℂ) + (y : ℂ) * I))) *
        Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) := by
    have hC_ne : ∀ y : ℝ, DirichletCharacter.completedLFunction ψ ((-1 / 2 : ℂ) + (y : ℂ) * I) ≠ 0 := fun y hc0 => by
      have h := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine _).mp hc0).1; norm_num at h
    have hC_diff : Differentiable ℂ (DirichletCharacter.completedLFunction ψ) :=
      DirichletCharacter.differentiable_completedLFunction hψ
    have hd_cont : Continuous (deriv (DirichletCharacter.completedLFunction ψ)) :=
      continuousOn_univ.mp (hC_diff.differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn
    have hline : Continuous (fun y : ℝ => (-1 / 2 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (((hd_cont.comp hline).div (hC_diff.continuous.comp hline) hC_ne).neg).mul
      (hHc_diff.continuous.comp hline)
  have hH_norm : Integrable (fun y : ℝ => ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖) volume :=
    (integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (-1 / 2) t).norm.congr
      (Eventually.of_forall fun y => by dsimp [Hc]; norm_num)
  have hlog_int : Integrable (fun y : ℝ => Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) *
      ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖) volume := by
    have hsqrt := integrable_sqrt_mul_trapezoidLaplace hwLo hwHi hlo hab (-1 / 2) t
    have hc : Continuous (fun y : ℝ => Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) *
        ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖) :=
      ((continuous_const.add
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm).log
          (fun y => (by positivity : (0 : ℝ) < 2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖).ne')).mul
        ((hHc_diff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm)
    let C : ℝ := 2 + 2 * Real.sqrt (7 / 2)
    refine (hsqrt.const_mul C).mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have hlog_nn : 0 ≤ Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) :=
      Real.log_nonneg (by linarith [norm_nonneg (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)])
    rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (norm_nonneg _))]
    have htri := Complex.norm_le_abs_re_add_abs_im (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
    have hre : |(((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I).re| = 3 / 2 := by simp; norm_num
    have him : |(((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I).im| = |y| := by simp
    rw [hre, him] at htri
    have h1 : Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) ≤
        2 * Real.sqrt (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) := by
      have hpos : 0 < 2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by positivity
      have hls := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
      have hlog_sq : Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) =
          2 * Real.log (Real.sqrt (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖)) := by
        rw [Real.log_sqrt hpos.le]; ring
      linarith
    have h2 : Real.sqrt (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) ≤ Real.sqrt (7 / 2) + Real.sqrt (1 + |y|) := by
      have hsq : 2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ ≤ (Real.sqrt (7 / 2) + Real.sqrt (1 + |y|)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        nlinarith [Real.sqrt_nonneg (7 / 2), Real.sqrt_nonneg (1 + |y|)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hsr1 : 1 ≤ Real.sqrt (1 + |y|) :=
      Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith [abs_nonneg y]))
    have hlog_le : Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) ≤ C * Real.sqrt (1 + |y|) := by
      dsimp [C]; nlinarith [Real.sqrt_nonneg (7 / 2)]
    have hHc_eq : ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ =
        ‖trapezoidLaplace a b wLo wHi ((((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ := by
      dsimp [Hc]; norm_num
    rw [← hHc_eq]
    calc Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) * ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖
        ≤ (C * Real.sqrt (1 + |y|)) * ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ :=
          mul_le_mul_of_nonneg_right hlog_le (norm_nonneg _)
      _ = C * (Real.sqrt (1 + |y|) * ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖) := by ring
  refine ((hH_norm.const_mul (Real.log (f : ℝ) + 26)).add (hlog_int.const_mul (5 / 2))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  dsimp only [Pi.add_apply]; rw [norm_mul]
  have := mul_le_mul_of_nonneg_right (hL_bd y) (norm_nonneg (Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)))
  linarith

private lemma integral_completedLogDeriv_mul_H_left_eq_zero
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1) (t : ℝ) :
    ∫ y : ℝ,
      (-(deriv (DirichletCharacter.completedLFunction ψ) ((-1 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((-1 / 2 : ℂ) + (y : ℂ) * I))) *
        trapezoidLaplace a b wLo wHi (((-1 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) = 0 := by
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  let Hc : ℂ → ℂ := fun s => trapezoidLaplace a b wLo wHi (s - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hHc_diff : Differentiable ℂ Hc :=
    (differentiable_trapezoidLaplace hwLo hwHi hlo hab).comp (differentiable_id.sub (differentiable_const _))
  have hF_left_int := integrable_completedLogDeriv_mul_H_left hGRH hwLo hwHi hlo hab ψ hprim hψ t
  let F : ℂ → ℂ := fun s =>
    (-(deriv (DirichletCharacter.completedLFunction ψ) s /
        DirichletCharacter.completedLFunction ψ s)) * Hc s
  have hsplit : ∀ y : ℝ, F ((-1 / 2 : ℂ) + (y : ℂ) * I) =
      (Real.log (f : ℝ) : ℂ) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I) +
      (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
        DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I) +
      (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I) := by
    intro y
    set s : ℂ := (-1 / 2 : ℂ) + (y : ℂ) * I
    have hc_ne : DirichletCharacter.completedLFunction ψ s ≠ 0 := fun hc0 => by
      have h := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s).mp hc0).1
      dsimp [s] at h; norm_num at h
    have h1s : 1 - s = (3 / 2 : ℂ) - (y : ℂ) * I := by dsimp [s]; ring
    have hL_ne : DirichletCharacter.LFunction ψ⁻¹ (1 - s) ≠ 0 :=
      hGRH f ψ⁻¹ (1 - s) (by rw [h1s]; norm_num) (Or.inl (inv_ne_one.mpr hψ))
    dsimp [F]
    rw [completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hc_ne,
      completedLFunction_logDeriv_eq_right' ψ⁻¹ (inv_ne_one.mpr hψ) (by rw [h1s]; norm_num) hL_ne, h1s]
    ring
  have hi1 : Integrable (fun y : ℝ => (Real.log (f : ℝ) : ℂ) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) volume :=
    ((integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (-1 / 2) t).const_mul (Real.log (f : ℝ) : ℂ)).congr
      (Eventually.of_forall fun y => by dsimp [Hc]; norm_num)
  have hi2 : Integrable (fun y : ℝ =>
      (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
        DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
      Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) volume := by
    have hH_norm : Integrable (fun y : ℝ => ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖) volume :=
      (integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (-1 / 2) t).norm.congr
        (Eventually.of_forall fun y => by dsimp [Hc]; norm_num)
    have hcont : Continuous (fun y : ℝ =>
        (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
        Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) := by
      have hL_diff : Differentiable ℂ (DirichletCharacter.LFunction ψ⁻¹) :=
        DirichletCharacter.differentiable_LFunction (inv_ne_one.mpr hψ)
      have hd_cont : Continuous (deriv (DirichletCharacter.LFunction ψ⁻¹)) :=
        continuousOn_univ.mp (hL_diff.differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn
      have hline1 : Continuous (fun y : ℝ => (3 / 2 : ℂ) - (y : ℂ) * I) :=
        continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
      have hline2 : Continuous (fun y : ℝ => (-1 / 2 : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact ((hd_cont.comp hline1).div (hL_diff.continuous.comp hline1) fun y =>
        hGRH f ψ⁻¹ _ (by norm_num) (Or.inl (inv_ne_one.mpr hψ))).mul
        (hHc_diff.continuous.comp hline2)
    refine (hH_norm.const_mul 20).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_logDeriv_LFunction_three_halves_le ψ⁻¹ (by norm_num)) (norm_nonneg _)
  have hi3 : Integrable (fun y : ℝ =>
      (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
      Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) volume := by
    have heq : (fun y : ℝ =>
        (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
        Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ => F ((-1 / 2 : ℂ) + (y : ℂ) * I) -
          ((Real.log (f : ℝ) : ℂ) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I) +
            (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
              DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
            Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) := by
      ext y; linear_combination -(hsplit y)
    rw [heq]; exact hF_left_int.sub (hi1.add hi2)
  change ∫ y : ℝ, F ((-1 / 2 : ℂ) + (y : ℂ) * I) = 0
  calc ∫ y : ℝ, F ((-1 / 2 : ℂ) + (y : ℂ) * I)
      = ∫ y : ℝ, (((Real.log (f : ℝ) : ℂ) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I) +
          (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
          Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) +
          (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
            DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
          Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) :=
        integral_congr_ae (Eventually.of_forall hsplit)
    _ = (∫ y : ℝ, ((Real.log (f : ℝ) : ℂ) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I) +
          (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
          Hc ((-1 / 2 : ℂ) + (y : ℂ) * I))) +
          (∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
            DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
          Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) := integral_add (hi1.add hi2) hi3
    _ = ((∫ y : ℝ, (Real.log (f : ℝ) : ℂ) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) +
          (∫ y : ℝ, (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
            Hc ((-1 / 2 : ℂ) + (y : ℂ) * I))) +
          (∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
            DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
            Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) := by rw [integral_add hi1 hi2]
    _ = 0 := by
        rw [integral_const_mul,
          show ∫ y : ℝ, Hc ((-1 / 2 : ℂ) + (y : ℂ) * I) = 0 by
            have h := integral_trapezoidLaplace_vertical_eq_zero hwLo hwHi hlo hab (-1 / 2) t
            simpa [Hc, show (((-1 / 2 : ℝ) : ℂ)) = (-1 / 2 : ℂ) by norm_num] using h,
          integral_logDeriv_LFunction_inv_neg_half_eq_zero hwLo hwHi hlo hab ψ t,
          integral_logDeriv_gammaFactor_left_eq_zero hwLo hwHi hlo hab ψ t]
        simp

private lemma norm_horizontal_completedLogDeriv_mul_H_le
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (t : ℝ)
    {M : ℕ} {y : ℝ} (hy_abs : (M : ℝ) ≤ |y|) (hMt : |t| < (M : ℝ))
    (hL_hor : ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 →
      ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I)‖ ≤
      3010 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2) :
    let lo := a - wLo
    let hi := b + wHi
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    let Ehor := Real.exp (max (-lo) hi)
    let BL := 3010 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2
    let BH := (jumps + variation) * Ehor / ((M : ℝ) - |t|) ^ 2
    ‖∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
      (-(deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I))) *
        trapezoidLaplace a b wLo wHi (((x : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
      2 * (BL * BH) := by
  intro lo hi jumps variation Ehor BL BH
  have hyt_pos : 0 < (M : ℝ) - |t| := by linarith
  have hyt_le : (M : ℝ) - |t| ≤ |y - t| := by
    have := abs_sub_abs_le_abs_sub y t; linarith
  have hjv_nn : 0 ≤ jumps + variation := by
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have hhi_pos : 0 < hi := by dsimp [hi]; linarith
    have h1 : 0 ≤ 1 / lo ^ 2 - 1 / a ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hlo)
      (pow_le_pow_left₀ hlo.le (by linarith) 2))
    have h2 : 0 ≤ 1 / a ^ 2 - 1 / b ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos ha_pos)
      (pow_le_pow_left₀ ha_pos.le hab 2))
    have h3 : 0 ≤ 1 / b ^ 2 - 1 / hi ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hb_pos)
      (pow_le_pow_left₀ hb_pos.le (by linarith) 2))
    dsimp [jumps, variation]; positivity
  have hpt_bd : ∀ x ∈ Set.uIoc (-1 / 2 : ℝ) (3 / 2 : ℝ),
      ‖(-(deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I))) *
        trapezoidLaplace a b wLo wHi (((x : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
      BL * BH := by
    intro x hx
    have hxI := Set.uIoc_subset_uIcc hx
    rw [Set.uIcc_of_le (by norm_num)] at hxI
    have hL : ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I)‖ ≤ BL :=
      hL_hor x hxI.1 hxI.2
    set z : ℂ := ((x : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)
    have hz_re : z.re = x - 1 / 2 := by dsimp [z]; simp
    have hz_im : z.im = y - t := by dsimp [z]; simp
    have hz_ne : z ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      rw [hz_im, Complex.zero_im] at this
      rw [this, abs_zero] at hyt_le; linarith
    have hH := norm_trapezoidLaplace_le_inv_sq hwLo hwHi hlo hab hz_ne
    have hhi_pos : 0 < hi := by dsimp [hi]; linarith
    have hmax_le : max (z.re * lo) (z.re * hi) ≤ max (-lo) hi := by
      rw [hz_re]
      have hle1 : x - 1 / 2 ≤ 1 := by linarith [hxI.2]
      refine max_le ?_ ?_
      · exact (mul_le_mul_of_nonneg_right hle1 hlo.le).trans (by linarith [le_max_right (-lo) hi])
      · exact (mul_le_mul_of_nonneg_right hle1 hhi_pos.le).trans (by linarith [le_max_right (-lo) hi])
    have hE_le : Real.exp (max (z.re * lo) (z.re * hi)) ≤ Ehor := Real.exp_le_exp.mpr hmax_le
    have hnz_ge : ((M : ℝ) - |t|) ^ 2 ≤ ‖z‖ ^ 2 := by
      have h1 : |y - t| ≤ ‖z‖ := by rw [← hz_im]; exact Complex.abs_im_le_norm z
      nlinarith [sq_abs (y - t), hyt_le, norm_nonneg z]
    have hH_le : ‖trapezoidLaplace a b wLo wHi z‖ ≤ BH := by
      dsimp only [BH]
      exact hH.trans (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hE_le hjv_nn) (sq_pos_of_pos hyt_pos) hnz_ge)
    rw [norm_mul, norm_neg]
    exact mul_le_mul hL hH_le (norm_nonneg _) (by dsimp only [BL]; positivity)
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
  have hlen : |(3 / 2 : ℝ) - (-1 / 2 : ℝ)| = 2 := by norm_num
  linarith

private lemma norm_integral_completedLogDeriv_mul_H_right_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (t ZBound : ℝ)
    (hZ : ∀ S : Finset ℂ,
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) →
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖ ≤ ZBound) :
    ‖(1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ, (-(deriv (DirichletCharacter.completedLFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
        trapezoidLaplace a b wLo wHi (((3 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤ ZBound := by
  classical
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  let Hc : ℂ → ℂ := fun s => trapezoidLaplace a b wLo wHi (s - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hHc_diff : Differentiable ℂ Hc :=
    (differentiable_trapezoidLaplace hwLo hwHi hlo hab).comp (differentiable_id.sub (differentiable_const _))
  let F : ℂ → ℂ := fun s =>
    (-(deriv (DirichletCharacter.completedLFunction ψ) s /
        DirichletCharacter.completedLFunction ψ s)) * Hc s
  have hF_right_int := integrable_completedLogDeriv_mul_H_right hGRH hwLo hwHi hlo hab ψ hprim hψ t
  have hF_left_int := integrable_completedLogDeriv_mul_H_left hGRH hwLo hwHi hlo hab ψ hprim hψ t
  have hF_left_zero := integral_completedLogDeriv_mul_H_left_eq_zero hGRH hwLo hwHi hlo hab ψ hprim hψ t
  have hgood : ∀ M : ℕ, 4 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), -1 / 2 ≤ x → x ≤ 3 / 2 → (y = T' ∨ y = -T') →
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I)‖ ≤
            3010 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 :=
    fun M hM => exists_good_shift_height_completedLFunction_log ψ hprim hψ hGRH hM
  let Tseq : ℕ → ℝ := fun M => if hM : 4 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM
    · exact (Classical.choose_spec (hgood M hM)).1
    · exact le_rfl
  have hTseq_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  have hTseq_bot : Tendsto (fun M : ℕ => -Tseq M) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hTseq_top
  let lo := a - wLo
  let hi := b + wHi
  let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
  let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
    hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
  let Ehor : ℝ := Real.exp (max (-lo) hi)
  let Chor : ℝ := (2 / Real.pi) * (3010 * ((jumps + variation) * Ehor))
  let lhsSeq : ℕ → ℝ := fun M =>
    ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -Tseq M..Tseq M, F ((3 / 2 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -Tseq M..Tseq M, F ((-1 / 2 : ℂ) + (y : ℂ) * I))‖
  let rhsSeq : ℕ → ℝ := fun M =>
    ZBound + Chor * ((Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 / ((M : ℝ) - |t|) ^ 2)
  have htend_lhs : Tendsto lhsSeq atTop
      (𝓝 ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F ((3 / 2 : ℂ) + (y : ℂ) * I)‖) := by
    have ht1 : Tendsto (fun M : ℕ =>
        (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -Tseq M..Tseq M, F ((3 / 2 : ℂ) + (y : ℂ) * I)) atTop
        (𝓝 ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F ((3 / 2 : ℂ) + (y : ℂ) * I))) :=
      (intervalIntegral_tendsto_integral hF_right_int hTseq_bot hTseq_top).const_mul _
    have ht2 : Tendsto (fun M : ℕ =>
        (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -Tseq M..Tseq M, F ((-1 / 2 : ℂ) + (y : ℂ) * I)) atTop
        (𝓝 0) := by
      have h := (intervalIntegral_tendsto_integral hF_left_int hTseq_bot hTseq_top).const_mul
        (1 / (2 * (Real.pi : ℂ)))
      rwa [hF_left_zero, mul_zero] at h
    simpa [lhsSeq] using (ht1.sub ht2).norm
  have htend_rhs : Tendsto rhsSeq atTop (𝓝 ZBound) := by
    have h0 := (tendsto_log_sq_div_sub_sq_zero (Real.log (f : ℝ)) |t|).const_mul Chor
    simpa [rhsSeq, mul_zero, add_zero] using tendsto_const_nhds.add h0
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
  filter_upwards [Filter.eventually_ge_atTop (max 4 (Nat.ceil |t| + 2))] with M hM_big
  have hM4 : 4 ≤ M := le_trans (le_max_left _ _) hM_big
  have hMt : |t| + 1 < (M : ℝ) := by
    have h1 : Nat.ceil |t| + 2 ≤ M := le_trans (le_max_right _ _) hM_big
    have h2 : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
    have h3 : (Nat.ceil |t| : ℝ) + 2 ≤ (M : ℝ) := by exact_mod_cast h1
    linarith
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), -1 / 2 ≤ x → x ≤ 3 / 2 → (y = Tseq M ∨ y = -Tseq M) →
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I)‖ ≤
            3010 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
    dsimp [Tseq]; simp only [hM4, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM4)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_pos : 0 < T' := lt_of_lt_of_le (by positivity) hTM1
  let stripSpec := fun n : ℤ => SmoothExplicitFormula.local_expansion_LFunction_at_height ψ hψ ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ Metric.closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ Metric.closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      DirichletCharacter.LFunction ψ ρ = 0 → ρ ∈ Z_strip n := by
    intro n ρ hb hz
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨Metric.closedBall_subset_closedBall (by norm_num) hb, hz⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => -1 / 2 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0)
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (-1 / 2 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0) := by
    intro ρ
    simp only [S_zeros, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨_, _, him1, him2, hc0⟩
    rcases (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mp hc0 with ⟨hhalf, hLz⟩
    have hfl_mem : Int.floor ρ.im ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ) := by
      rw [Finset.mem_Icc]
      constructor
      · have : (-(M : ℤ) - 1 : ℝ) ≤ ρ.im := by push_cast; linarith
        exact Int.le_floor.mpr (by exact_mod_cast this)
      · have hlt : ρ.im < ((M : ℤ) + 1 : ℝ) := by push_cast; linarith
        have hfl_lt : Int.floor ρ.im < (M : ℤ) + 1 := Int.floor_lt.mpr (by exact_mod_cast hlt)
        lia
    have hball : ρ ∈ Metric.closedBall ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) := by
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hfl1 : (Int.floor ρ.im : ℝ) ≤ ρ.im := Int.floor_le ρ.im
      have hfl2 : ρ.im < (Int.floor ρ.im : ℝ) + 1 := Int.lt_floor_add_one ρ.im
      have hre : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).re = -3 / 2 := by
        simp [hhalf]; ring
      have him : |(ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 / 2 := by
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, Complex.ofReal_re,
          Complex.im_ofNat, zero_add]
        rw [abs_le]; constructor <;> linarith
      have hnsq : ‖ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre]
        have hsq_im : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          nlinarith [sq_abs (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im,
            abs_nonneg (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im, him]
        nlinarith
      nlinarith [norm_nonneg (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I))]
    exact Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, hfl_mem, hZ_strip_mem _ ρ hball hLz⟩
  let m : ℂ → ℕ := analyticOrderNatAt (DirichletCharacter.LFunction ψ)
  let res : ℂ → ℂ := fun p => -((m p : ℂ) * Hc p)
  have hrect_ne0 : ∀ s ∈ (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_zeros : Set ℂ),
      DirichletCharacter.completedLFunction ψ s ≠ 0 := by
    rintro s ⟨hsR, hsS⟩ hc0
    rw [Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    rcases (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s).mp hc0 with ⟨hhalf, _⟩
    rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
    · have hh := (hTM_hor s.re (-T') hx1 hx2 (Or.inr rfl)).1
      have hs_bot : ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s := by
        apply Complex.ext <;> simp [← hyeq1]
      rw [hs_bot] at hh; exact hh hc0
    · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
      · have hh := (hTM_hor s.re T' hx1 hx2 (Or.inl rfl)).1
        have hs_top : ((s.re : ℂ) + (T' : ℂ) * I) = s := by
          apply Complex.ext <;> simp [hyeq2]
        rw [hs_top] at hh; exact hh hc0
      · exact hsS ((hS_iff s).mpr ⟨by linarith, by linarith, hylt1, hylt2, hc0⟩)
  have hF_diff : DifferentiableOn ℂ F
      ((Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_zeros : Set ℂ)) := by
    intro s hs
    have hne0 := hrect_ne0 s hs
    have hanC : AnalyticAt ℂ (DirichletCharacter.completedLFunction ψ) s :=
      (DirichletCharacter.differentiable_completedLFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ s (Set.mem_univ s)
    exact (((hanC.deriv.differentiableAt.fun_div hanC.differentiableAt hne0).fun_neg).fun_mul
      (hHc_diff s)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_zeros, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, F s = res p / (s - p) + g s := by
    intro p hp
    rcases (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine p).mp
      ((hS_iff p).mp hp).2.2.2.2 with ⟨hhalf, _⟩
    have hp_re : 0 < p.re := by linarith
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hanL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) {z : ℂ | 0 < z.re} :=
      (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd hopen
    have hgamma_ne : DirichletCharacter.gammaFactor ψ p ≠ 0 := by
      rcases ψ.even_or_odd with hψe | hψo
      · rw [hψe.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hp_re
      · rw [hψo.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hanG : AnalyticOnNhd ℂ (DirichletCharacter.gammaFactor ψ) {z : ℂ | 0 < z.re} :=
      (differentiableOn_gammaFactor_re_pos ψ).analyticOnNhd hopen
    have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, DirichletCharacter.LFunction ψ z = 0 := by
      intro hev
      have hzero2 := hanL.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_halfSpace_re_gt 0).isPreconnected hp_re hev
        (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
      have hlow := SmoothExplicitFormula.quarter_le_norm_LFunction_two_add_im ψ 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at hlow
      rw [hzero2, Pi.zero_apply, norm_zero] at hlow; linarith
    obtain ⟨g₀, hg₀, hldL⟩ := SmoothExplicitFormula.logDeriv_eq_order_div_add_analytic _ p (hanL p hp_re) hnot_zero
    have hg_an : AnalyticAt ℂ
        (fun z => deriv (DirichletCharacter.gammaFactor ψ) z / DirichletCharacter.gammaFactor ψ z) p :=
      (hanG p hp_re).deriv.div (hanG p hp_re) hgamma_ne
    have hldC : ∀ᶠ s in 𝓝[≠] p,
        deriv (DirichletCharacter.completedLFunction ψ) s / DirichletCharacter.completedLFunction ψ s =
          (m p : ℂ) / (s - p) + (g₀ s +
            deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s) := by
      filter_upwards [hldL, nhdsWithin_le_nhds (hopen.mem_nhds hp_re)] with s hs hs_pos
      rw [completedLFunction_logDeriv_eq_right' ψ hψ hs_pos hs.1, hs.2, add_assoc]
    have han_Hc : AnalyticAt ℂ Hc p :=
      hHc_diff.differentiableOn.analyticOnNhd isOpen_univ p (Set.mem_univ p)
    exact SmoothExplicitFormula.neg_mul_eq_residue_div_add_analytic (hg₀.add hg_an) han_Hc hldC
  have hres_eq := SmoothExplicitFormula.residue_rectangle_simple_poles F (-1 / 2) (3 / 2) (-T') T' S_zeros res
    (by norm_num) (by linarith)
    (fun p hp => by rcases (hS_iff p).mp hp with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hF_diff hpoles
  have hshift := SmoothExplicitFormula.contour_vertical_shift_identity (-1 / 2) (3 / 2) (-T') T' F
    (∑ p ∈ S_zeros, res p) hres_eq
  have hc_m12 : (((-1 / 2 : ℝ) : ℂ)) = (-1 / 2 : ℂ) := by norm_num
  have hc_32 : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [hc_m12, hc_32] at hshift
  have hdiff_eq :
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F ((3 / 2 : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F ((-1 / 2 : ℂ) + (y : ℂ) * I)) =
      (∑ p ∈ S_zeros, res p) +
        (I / (2 * (Real.pi : ℂ))) *
          ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), F ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
           (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), F ((x : ℂ) + (T' : ℂ) * I))) := by
    linear_combination hshift
  have hres_bd : ‖∑ p ∈ S_zeros, res p‖ ≤ ZBound := by
    have hcrit_S : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 := fun ρ hρ =>
      (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mp ((hS_iff ρ).mp hρ).2.2.2.2
    calc ‖∑ p ∈ S_zeros, res p‖
        ≤ ∑ p ∈ S_zeros, ‖res p‖ := norm_sum_le _ _
      _ = ∑ p ∈ S_zeros, (m p : ℝ) * ‖trapezoidFourier a b wLo wHi (p.im - t)‖ := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hhalf := (hcrit_S p hp).1
          have harg : p - ((1 / 2 : ℂ) + (t : ℂ) * I) = I * ((p.im - t : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [hhalf]
          dsimp [res, Hc]
          rw [norm_neg, norm_mul, Complex.norm_natCast, harg, trapezoidLaplace_I_mul]
      _ ≤ ZBound := hZ S_zeros hcrit_S
  set BL : ℝ := 3010 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2
  set BH : ℝ := (jumps + variation) * Ehor / ((M : ℝ) - |t|) ^ 2
  have hhor_bd : ∀ y : ℝ, (y = T' ∨ y = -T') →
      ‖∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), F ((x : ℂ) + (y : ℂ) * I)‖ ≤ 2 * (BL * BH) := by
    intro y hy
    have hy_abs : (M : ℝ) ≤ |y| := by
      rcases hy with rfl | rfl
      · rw [abs_of_pos hT'_pos]; exact hTM1
      · rw [abs_neg, abs_of_pos hT'_pos]; exact hTM1
    exact norm_horizontal_completedLogDeriv_mul_H_le hwLo hwHi hlo hab ψ t hy_abs
      (by linarith) (fun x hx1 hx2 => (hTM_hor x y hx1 hx2 hy).2)
  have hhor_tot :
      ‖(I / (2 * (Real.pi : ℂ))) *
        ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), F ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
         (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), F ((x : ℂ) + (T' : ℂ) * I)))‖ ≤
        Chor * ((Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 / ((M : ℝ) - |t|) ^ 2) := by
    have hcoeff : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_mul, hcoeff]
    have hsub := (norm_sub_le _ _).trans (add_le_add (hhor_bd (-T') (Or.inr rfl)) (hhor_bd T' (Or.inl rfl)))
    calc (1 / (2 * Real.pi)) *
          ‖(∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), F ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), F ((x : ℂ) + (T' : ℂ) * I))‖
        ≤ (1 / (2 * Real.pi)) * (2 * (BL * BH) + 2 * (BL * BH)) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = Chor * ((Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 / ((M : ℝ) - |t|) ^ 2) := by
          dsimp only [Chor, BL, BH]; ring
  dsimp [lhsSeq, rhsSeq]
  rw [hdiff_eq]
  exact (norm_add_le _ _).trans (add_le_add hres_bd hhor_tot)

theorem norm_trapezoidPsiSum_le_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (t ZBound : ℝ)
    (hZ : ∀ S : Finset ℂ,
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) →
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖ ≤ ZBound) :
    ‖trapezoidPsiSum a b wLo wHi ψ t‖ ≤
      ZBound + windowIntegral a b wLo wHi * (Real.exp (-(a - wLo) / 2) / (1 - Real.exp (-2 * (a - wLo)))) := by
  let Hc : ℂ → ℂ := fun s => trapezoidLaplace a b wLo wHi (s - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hHc_diff : Differentiable ℂ Hc :=
    (differentiable_trapezoidLaplace hwLo hwHi hlo hab).comp (differentiable_id.sub (differentiable_const _))
  let F : ℂ → ℂ := fun s =>
    (-(deriv (DirichletCharacter.completedLFunction ψ) s /
        DirichletCharacter.completedLFunction ψ s)) * Hc s
  have hF_right_int := integrable_completedLogDeriv_mul_H_right hGRH hwLo hwHi hlo hab ψ hprim hψ t
  have hF_right_bd := norm_integral_completedLogDeriv_mul_H_right_le hGRH hwLo hwHi hlo hab ψ hprim hψ t ZBound hZ
  have hsplit_right : ∀ y : ℝ,
      (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) * Hc ((3 / 2 : ℂ) + (y : ℂ) * I) =
      F ((3 / 2 : ℂ) + (y : ℂ) * I) +
        (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) * Hc ((3 / 2 : ℂ) + (y : ℂ) * I) := by
    intro y
    set s : ℂ := (3 / 2 : ℂ) + (y : ℂ) * I
    have hL_ne : DirichletCharacter.LFunction ψ s ≠ 0 :=
      hGRH f ψ s (by dsimp [s]; norm_num) (Or.inl hψ)
    have hcd := completedLFunction_logDeriv_eq_right' ψ hψ (by dsimp [s]; norm_num) hL_ne
    dsimp [F]; linear_combination Hc s * hcd
  have hG_right_int : Integrable (fun y : ℝ =>
      (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) *
      Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) volume := by
    have hH_norm : Integrable (fun y : ℝ => ‖Hc ((3 / 2 : ℂ) + (y : ℂ) * I)‖) volume :=
      (integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (3 / 2) t).norm.congr
        (Eventually.of_forall fun y => by dsimp [Hc]; norm_num)
    have hL_int : Integrable (fun y : ℝ =>
        (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
        Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) volume := by
      have hcont : Continuous (fun y : ℝ =>
          (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
        have hL_diff : Differentiable ℂ (DirichletCharacter.LFunction ψ) :=
          DirichletCharacter.differentiable_LFunction hψ
        have hd_cont : Continuous (deriv (DirichletCharacter.LFunction ψ)) :=
          continuousOn_univ.mp (hL_diff.differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn
        have hline : Continuous (fun y : ℝ => (3 / 2 : ℂ) + (y : ℂ) * I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact (((hd_cont.comp hline).div (hL_diff.continuous.comp hline) fun y =>
          hGRH f ψ _ (by norm_num) (Or.inl hψ)).neg).mul
          (hHc_diff.continuous.comp hline)
      refine (hH_norm.const_mul 20).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right
        (norm_logDeriv_LFunction_three_halves_le ψ (by norm_num)) (norm_nonneg _)
    have heq : (fun y : ℝ =>
        (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) *
        Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ => (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          Hc ((3 / 2 : ℂ) + (y : ℂ) * I) - F ((3 / 2 : ℂ) + (y : ℂ) * I) := by
      ext y; linear_combination -(hsplit_right y)
    rw [heq]; exact hL_int.sub hF_right_int
  have hpsi_eq : trapezoidPsiSum a b wLo wHi ψ t =
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ, F ((3 / 2 : ℂ) + (y : ℂ) * I)) +
      (1 / (2 * (Real.pi : ℂ))) *
        (∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) *
          Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    rw [trapezoidPsiSum_eq_vertical_integral hwLo hwHi hlo hab ψ t]
    have hcongr : ∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) * Hc ((3 / 2 : ℂ) + (y : ℂ) * I) =
        (∫ y : ℝ, F ((3 / 2 : ℂ) + (y : ℂ) * I)) +
        (∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) *
          Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
      rw [← integral_add hF_right_int hG_right_int]
      exact integral_congr_ae (Eventually.of_forall hsplit_right)
    change (1 / (2 * (Real.pi : ℂ))) *
      (∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) * Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) = _
    rw [hcongr, mul_add]
  rw [hpsi_eq]
  exact (norm_add_le _ _).trans
    (add_le_add hF_right_bd (norm_integral_logDeriv_gammaFactor_right_le hwLo hwHi hlo hab ψ t))

theorem trapezoid_primeSum_envelope_of_binPartition
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b wLo wHi α r E w : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo8 : 8 ≤ a - wLo) (hab : a ≤ b)
    (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (hr : 0 ≤ r) (hE : 1 ≤ E) (hw : 0 < w)
    (bins : List (ℝ × ℝ × ℝ × ℝ))
    (hbins_valid : ∀ b4 ∈ bins,
      0 ≤ b4.1 ∧ b4.1 ≤ b4.2.1 ∧
      ValidZeroIntervalCoeff α (b4.2.1 - b4.1) ((b4.1 + b4.2.1) / 2) b4.2.2.1 b4.2.2.2)
    (hbins_cover : ∀ ξ : ℝ, r < ξ → ξ < E + w → ∃ b4 ∈ bins, b4.1 ≤ ξ ∧ ξ ≤ b4.2.1)
    {N : ℕ} (hN_pos : 0 < N) {B : ℝ} (hNB : Real.log (N : ℝ) ≤ B)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (t : ℝ) :
    let lo := a - wLo
    let hi := b + wHi
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    let second := jumps + variation
    let factor := (α ^ 2 + (w / 2) ^ 2) / (2 * α)
    let tailScale := (2 * factor / w) * second
    let A := windowIntegral a b wLo wHi * ((α ^ 2 + r ^ 2) / (2 * α)) +
      (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1).sum +
      tailScale / E
    let B₀ :=
      (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2).sum +
      tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2))
    let trivial := windowIntegral a b wLo wHi * (Real.exp (-lo / 2) / (1 - Real.exp (-2 * lo)))
    let powers := (1 / 2 : ℝ) *
        (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
          (fun p : ℕ => p.Prime ∧ Real.exp (lo / 2) ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ)) +
        higherPrimePowerFeeReal lo
    let omitPerLog := Real.exp (-lo / 2) / lo
    let gAlpha := clampedGAlpha α
    ‖trapezoidPrimeSum a b wLo wHi N ψ t‖ ≤
      (gAlpha * A + B₀ + trivial + powers + B * omitPerLog) +
      (A + omitPerLog) * Real.log (f : ℝ) +
      A * Real.log (4 + |t|) := by
  intro lo hi jumps variation second factor tailScale A B₀ trivial powers omitPerLog gAlpha
  have hlo : 0 < a - wLo := by linarith
  have hlo1 : 1 ≤ a - wLo := by linarith
  have hpsi := norm_trapezoidPsiSum_le_of_grh hGRH hwLo hwHi hlo hab ψ hprim hψ t
    (A * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) + B₀)
    (fun S hS => trapezoidZeroSum_le_of_binPartition hGRH ψ hprim hψ hwLo hwHi hlo hab hα1 hα2
      hr hE hw bins hbins_valid hbins_cover t S hS)
  have hdiff := norm_trapezoidPrimeSum_sub_psi_le hwLo hwHi hlo1 hab hN_pos hNB ψ t
  have hpow_eq :
      (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)) =
      (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter (fun p : ℕ => p.Prime ∧ Real.exp (lo / 2) ≤ (p : ℝ)) := by
    ext p; simp only [Finset.mem_filter]
    refine and_congr_right fun hpI => and_congr_right fun hp => ?_
    exact Real.le_log_iff_exp_le (Nat.cast_pos.mpr hp.pos)
  have hdiff' : ‖trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t‖ ≤
      B * omitPerLog + powers := by
    dsimp only [lo, hi] at hpow_eq
    dsimp only [omitPerLog, powers, lo, hi]
    rw [← hpow_eq]
    simpa only [add_assoc] using hdiff
  have htri : ‖trapezoidPrimeSum a b wLo wHi N ψ t‖ ≤
      ‖trapezoidPsiSum a b wLo wHi ψ t‖ +
        ‖trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t‖ := by
    have h := norm_add_le (trapezoidPsiSum a b wLo wHi ψ t)
      (trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t)
    simpa [add_sub_cancel] using h
  have hf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have h_omit_nn : 0 ≤ omitPerLog := by dsimp [omitPerLog]; positivity
  have halg :
      (A * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) + B₀ + trivial) +
      (B * omitPerLog + powers) ≤
      (gAlpha * A + B₀ + trivial + powers + B * omitPerLog) +
      (A + omitPerLog) * Real.log (f : ℝ) + A * Real.log (4 + |t|) := by
    dsimp [gAlpha]; nlinarith [mul_nonneg h_omit_nn hf_nn]
  linarith [htri, hpsi, hdiff', halg]

theorem trapezoid_primeSum_envelope_of_cumulativeBins
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b wLo wHi α E w : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo8 : 8 ≤ a - wLo) (hab : a ≤ b)
    (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (hE : 1 ≤ E) (hw : 0 < w)
    (n : ℕ) (hn : 1 ≤ n)
    (edges : Fin (n + 1) → ℝ)
    (hedge0 : edges 0 = 0)
    (hedge_mono : Monotone edges)
    (hedge_end : E + w ≤ edges (Fin.last n))
    (coeff shift : Fin n → ℝ)
    (hvalid : ∀ i : Fin n,
      ValidZeroIntervalCoeff α (2 * edges i.succ) 0 (coeff i) (shift i))
    {N : ℕ} (hN_pos : 0 < N) {B : ℝ} (hNB : Real.log (N : ℝ) ≤ B)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (t : ℝ) :
    let lo := a - wLo
    let hi := b + wHi
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    let second := jumps + variation
    let factor := (α ^ 2 + (w / 2) ^ 2) / (2 * α)
    let tailScale := (2 * factor / w) * second
    let h_val : Fin (n + 1) → ℝ := fun j =>
      if j.val < n then trapezoidFourierEnvelope a b wLo wHi (edges j) else 0
    let A := (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i) + tailScale / E
    let B₀ := (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i * shift i) +
      tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2))
    let trivial := windowIntegral a b wLo wHi * (Real.exp (-lo / 2) / (1 - Real.exp (-2 * lo)))
    let powers := (1 / 2 : ℝ) *
        (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
          (fun p : ℕ => p.Prime ∧ Real.exp (lo / 2) ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ)) +
        higherPrimePowerFeeReal lo
    let omitPerLog := Real.exp (-lo / 2) / lo
    let gAlpha := clampedGAlpha α
    ‖trapezoidPrimeSum a b wLo wHi N ψ t‖ ≤
      (gAlpha * A + B₀ + trivial + powers + B * omitPerLog) +
      (A + omitPerLog) * Real.log (f : ℝ) +
      A * Real.log (4 + |t|) := by
  intro lo hi jumps variation second factor tailScale h_val A B₀ trivial powers omitPerLog gAlpha
  have hlo : 0 < a - wLo := by linarith
  have hlo1 : 1 ≤ a - wLo := by linarith
  have hpsi := norm_trapezoidPsiSum_le_of_grh hGRH hwLo hwHi hlo hab ψ hprim hψ t
    (A * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) + B₀)
    (fun S hS => trapezoidZeroSum_le_of_cumulativeBins hGRH ψ hprim hψ hwLo hwHi hlo hab hα1 hα2
      hE hw n hn edges hedge0 hedge_mono hedge_end coeff shift hvalid t S hS)
  have hdiff := norm_trapezoidPrimeSum_sub_psi_le hwLo hwHi hlo1 hab hN_pos hNB ψ t
  have hpow_eq :
      (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)) =
      (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter (fun p : ℕ => p.Prime ∧ Real.exp (lo / 2) ≤ (p : ℝ)) := by
    ext p; simp only [Finset.mem_filter]
    refine and_congr_right fun hpI => and_congr_right fun hp => ?_
    exact Real.le_log_iff_exp_le (Nat.cast_pos.mpr hp.pos)
  have hdiff' : ‖trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t‖ ≤
      B * omitPerLog + powers := by
    dsimp only [lo, hi] at hpow_eq
    dsimp only [omitPerLog, powers, lo, hi]
    rw [← hpow_eq]
    simpa only [add_assoc] using hdiff
  have htri : ‖trapezoidPrimeSum a b wLo wHi N ψ t‖ ≤
      ‖trapezoidPsiSum a b wLo wHi ψ t‖ +
        ‖trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t‖ := by
    have h := norm_add_le (trapezoidPsiSum a b wLo wHi ψ t)
      (trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t)
    simpa [add_sub_cancel] using h
  have hf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have h_omit_nn : 0 ≤ omitPerLog := by dsimp [omitPerLog]; positivity
  have halg :
      (A * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) + B₀ + trivial) +
      (B * omitPerLog + powers) ≤
      (gAlpha * A + B₀ + trivial + powers + B * omitPerLog) +
      (A + omitPerLog) * Real.log (f : ℝ) + A * Real.log (4 + |t|) := by
    dsimp [gAlpha]; nlinarith [mul_nonneg h_omit_nn hf_nn]
  linarith [htri, hpsi, hdiff', halg]

theorem integral_even_real_eq_two_mul_Ioi {g : ℝ → ℝ} (_hg_int : Integrable g)
    (heven : ∀ t : ℝ, g (-t) = g t) :
    ∫ t : ℝ, g t = 2 * ∫ t in Set.Ioi (0 : ℝ), g t := by
  have habs : (fun t : ℝ => g |t|) = g := funext fun t => by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, heven t]
  conv_lhs => rw [← habs]
  exact integral_comp_abs

def coprimeDirichletCharMul {m n : ℕ}
    (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n) :
    DirichletCharacter ℂ (m * n) :=
  DirichletCharacter.changeLevel (dvd_mul_right m n) χ₁ *
    DirichletCharacter.changeLevel (dvd_mul_left n m) χ₂

private lemma zmod_ringHom_unique {k : ℕ} [NeZero k] {R : Type*} [Semiring R]
    (f g : ZMod k →+* R) : f = g := by
  ext x
  have hx : ((x.val : ℕ) : ZMod k) = x := ZMod.natCast_zmod_val x
  rw [← hx, map_natCast, map_natCast]

lemma chineseRemainder_fst {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (z : ZMod (m * n)) :
    (ZMod.chineseRemainder hcop z).1 = ZMod.castHom (dvd_mul_right m n) (ZMod m) z := by
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have heq : (RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom =
      ZMod.castHom (dvd_mul_right m n) (ZMod m) := zmod_ringHom_unique _ _
  exact congrArg (fun φ => φ z) heq

lemma chineseRemainder_snd {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (z : ZMod (m * n)) :
    (ZMod.chineseRemainder hcop z).2 = ZMod.castHom (dvd_mul_left n m) (ZMod n) z := by
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have heq : (RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom =
      ZMod.castHom (dvd_mul_left n m) (ZMod n) := zmod_ringHom_unique _ _
  exact congrArg (fun φ => φ z) heq

def crtUnitLeft {m n : ℕ} (hcop : Nat.Coprime m n) : (ZMod m)ˣ →* (ZMod (m * n))ˣ :=
  (Units.map (ZMod.chineseRemainder hcop).symm.toMonoidHom).comp
    (MulEquiv.prodUnits.symm.toMonoidHom.comp (MonoidHom.inl (ZMod m)ˣ (ZMod n)ˣ))

def crtUnitRight {m n : ℕ} (hcop : Nat.Coprime m n) : (ZMod n)ˣ →* (ZMod (m * n))ˣ :=
  (Units.map (ZMod.chineseRemainder hcop).symm.toMonoidHom).comp
    (MulEquiv.prodUnits.symm.toMonoidHom.comp (MonoidHom.inr (ZMod m)ˣ (ZMod n)ˣ))

lemma crtUnitLeft_cast_left {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (x : (ZMod m)ˣ) :
    Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom (crtUnitLeft hcop x) = x := by
  apply Units.ext
  change ZMod.castHom (dvd_mul_right m n) (ZMod m)
    ((ZMod.chineseRemainder hcop).symm ((x : ZMod m), (1 : ZMod n))) = (x : ZMod m)
  rw [← chineseRemainder_fst hcop, RingEquiv.apply_symm_apply]

end

end BuchstabSwitchingK2.FiniteSlabs
