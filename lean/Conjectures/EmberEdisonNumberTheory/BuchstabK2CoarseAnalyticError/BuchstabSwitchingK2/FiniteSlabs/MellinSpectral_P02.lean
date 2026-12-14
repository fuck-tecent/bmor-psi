import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.ComplementaryWindows
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.CesaroExplicitFormula
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.BochnerWeilExplicitFormula
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RightHalfPlaneLandau
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RectangleResidueMultiplicity
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.CitedPremisesK2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.MellinSpectral_P01

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.MellinSpectral (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

open Complex MeasureTheory Set Filter Topology Metric ArithmeticFunction

open BuchstabSwitchingK2.SmoothExplicitFormula

noncomputable section

theorem trapezoidFourier_ibp_one {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    trapezoidFourier a b wLo wHi ξ =
      -( (∫ u in (a - wLo)..a, (((a - wLo) / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) +
         (∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) +
         (∫ u in b..(b + wHi), ((-((b + wHi) / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) ) /
        (I * (ξ : ℂ)) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hle1 : a - wLo ≤ a := by linarith
  have hle3 : b ≤ b + wHi := by linarith
  unfold trapezoidFourier
  have hcont : ContinuousOn
      (fun u => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)))
      (Set.Icc (a - wLo) (b + wHi)) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hlo hu.1
    have h1 : ContinuousAt (fun t => ((trapezoidWindow a b wLo wHi t / t : ℝ) : ℂ)) u :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuous_trapezoidWindow hwLo hwHi).continuousAt.div continuousAt_id hu_pos.ne')
    have h2 : ContinuousAt (fun t : ℝ => Complex.exp (I * (ξ : ℂ) * (t : ℂ))) u :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
    exact (h1.mul h2).continuousWithinAt
  have hi1 : IntervalIntegrable (fun u => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) volume (a - wLo) a :=
    (hcont.mono (by rw [Set.uIcc_of_le hle1]; intro u hu; exact ⟨hu.1, by linarith [hu.2]⟩)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun u => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) volume a b :=
    (hcont.mono (by rw [Set.uIcc_of_le hab]; intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)).intervalIntegrable
  have hi3 : IntervalIntegrable (fun u => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) volume b (b + wHi) :=
    (hcont.mono (by rw [Set.uIcc_of_le hle3]; intro u hu; exact ⟨by linarith [hu.1], hu.2⟩)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 (hi2.trans hi3),
    ← intervalIntegral.integral_add_adjacent_intervals hi2 hi3]

  have hP1 : ∫ u in (a - wLo)..a, ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      (((1 / a : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) -
        ∫ u in (a - wLo)..a, (((a - wLo) / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) := by
    have hcongr : EqOn (fun u => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)))
        (fun u => ((((u - (a - wLo)) / (wLo * u) : ℝ) : ℂ)) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) (Set.uIcc (a - wLo) a) := by
      intro u hu
      rw [Set.uIcc_of_le hle1] at hu
      dsimp only
      rw [trapezoidWindow_eq_left_ramp hwLo hab hu.1 hu.2, div_div]
    rw [intervalIntegral.integral_congr hcongr]
    have hibp := ibp_exp_piece hle1 hξ (fun u => (u - (a - wLo)) / (wLo * u)) (fun u => (a - wLo) / (wLo * u ^ 2))
      (fun u hu => by
        rw [Set.uIcc_of_le hle1] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        have hd := ((hasDerivAt_id u).sub_const (a - wLo)).fun_div ((hasDerivAt_id u).const_mul wLo)
          (mul_ne_zero hwLo.ne' hu0)
        refine hd.congr_deriv ?_
        simp only [id_eq]; field_simp [hwLo.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le hle1] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero hwLo.ne' (pow_ne_zero 2 hu0))).continuousWithinAt)
    rw [hibp]
    have ha_val : (a - (a - wLo)) / (wLo * a) = 1 / a := by field_simp [hwLo.ne', ha_pos.ne']; ring
    have hlo_val : (a - wLo - (a - wLo)) / (wLo * (a - wLo)) = 0 := by simp
    rw [ha_val, hlo_val, Complex.ofReal_zero, zero_mul, sub_zero]

  have hP2 : ∫ u in a..b, ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      ((((1 / b : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ)) -
        ((1 / a : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ))) -
        ∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) := by
    have hcongr : EqOn (fun u => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)))
        (fun u => (((1 / u : ℝ) : ℂ)) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) (Set.uIcc a b) := by
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      dsimp only
      rw [trapezoidWindow_eq_one_of_mem_Icc hwLo hu.1 hu.2]
    rw [intervalIntegral.integral_congr hcongr]
    exact ibp_exp_piece hab hξ (fun u => 1 / u) (fun u => -(1 / u ^ 2))
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        simpa [one_div, neg_div] using hasDerivAt_inv hu0)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).neg.continuousWithinAt)

  have hP3 : ∫ u in b..(b + wHi), ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      (-(((1 / b : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ))) -
        ∫ u in b..(b + wHi), ((-((b + wHi) / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) := by
    have hcongr : EqOn (fun u => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)))
        (fun u => ((((b + wHi - u) / (wHi * u) : ℝ) : ℂ)) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) (Set.uIcc b (b + wHi)) := by
      intro u hu
      rw [Set.uIcc_of_le hle3] at hu
      dsimp only
      rw [trapezoidWindow_eq_right_ramp hwLo hwHi hab hu.1 hu.2, div_div]
    rw [intervalIntegral.integral_congr hcongr]
    have hibp := ibp_exp_piece hle3 hξ (fun u => (b + wHi - u) / (wHi * u)) (fun u => -((b + wHi) / (wHi * u ^ 2)))
      (fun u hu => by
        rw [Set.uIcc_of_le hle3] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        have hd := ((hasDerivAt_const u (b + wHi)).fun_sub (hasDerivAt_id u)).fun_div
          ((hasDerivAt_id u).const_mul wHi) (mul_ne_zero hwHi.ne' hu0)
        refine hd.congr_deriv ?_
        simp only [id_eq]; field_simp [hwHi.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le hle3] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero hwHi.ne' (pow_ne_zero 2 hu0))).neg.continuousWithinAt)
    rw [hibp]
    have hb_val : (b + wHi - b) / (wHi * b) = 1 / b := by field_simp [hwHi.ne', hb_pos.ne']; ring
    have hhi_val : (b + wHi - (b + wHi)) / (wHi * (b + wHi)) = 0 := by simp
    rw [hb_val, hhi_val, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [hP1, hP2, hP3]
  ring

lemma integral_inv_sq_Icc {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∫ u in p..q, (1 : ℝ) / u ^ 2 = 1 / p - 1 / q := by
  have hd : ∀ u ∈ Set.uIcc p q, HasDerivAt (fun t : ℝ => -(1 / t)) ((1 : ℝ) / u ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hpq] at hu
    have hu0 : u ≠ 0 := (lt_of_lt_of_le hp hu.1).ne'
    simpa [one_div] using (hasDerivAt_inv hu0).fun_neg
  have hint : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / u ^ 2) volume p q := by
    refine ContinuousOn.intervalIntegrable fun u hu => ?_
    rw [Set.uIcc_of_le hpq] at hu
    exact (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 (lt_of_lt_of_le hp hu.1).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

private lemma integral_inv_cube_Icc {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∫ u in p..q, (2 : ℝ) / u ^ 3 = 1 / p ^ 2 - 1 / q ^ 2 := by
  have hd : ∀ u ∈ Set.uIcc p q, HasDerivAt (fun t : ℝ => -(1 / t ^ 2)) ((2 : ℝ) / u ^ 3) u := by
    intro u hu
    rw [Set.uIcc_of_le hpq] at hu
    have hu0 : u ≠ 0 := (lt_of_lt_of_le hp hu.1).ne'
    have h := (hasDerivAt_const u (1 : ℝ)).fun_div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0)
    refine h.neg.congr_deriv ?_
    field_simp [hu0]; ring
  have hint : IntervalIntegrable (fun u : ℝ => (2 : ℝ) / u ^ 3) volume p q := by
    refine ContinuousOn.intervalIntegrable fun u hu => ?_
    rw [Set.uIcc_of_le hpq] at hu
    exact (continuousAt_const.div (continuousAt_id.pow 3)
      (pow_ne_zero 3 (lt_of_lt_of_le hp hu.1).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

theorem norm_trapezoidFourier_le_first {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖trapezoidFourier a b wLo wHi ξ‖ ≤ (2 / a) / |ξ| := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  rw [trapezoidFourier_ibp_one hwLo hwHi hlo hab hξ, norm_div, norm_neg, norm_mul, norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg ξ)
  have h1 : ‖∫ u in (a - wLo)..a, (((a - wLo) / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ 1 / a := by
    calc _ ≤ ∫ u in (a - wLo)..a, ‖(((a - wLo) / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ = ∫ u in (a - wLo)..a, ((a - wLo) / wLo) * (1 / u ^ 2) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le (by linarith)] at hu
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          ring
      _ = ((a - wLo) / wLo) * (1 / (a - wLo) - 1 / a) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_sq_Icc hlo (by linarith)]
      _ = 1 / a := by field_simp [hwLo.ne', hlo.ne', ha_pos.ne']; ring
  have h2 : ‖∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ 1 / a - 1 / b := by
    calc _ ≤ ∫ u in a..b, ‖((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ u in a..b, (1 : ℝ) / u ^ 2 := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (by positivity)]
      _ = 1 / a - 1 / b := integral_inv_sq_Icc ha_pos hab
  have h3 : ‖∫ u in b..(b + wHi), ((-((b + wHi) / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ 1 / b := by
    calc _ ≤ ∫ u in b..(b + wHi), ‖((-((b + wHi) / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ = ∫ u in b..(b + wHi), ((b + wHi) / wHi) * (1 / u ^ 2) := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (by positivity)]
          ring
      _ = ((b + wHi) / wHi) * (1 / b - 1 / (b + wHi)) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_sq_Icc hb_pos (by linarith)]
      _ = 1 / b := by field_simp [hwHi.ne', hb_pos.ne', (show b + wHi ≠ 0 by linarith)]; ring
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith [h1, h2, h3, show 1 / a + (1 / a - 1 / b) + 1 / b = 2 / a by ring]

theorem norm_trapezoidFourier_le_second {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    let lo := a - wLo
    let hi := b + wHi
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    ‖trapezoidFourier a b wLo wHi ξ‖ ≤ (jumps + variation) / ξ ^ 2 := by
  intro lo hi jumps variation
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hhi_pos : 0 < hi := by dsimp [hi]; linarith

  have hI1 : ∫ u in lo..a, ((lo / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      ((((lo / (wLo * a ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) -
        ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (lo : ℂ))) -
        ∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) := by
    have hibp := ibp_exp_piece (by dsimp [lo]; linarith : lo ≤ a) hξ
      (fun u => lo / (wLo * u ^ 2)) (fun u => -(2 * lo / (wLo * u ^ 3)))
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [lo]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        have hd := (hasDerivAt_const u lo).fun_div ((hasDerivAt_pow 2 u).const_mul wLo)
          (mul_ne_zero hwLo.ne' (pow_ne_zero 2 hu0))
        refine hd.congr_deriv ?_; field_simp [hwLo.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [lo]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
          (mul_ne_zero hwLo.ne' (pow_ne_zero 3 hu0))).neg.continuousWithinAt)
    have hlo_simp : lo / (wLo * lo ^ 2) = 1 / (wLo * lo) := by field_simp [hwLo.ne', hlo.ne']
    simpa [hlo_simp] using hibp
  have hI2 : ∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      (((-(1 / b ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ)) -
        ((-(1 / a ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) -
        ∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) := by
    exact ibp_exp_piece hab hξ (fun u => -(1 / u ^ 2)) (fun u => 2 / u ^ 3)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        have hd := (hasDerivAt_const u (1 : ℝ)).fun_div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0)
        refine hd.neg.congr_deriv ?_; field_simp [hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hu0)).continuousWithinAt)
  have hI3 : ∫ u in b..hi, ((-(hi / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      ((((-(1 / (wHi * hi)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (hi : ℂ)) -
        ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ))) -
        ∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) := by
    have hibp := ibp_exp_piece (by dsimp [hi]; linarith : b ≤ hi) hξ
      (fun u => -(hi / (wHi * u ^ 2))) (fun u => 2 * hi / (wHi * u ^ 3))
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [hi]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        have hd := (hasDerivAt_const u hi).fun_div ((hasDerivAt_pow 2 u).const_mul wHi)
          (mul_ne_zero hwHi.ne' (pow_ne_zero 2 hu0))
        refine hd.neg.congr_deriv ?_; field_simp [hwHi.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [hi]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
          (mul_ne_zero hwHi.ne' (pow_ne_zero 3 hu0))).continuousWithinAt)
    have hhi_simp : -(hi / (wHi * hi ^ 2)) = -(1 / (wHi * hi)) := by field_simp [hwHi.ne', hhi_pos.ne']
    simpa [hhi_simp] using hibp

  have hjump_a : lo / (wLo * a ^ 2) + 1 / a ^ 2 = 1 / (wLo * a) := by
    dsimp [lo]; field_simp [hwLo.ne', ha_pos.ne']; ring
  have hjump_b : -(1 / b ^ 2) + hi / (wHi * b ^ 2) = 1 / (wHi * b) := by
    dsimp [hi]; field_simp [hwHi.ne', hb_pos.ne']; ring
  have htot := trapezoidFourier_ibp_one hwLo hwHi hlo hab hξ
  change trapezoidFourier a b wLo wHi ξ = _ at htot
  rw [htot, hI1, hI2, hI3]
  have hcomb :
      -(((((lo / (wLo * a ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) -
          ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (lo : ℂ))) -
          ∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) +
        ((((-(1 / b ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ)) -
          ((-(1 / a ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ))) -
          ∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) +
        ((((-(1 / (wHi * hi)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (hi : ℂ)) -
          ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ))) -
          ∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ))) /
        (I * (ξ : ℂ)) =
      -(((1 / (wLo * a) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) -
        ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (lo : ℂ)) +
        ((1 / (wHi * b) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ)) -
        ((1 / (wHi * hi) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (hi : ℂ)) -
        (∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) -
        (∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) -
        (∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)))) /
        ((I * (ξ : ℂ)) ^ 2) := by
    have hca : (((lo / (wLo * a ^ 2) : ℝ) : ℂ) - ((-(1 / a ^ 2) : ℝ) : ℂ)) = ((1 / (wLo * a) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub]; congr 1; linarith [hjump_a]
    have hcb : (((-(1 / b ^ 2) : ℝ) : ℂ) - ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ)) = ((1 / (wHi * b) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub]; congr 1; linarith [hjump_b]
    have hnum :
        (((lo / (wLo * a ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) -
            ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (lo : ℂ))) -
            (∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) +
          ((((-(1 / b ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ)) -
            ((-(1 / a ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ))) -
            ∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) +
          ((((-(1 / (wHi * hi)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (hi : ℂ)) -
            ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ))) -
            ∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) =
        ((1 / (wLo * a) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) -
          ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (lo : ℂ)) +
          ((1 / (wHi * b) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ)) -
          ((1 / (wHi * hi) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (hi : ℂ)) -
          (∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) -
          (∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) -
          (∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) := by
      have hneg_hi : ((-(1 / (wHi * hi)) : ℝ) : ℂ) = -((1 / (wHi * hi) : ℝ) : ℂ) := Complex.ofReal_neg _
      rw [hneg_hi]
      linear_combination hca * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) + hcb * Complex.exp (I * (ξ : ℂ) * (b : ℂ))
    rw [← add_div, ← add_div, neg_div, div_div, ← neg_div, ← sq, hnum]
  rw [hcomb, norm_div, norm_neg, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  apply div_le_div_of_nonneg_right _ (sq_nonneg ξ)

  have hv1 : ‖∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤
      lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo := by
    calc _ ≤ ∫ u in lo..a, ‖((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by dsimp [lo]; linarith)
      _ = ∫ u in lo..a, (lo / wLo) * (2 / u ^ 3) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le (by dsimp [lo]; linarith)] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hlo hu.1
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (by positivity)]
          ring
      _ = (lo / wLo) * (1 / lo ^ 2 - 1 / a ^ 2) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_cube_Icc hlo (by linarith)]
      _ = lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo := by ring
  have hv2 : ‖∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤
      1 / a ^ 2 - 1 / b ^ 2 := by
    calc _ ≤ ∫ u in a..b, ‖(((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ u in a..b, (2 : ℝ) / u ^ 3 := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le hab] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = 1 / a ^ 2 - 1 / b ^ 2 := integral_inv_cube_Icc ha_pos hab
  have hv3 : ‖∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi := by
    calc _ ≤ ∫ u in b..hi, ‖(((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by dsimp [hi]; linarith)
      _ = ∫ u in b..hi, (hi / wHi) * (2 / u ^ 3) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le (by dsimp [hi]; linarith)] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hb_pos hu.1
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          ring
      _ = (hi / wHi) * (1 / b ^ 2 - 1 / hi ^ 2) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_cube_Icc hb_pos (by dsimp [hi]; linarith)]
      _ = hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi := by ring
  have hb1 : ‖((1 / (wLo * a) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ))‖ = 1 / (wLo * a) := by
    rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hb2 : ‖((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (lo : ℂ))‖ = 1 / (wLo * lo) := by
    rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hb3 : ‖((1 / (wHi * b) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ))‖ = 1 / (wHi * b) := by
    rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hb4 : ‖((1 / (wHi * hi) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (hi : ℂ))‖ = 1 / (wHi * hi) := by
    rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hj_eq : jumps = 1 / (wLo * a) + 1 / (wLo * lo) + 1 / (wHi * b) + 1 / (wHi * hi) := by
    dsimp [jumps]; ring
  have htri : ∀ (z₁ z₂ z₃ z₄ z₅ z₆ z₇ : ℂ),
      ‖z₁ - z₂ + z₃ - z₄ - z₅ - z₆ - z₇‖ ≤
        ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ + ‖z₆‖ + ‖z₇‖ := by
    intro z₁ z₂ z₃ z₄ z₅ z₆ z₇
    have t1 := norm_sub_le (z₁ - z₂ + z₃ - z₄ - z₅ - z₆) z₇
    have t2 := norm_sub_le (z₁ - z₂ + z₃ - z₄ - z₅) z₆
    have t3 := norm_sub_le (z₁ - z₂ + z₃ - z₄) z₅
    have t4 := norm_sub_le (z₁ - z₂ + z₃) z₄
    have t5 := norm_add_le (z₁ - z₂) z₃
    have t6 := norm_sub_le z₁ z₂
    linarith
  refine (htri _ _ _ _ _ _ _).trans ?_
  rw [hb1, hb2, hb3, hb4]
  dsimp [variation]
  linarith

theorem norm_trapezoidFourier_le_pieces {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    let lo := a - wLo
    let hi := b + wHi
    ‖trapezoidFourier a b wLo wHi ξ‖ ≤
      (min (1 / a) ((2 / (wLo * lo)) / |ξ|) +
       min (1 / b) ((2 * hi / (wHi * b ^ 2)) / |ξ|) +
       min (1 / a - 1 / b) ((2 / a ^ 2) / |ξ|)) / |ξ| := by
  intro lo hi
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hhi_pos : 0 < hi := by dsimp [hi]; linarith
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ

  have hmonotone_ibp : ∀ (p q : ℝ) (hpq : p ≤ q) (g g' : ℝ → ℝ),
      (∀ u ∈ Set.uIcc p q, HasDerivAt g (g' u) u) →
      ContinuousOn g' (Set.uIcc p q) →
      (∀ u ∈ Set.Icc p q, g' u ≤ 0) →
      0 ≤ g q →
      ‖∫ u in p..q, (g u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ (2 * g p) / |ξ| := by
    intro p q hpq g g' hd hcont hgnp hgq
    rw [ibp_exp_piece hpq hξ g g' hd hcont, norm_div, norm_mul, norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    apply div_le_div_of_nonneg_right _ hξ_pos.le
    have hgp : g q ≤ g p := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
      have hnp : ∫ u in p..q, g' u ≤ 0 := by
        have h0 := intervalIntegral.integral_mono_on hpq (hcont.intervalIntegrable (μ := volume))
          (intervalIntegrable_const (μ := volume)) (fun u hu => hgnp u hu)
        simpa using h0
      linarith
    have hint_g' : ‖∫ u in p..q, (g' u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ g p - g q := by
      calc _ ≤ ∫ u in p..q, ‖(g' u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hpq
        _ = ∫ u in p..q, (-g' u) := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le hpq] at hu
            rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonpos (hgnp u hu)]
        _ = -(∫ u in p..q, g' u) := intervalIntegral.integral_neg
        _ = g p - g q := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]; ring
    have h1 := norm_sub_le
      ((g q : ℂ) * Complex.exp (I * (ξ : ℂ) * (q : ℂ)) - (g p : ℂ) * Complex.exp (I * (ξ : ℂ) * (p : ℂ)))
      (∫ u in p..q, (g' u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)))
    have h2 := norm_sub_le
      ((g q : ℂ) * Complex.exp (I * (ξ : ℂ) * (q : ℂ)))
      ((g p : ℂ) * Complex.exp (I * (ξ : ℂ) * (p : ℂ)))
    rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg hgq,
      norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (hgq.trans hgp)] at h2
    linarith
  rw [trapezoidFourier_ibp_one hwLo hwHi hlo hab hξ, norm_div, norm_neg, norm_mul, norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ hξ_pos.le

  have hP1_a : ‖∫ u in lo..a, ((lo / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ 1 / a := by
    calc _ ≤ ∫ u in lo..a, ‖((lo / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by dsimp [lo]; linarith)
      _ = ∫ u in lo..a, (lo / wLo) * (1 / u ^ 2) := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
      _ = 1 / a := by
          rw [intervalIntegral.integral_const_mul, integral_inv_sq_Icc hlo (by linarith)]
          field_simp [hwLo.ne', hlo.ne', ha_pos.ne']; ring
  have hP1_b : ‖∫ u in lo..a, ((lo / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤
      (2 / (wLo * lo)) / |ξ| := by
    have h := hmonotone_ibp lo a (by dsimp [lo]; linarith)
      (fun u => lo / (wLo * u ^ 2)) (fun u => -(2 * lo / (wLo * u ^ 3)))
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [lo]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        refine ((hasDerivAt_const u lo).fun_div ((hasDerivAt_pow 2 u).const_mul wLo)
          (mul_ne_zero hwLo.ne' (pow_ne_zero 2 hu0))).congr_deriv ?_; field_simp [hwLo.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [lo]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
          (mul_ne_zero hwLo.ne' (pow_ne_zero 3 hu0))).neg.continuousWithinAt)
      (fun u hu => by have := lt_of_lt_of_le hlo hu.1; exact neg_nonpos.mpr (by positivity))
      (by positivity)
    have hsimp : 2 * (lo / (wLo * lo ^ 2)) = 2 / (wLo * lo) := by field_simp [hwLo.ne', hlo.ne']
    rwa [hsimp] at h

  have hP2_eq : ‖∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ =
      ‖∫ u in a..b, ((1 / u ^ 2 : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ := by
    rw [← norm_neg, ← intervalIntegral.integral_neg]
    congr 1; refine intervalIntegral.integral_congr fun u _ => ?_; push_cast; ring
  have hP2_a : ‖∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ 1 / a - 1 / b := by
    calc _ ≤ ∫ u in a..b, ‖((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ u in a..b, (1 : ℝ) / u ^ 2 := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (by positivity)]
      _ = 1 / a - 1 / b := integral_inv_sq_Icc ha_pos hab
  have hP2_b : ‖∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤
      (2 / a ^ 2) / |ξ| := by
    rw [hP2_eq]
    have h := hmonotone_ibp a b hab (fun u => 1 / u ^ 2) (fun u => -(2 / u ^ 3))
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        refine ((hasDerivAt_const u (1 : ℝ)).fun_div (hasDerivAt_pow 2 u)
          (pow_ne_zero 2 hu0)).congr_deriv ?_; field_simp [hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hu0)).neg.continuousWithinAt)
      (fun u hu => by have := lt_of_lt_of_le ha_pos hu.1; exact neg_nonpos.mpr (by positivity))
      (by positivity)
    rw [mul_one_div] at h
    exact h

  have hP3_eq : ‖∫ u in b..hi, ((-(hi / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ =
      ‖∫ u in b..hi, ((hi / (wHi * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ := by
    rw [← norm_neg, ← intervalIntegral.integral_neg]
    congr 1; refine intervalIntegral.integral_congr fun u _ => ?_; push_cast; ring
  have hP3_a : ‖∫ u in b..hi, ((-(hi / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ 1 / b := by
    calc _ ≤ ∫ u in b..hi, ‖((-(hi / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by dsimp [hi]; linarith)
      _ = ∫ u in b..hi, (hi / wHi) * (1 / u ^ 2) := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (by positivity)]; ring
      _ = 1 / b := by
          rw [intervalIntegral.integral_const_mul, integral_inv_sq_Icc hb_pos (by dsimp [hi]; linarith)]
          field_simp [hwHi.ne', hb_pos.ne', hhi_pos.ne']; ring
  have hP3_b : ‖∫ u in b..hi, ((-(hi / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤
      (2 * hi / (wHi * b ^ 2)) / |ξ| := by
    rw [hP3_eq]
    have h := hmonotone_ibp b hi (by dsimp [hi]; linarith)
      (fun u => hi / (wHi * u ^ 2)) (fun u => -(2 * hi / (wHi * u ^ 3)))
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [hi]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        refine ((hasDerivAt_const u hi).fun_div ((hasDerivAt_pow 2 u).const_mul wHi)
          (mul_ne_zero hwHi.ne' (pow_ne_zero 2 hu0))).congr_deriv ?_; field_simp [hwHi.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [hi]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
          (mul_ne_zero hwHi.ne' (pow_ne_zero 3 hu0))).neg.continuousWithinAt)
      (fun u hu => by have := lt_of_lt_of_le hb_pos hu.1; exact neg_nonpos.mpr (by positivity))
      (by positivity)
    have hsimp : 2 * (hi / (wHi * b ^ 2)) = 2 * hi / (wHi * b ^ 2) := by ring
    rwa [hsimp] at h
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have hm1 := le_min hP1_a hP1_b
  have hm2 := le_min hP2_a hP2_b
  have hm3 := le_min hP3_a hP3_b
  linarith

private lemma eulerMaclaurin_inv_step {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    (Complex.log (z + ((k + 1 : ℕ) : ℂ)) - Complex.log (z + (k : ℂ))) -
        ((z + (k : ℂ))⁻¹ + (z + ((k + 1 : ℕ) : ℂ))⁻¹) / 2 =
      -∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
        ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3)) := by
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hzu_re : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), 0 < (z + (u : ℂ)).re := by
    intro u hu
    rw [Set.uIcc_of_le hk_le] at hu
    simp; linarith [Nat.cast_nonneg (α := ℝ) k, hu.1]
  have hzu_ne : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), z + (u : ℂ) ≠ 0 := fun u hu =>
    Complex.ne_zero_of_re_pos (hzu_re u hu)
  let Φ : ℝ → ℂ := fun u =>
    ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (-(1 / (z + (u : ℂ)) ^ 2))) -
      ((((k : ℝ) + 1 / 2 - u : ℝ) : ℂ) * (z + (u : ℂ))⁻¹)
  have hΦ_deriv : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt Φ
        ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3) +
          (z + (u : ℂ))⁻¹) u := by
    intro u hu
    have hne := hzu_ne u hu
    have hlin : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 u := by
      simpa using (hasDerivAt_const u z).fun_add (Complex.ofRealCLM.hasDerivAt (x := u))
    have hd_inv : HasDerivAt (fun t : ℝ => (z + (t : ℂ))⁻¹) (-(1 / (z + (u : ℂ)) ^ 2)) u := by
      have h := (hasDerivAt_const u (1 : ℂ)).fun_div hlin hne
      simpa only [one_div, zero_mul, one_mul, zero_sub, neg_div] using h
    have hd_inv2 : HasDerivAt (fun t : ℝ => -(1 / (z + (t : ℂ)) ^ 2)) (2 / (z + (u : ℂ)) ^ 3) u := by
      have h := (hasDerivAt_const u (1 : ℂ)).fun_div (hlin.pow 2) (pow_ne_zero 2 hne)
      refine h.fun_neg.congr_deriv ?_
      simp only [Pi.pow_apply]; field_simp [hne]; ring
    have hd_b2 : HasDerivAt (fun t : ℝ => (((t - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - t) / 2 : ℝ) : ℂ))
        ((((k : ℝ) + 1 / 2 - u : ℝ) : ℂ)) u := by
      have hr : HasDerivAt (fun t : ℝ => (t - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - t) / 2)
          ((k : ℝ) + 1 / 2 - u) u := by
        have h1 := ((hasDerivAt_id u).sub_const (k : ℝ)).fun_mul
          ((hasDerivAt_const u (((k + 1 : ℕ) : ℝ))).fun_sub (hasDerivAt_id u))
        refine (h1.div_const 2).congr_deriv ?_; simp only [id_eq]; push_cast; ring
      exact hr.ofReal_comp
    have hd_b1 : HasDerivAt (fun t : ℝ => (((k : ℝ) + 1 / 2 - t : ℝ) : ℂ)) (-1 : ℂ) u := by
      have hr : HasDerivAt (fun t : ℝ => (k : ℝ) + 1 / 2 - t) (-1) u := by
        simpa using (hasDerivAt_const u ((k : ℝ) + 1 / 2)).fun_sub (hasDerivAt_id u)
      simpa using hr.ofReal_comp
    refine ((hd_b2.fun_mul hd_inv2).fun_sub (hd_b1.fun_mul hd_inv)).congr_deriv ?_
    ring
  have hint_g : IntervalIntegrable (fun u : ℝ => (z + (u : ℂ))⁻¹) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    (ContinuousOn.inv₀ (continuousOn_const.add Complex.continuous_ofReal.continuousOn) hzu_ne).intervalIntegrable
  have hint_r : IntervalIntegrable
      (fun u : ℝ => ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3)))
      volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    have hc1 : ContinuousOn (fun u : ℝ => (((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ))
        (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
      (Complex.continuous_ofReal.comp
        (((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)).div_const 2)).continuousOn
    have hlin_c : Continuous (fun u : ℝ => z + (u : ℂ)) :=
      continuous_const.add Complex.continuous_ofReal
    have hc2 : ContinuousOn (fun u : ℝ => (2 : ℂ) / (z + (u : ℂ)) ^ 3) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      simp_rw [div_eq_mul_inv]
      exact continuousOn_const.mul ((hlin_c.pow 3).continuousOn.inv₀ fun u hu => pow_ne_zero 3 (hzu_ne u hu))
    exact hc1.mul hc2
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv (hint_r.add hint_g)
  rw [intervalIntegral.integral_add hint_r hint_g] at hftc1
  have hΦ_diff : Φ ((k + 1 : ℕ) : ℝ) - Φ (k : ℝ) =
      ((z + (k : ℂ))⁻¹ + (z + ((k + 1 : ℕ) : ℂ))⁻¹) / 2 := by
    dsimp [Φ]
    have h1 : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) / 2 = 0 := by ring
    have h2 : ((k : ℝ) - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 = 0 := by ring
    have h3 : (k : ℝ) + 1 / 2 - ((k + 1 : ℕ) : ℝ) = -(1 / 2 : ℝ) := by push_cast; ring
    have h4 : (k : ℝ) + 1 / 2 - (k : ℝ) = (1 / 2 : ℝ) := by ring
    rw [h1, h2, h3, h4]
    push_cast; ring
  have hlog_int : ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (z + (u : ℂ))⁻¹ =
      Complex.log (z + ((k + 1 : ℕ) : ℂ)) - Complex.log (z + (k : ℂ)) := by
    have hd_log : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => Complex.log (z + (t : ℂ))) ((z + (u : ℂ))⁻¹) u := by
      intro u hu
      have hmem : z + (u : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (hzu_re u hu))
      have hlogC : HasDerivAt (fun w : ℂ => Complex.log (z + w)) ((z + (u : ℂ))⁻¹) (u : ℂ) := by
        have hlinC : HasDerivAt (fun w : ℂ => z + w) 1 (u : ℂ) := by
          simpa using (hasDerivAt_const (u : ℂ) z).fun_add (hasDerivAt_id (u : ℂ))
        simpa [Function.comp_def] using (Complex.hasDerivAt_log hmem).comp (u : ℂ) hlinC
      exact hlogC.comp_ofReal
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hint_g
  rw [hΦ_diff, hlog_int] at hftc1
  linear_combination hftc1

private lemma integral_inv_norm_cube_le {z : ℂ} (hz : 0 < z.re) (N : ℕ) :
    ∫ u in (0 : ℝ)..(N : ℝ), (1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3 ≤
      1 / (‖z‖ * (‖z‖ + z.re)) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  by_cases hy : z.im = 0
  · have hnorm_eq : ∀ u : ℝ, 0 ≤ u → ‖z + (u : ℂ)‖ = z.re + u := fun u hu => by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [hy, Real.sqrt_mul_self (by linarith : 0 ≤ z.re + u)]
    have hz_norm : ‖z‖ = z.re := by simpa using hnorm_eq 0 le_rfl
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) (N : ℝ),
        HasDerivAt (fun t : ℝ => -(1 / (2 * (z.re + t) ^ 2))) (1 / (z.re + u) ^ 3) u := by
      intro u hu
      rw [Set.uIcc_of_le hN0] at hu
      have hpos : 0 < z.re + u := by linarith [hu.1]
      have hd1 := (hasDerivAt_const u (1 : ℝ)).fun_div
        ((((hasDerivAt_const u z.re).fun_add (hasDerivAt_id u)).pow 2).const_mul 2)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hpos.ne'))
      refine hd1.fun_neg.congr_deriv ?_
      simp only [Pi.pow_apply, id_eq]; field_simp [hpos.ne']; ring
    have hint : IntervalIntegrable (fun u : ℝ => 1 / (z.re + u) ^ 3) volume (0 : ℝ) (N : ℝ) := by
      refine ContinuousOn.intervalIntegrable fun u hu => ?_
      rw [Set.uIcc_of_le hN0] at hu
      exact (continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 3)
        (pow_ne_zero 3 (by linarith [hu.1] : z.re + u ≠ 0))).continuousWithinAt
    have hcongr : EqOn (fun u : ℝ => 1 / ‖z + (u : ℂ)‖ ^ 3) (fun u : ℝ => 1 / (z.re + u) ^ 3)
        (Set.uIcc (0 : ℝ) (N : ℝ)) := fun u hu => by
      rw [Set.uIcc_of_le hN0] at hu; dsimp only; rw [hnorm_eq u hu.1]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, hz_norm]
    have hnn : 0 ≤ 1 / (2 * (z.re + (N : ℝ)) ^ 2) := by positivity
    have heq : 1 / (2 * (z.re + 0) ^ 2) = 1 / (z.re * (z.re + z.re)) := by ring
    linarith
  ·
    let F : ℝ → ℝ := fun u => (z.re + u) / (z.im ^ 2 * Real.sqrt ((z.re + u) ^ 2 + z.im ^ 2))
    have hy2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero hy
    have hnorm_sq : ∀ u : ℝ, ‖z + (u : ℂ)‖ = Real.sqrt ((z.re + u) ^ 2 + z.im ^ 2) := fun u => by
      rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
    have hF_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) (N : ℝ),
        HasDerivAt F (1 / ‖z + (u : ℂ)‖ ^ 3) u := by
      intro u _
      have hr_pos : 0 < (z.re + u) ^ 2 + z.im ^ 2 := by positivity
      have hsq_pos : 0 < Real.sqrt ((z.re + u) ^ 2 + z.im ^ 2) := Real.sqrt_pos.mpr hr_pos
      have hlin : HasDerivAt (fun t : ℝ => z.re + t) 1 u := by
        simpa using (hasDerivAt_const u z.re).fun_add (hasDerivAt_id u)
      have hrad : HasDerivAt (fun t : ℝ => (z.re + t) ^ 2 + z.im ^ 2) (2 * (z.re + u)) u := by
        simpa using (hlin.pow 2).add_const (z.im ^ 2)
      have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt ((z.re + t) ^ 2 + z.im ^ 2))
          ((z.re + u) / Real.sqrt ((z.re + u) ^ 2 + z.im ^ 2)) u := by
        refine (hrad.sqrt hr_pos.ne').congr_deriv ?_; ring
      have hd := hlin.fun_div (hsqrt.const_mul (z.im ^ 2)) (mul_ne_zero hy2.ne' hsq_pos.ne')
      refine hd.congr_deriv ?_
      rw [hnorm_sq u]
      have hsq2 : Real.sqrt ((z.re + u) ^ 2 + z.im ^ 2) ^ 2 = (z.re + u) ^ 2 + z.im ^ 2 :=
        Real.sq_sqrt hr_pos.le
      field_simp [hy2.ne', hsq_pos.ne']
      rw [hsq2]; ring
    have hint : IntervalIntegrable (fun u : ℝ => 1 / ‖z + (u : ℂ)‖ ^ 3) volume (0 : ℝ) (N : ℝ) := by
      refine ContinuousOn.intervalIntegrable fun u _ => ?_
      have hne : ‖z + (u : ℂ)‖ ≠ 0 := by rw [hnorm_sq u]; exact (Real.sqrt_pos.mpr (by positivity)).ne'
      exact (continuousAt_const.div
        (((continuousAt_const.add Complex.continuous_ofReal.continuousAt).norm).pow 3)
        (pow_ne_zero 3 hne)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
    dsimp [F]
    have hFN_le : (z.re + (N : ℝ)) / (z.im ^ 2 * Real.sqrt ((z.re + (N : ℝ)) ^ 2 + z.im ^ 2)) ≤ 1 / z.im ^ 2 := by
      have hle : z.re + (N : ℝ) ≤ Real.sqrt ((z.re + (N : ℝ)) ^ 2 + z.im ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith [sq_nonneg z.im])
      have hsq_pos : 0 < Real.sqrt ((z.re + (N : ℝ)) ^ 2 + z.im ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_div_iff₀ (mul_pos hy2 hsq_pos) hy2]
      nlinarith
    have hnorm0 : Real.sqrt ((z.re + 0) ^ 2 + z.im ^ 2) = ‖z‖ := by
      simpa using (hnorm_sq 0).symm
    rw [hnorm0, add_zero]
    have hnorm_ge : z.re ≤ ‖z‖ := Complex.re_le_norm z
    have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le hz hnorm_ge
    have hsq_z : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have halg : 1 / z.im ^ 2 - z.re / (z.im ^ 2 * ‖z‖) = 1 / (‖z‖ * (‖z‖ + z.re)) := by
      field_simp [hy2.ne', hnorm_pos.ne', (show ‖z‖ + z.re ≠ 0 by linarith)]
      nlinarith [hsq_z]
    linarith

theorem norm_digamma_sub_log_add_inv_two_le {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.digamma z - Complex.log z + 1 / (2 * z)‖ ≤ 1 / (4 * ‖z‖ * (‖z‖ + z.re)) := by
  have hz_ne : z ≠ 0 := Complex.ne_zero_of_re_pos hz
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  rw [digamma_eq_gaussDigamma hz]

  let gTerm : ℕ → ℂ := fun k => ((k + 1 : ℕ) : ℂ)⁻¹ - (z + (k : ℂ))⁻¹
  have hgSum : Summable gTerm := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ => ‖z - 1‖ * ((k : ℝ) ^ 2)⁻¹)
      ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
    have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hzk : z + (k : ℂ) ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
    have heq : gTerm k = (z - 1) / (((k + 1 : ℕ) : ℂ) * (z + (k : ℂ))) := by
      dsimp [gTerm]; field_simp [hk1, hzk]; push_cast; ring
    rw [heq, norm_div, norm_mul, Complex.norm_natCast, div_eq_mul_inv]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : (k : ℝ) ≤ ‖z + (k : ℂ)‖ := by
      calc (k : ℝ) ≤ (z + (k : ℂ)).re := by simp; linarith
        _ ≤ ‖z + (k : ℂ)‖ := Complex.re_le_norm _
    have hprod : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖ := by
      calc (k : ℝ) ^ 2 = (k : ℝ) * (k : ℝ) := sq _
        _ ≤ _ := mul_le_mul h1 h2 hk_pos.le (by positivity)
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hk_pos 2) hprod) (norm_nonneg _)
  let seq : ℕ → ℂ := fun N =>
    (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range N, gTerm k) - Complex.log z + 1 / (2 * z)
  have htend_seq : Tendsto seq atTop (𝓝 ((-(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, gTerm k) -
      Complex.log z + 1 / (2 * z))) :=
    (((tendsto_const_nhds.add hgSum.hasSum.tendsto_sum_nat).sub tendsto_const_nhds).add tendsto_const_nhds)

  have hseq_eq : ∀ N : ℕ, 1 ≤ N →
      seq N =
        (((harmonic N : ℝ) - Real.log (N : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ) +
        (Complex.log (N : ℂ) - Complex.log (z + (N : ℂ))) +
        1 / (2 * (z + (N : ℂ))) -
        ∑ k ∈ Finset.range N, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3)) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlogN : ((Real.log (N : ℝ) : ℝ) : ℂ) = Complex.log (N : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hN_pos.le]
    have hharm : ((harmonic N : ℝ) : ℂ) = ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ)⁻¹ := by
      unfold harmonic; push_cast; rfl
    have htel_log : ∑ k ∈ Finset.range N, (Complex.log (z + ((k + 1 : ℕ) : ℂ)) - Complex.log (z + (k : ℂ))) =
        Complex.log (z + (N : ℂ)) - Complex.log z := by
      simpa using Finset.sum_range_sub (fun k : ℕ => Complex.log (z + (k : ℂ))) N
    have htel_inv : ∑ k ∈ Finset.range N, ((z + ((k + 1 : ℕ) : ℂ))⁻¹ - (z + (k : ℂ))⁻¹) =
        (z + (N : ℂ))⁻¹ - z⁻¹ := by
      simpa using Finset.sum_range_sub (fun k : ℕ => (z + (k : ℂ))⁻¹) N
    have hsum_em :
        (Complex.log (z + (N : ℂ)) - Complex.log z) -
          ((∑ k ∈ Finset.range N, (z + (k : ℂ))⁻¹) + ((z + (N : ℂ))⁻¹ - z⁻¹) / 2) =
        -∑ k ∈ Finset.range N, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3)) := by
      have h1 : ∑ k ∈ Finset.range N,
          ((Complex.log (z + ((k + 1 : ℕ) : ℂ)) - Complex.log (z + (k : ℂ))) -
            ((z + (k : ℂ))⁻¹ + (z + ((k + 1 : ℕ) : ℂ))⁻¹) / 2) =
          -∑ k ∈ Finset.range N, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => eulerMaclaurin_inv_step hz k
      have h2 : ∑ k ∈ Finset.range N, ((z + (k : ℂ))⁻¹ + (z + ((k + 1 : ℕ) : ℂ))⁻¹) / 2 =
          (∑ k ∈ Finset.range N, (z + (k : ℂ))⁻¹) + ((z + (N : ℂ))⁻¹ - z⁻¹) / 2 := by
        have hstep : ∀ k : ℕ, ((z + (k : ℂ))⁻¹ + (z + ((k + 1 : ℕ) : ℂ))⁻¹) / 2 =
            (z + (k : ℂ))⁻¹ + ((z + ((k + 1 : ℕ) : ℂ))⁻¹ - (z + (k : ℂ))⁻¹) / 2 := fun k => by ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_div, htel_inv]
      rw [Finset.sum_sub_distrib, htel_log, h2] at h1
      exact h1
    dsimp [seq, gTerm]
    rw [Finset.sum_sub_distrib, Complex.ofReal_sub, Complex.ofReal_sub, hharm, hlogN]
    have hinv1 : 1 / (2 * z) = z⁻¹ / 2 := by rw [one_div, mul_inv, mul_comm, ← div_eq_mul_inv]
    have hinv2 : 1 / (2 * (z + (N : ℂ))) = (z + (N : ℂ))⁻¹ / 2 := by
      rw [one_div, mul_inv, mul_comm, ← div_eq_mul_inv]
    rw [hinv1, hinv2]
    linear_combination hsum_em

  have hrem_bound : ∀ N : ℕ,
      ‖∑ k ∈ Finset.range N, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3))‖ ≤
        1 / (4 * ‖z‖ * (‖z‖ + z.re)) := by
    intro N
    have hstep : ∀ k : ℕ,
        ‖∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3))‖ ≤
        (1 / 4) * ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3 := by
      intro k
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc _ ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
              ‖((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hk_le
        _ ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 / 4) * ((1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3) := by
            have hlin_c : Continuous (fun u : ℝ => z + (u : ℂ)) :=
              continuous_const.add Complex.continuous_ofReal
            have hzu_ne_k : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), z + (u : ℂ) ≠ 0 := fun u hu =>
              Complex.ne_zero_of_re_pos (by
                rw [Set.uIcc_of_le hk_le] at hu; simp; linarith [Nat.cast_nonneg (α := ℝ) k, hu.1])
            have hcont1 : ContinuousOn (fun u : ℝ =>
                ‖((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3))‖)
                (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
              refine ContinuousOn.norm ?_
              have hc1 : ContinuousOn (fun u : ℝ => (((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ))
                  (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
                (Complex.continuous_ofReal.comp
                  (((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)).div_const 2)).continuousOn
              have hc2 : ContinuousOn (fun u : ℝ => (2 : ℂ) / (z + (u : ℂ)) ^ 3)
                  (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
                simp_rw [div_eq_mul_inv]
                exact continuousOn_const.mul ((hlin_c.pow 3).continuousOn.inv₀ fun u hu => pow_ne_zero 3 (hzu_ne_k u hu))
              exact hc1.mul hc2
            have hcont2 : ContinuousOn (fun u : ℝ => (1 / 4 : ℝ) * ((1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3))
                (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
              simp_rw [one_div]
              exact continuousOn_const.mul
                (((hlin_c.norm).pow 3).continuousOn.inv₀ fun u hu => pow_ne_zero 3 (norm_ne_zero_iff.mpr (hzu_ne_k u hu)))
            refine intervalIntegral.integral_mono_on hk_le (hcont1.intervalIntegrable (μ := volume))
              (hcont2.intervalIntegrable (μ := volume)) fun u hu => ?_
            have hquad : (u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 ≤ 1 / 8 := by
              push_cast; nlinarith [sq_nonneg (u - (k : ℝ) - 1 / 2)]
            have hquad_nn : 0 ≤ (u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 :=
              div_nonneg (mul_nonneg (by linarith [hu.1]) (by linarith [hu.2])) (by norm_num)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hquad_nn, norm_div, norm_pow,
              Complex.norm_ofNat]
            calc ((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2) * (2 / ‖z + (u : ℂ)‖ ^ 3)
                ≤ (1 / 8) * (2 / ‖z + (u : ℂ)‖ ^ 3) :=
                  mul_le_mul_of_nonneg_right hquad (by positivity)
              _ = (1 / 4) * (1 / ‖z + (u : ℂ)‖ ^ 3) := by ring
        _ = (1 / 4) * ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3 :=
            intervalIntegral.integral_const_mul _ _
    have hsum_int : ∀ n : ℕ, ∑ k ∈ Finset.range n, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3 =
        ∫ u in (0 : ℝ)..(n : ℝ), (1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
        · refine ContinuousOn.intervalIntegrable fun u hu => ?_
          rw [Set.uIcc_of_le (Nat.cast_nonneg m)] at hu
          exact (continuousAt_const.div (((continuousAt_const.add Complex.continuous_ofReal.continuousAt).norm).pow 3)
            (pow_ne_zero 3 (norm_ne_zero_iff.mpr (Complex.ne_zero_of_re_pos (by simp; linarith [hu.1]))))).continuousWithinAt
        · refine ContinuousOn.intervalIntegrable fun u hu => ?_
          rw [Set.uIcc_of_le (by push_cast; linarith : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ))] at hu
          exact (continuousAt_const.div (((continuousAt_const.add Complex.continuous_ofReal.continuousAt).norm).pow 3)
            (pow_ne_zero 3 (norm_ne_zero_iff.mpr (Complex.ne_zero_of_re_pos (by
              simp; linarith [Nat.cast_nonneg (α := ℝ) m, hu.1]))))).continuousWithinAt
    calc _ ≤ ∑ k ∈ Finset.range N, ‖∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
              ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, (1 / 4) * ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3 :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = (1 / 4) * ∫ u in (0 : ℝ)..(N : ℝ), (1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3 := by
          rw [← Finset.mul_sum, hsum_int N]
      _ ≤ (1 / 4) * (1 / (‖z‖ * (‖z‖ + z.re))) :=
          mul_le_mul_of_nonneg_left (integral_inv_norm_cube_le hz N) (by norm_num)
      _ = 1 / (4 * ‖z‖ * (‖z‖ + z.re)) := by rw [one_div_mul_one_div]; congr 1; ring

  have ht1 : Tendsto (fun N : ℕ => ‖(((harmonic N : ℝ) - Real.log (N : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ)‖)
      atTop (𝓝 0) := by
    have h := Real.tendsto_harmonic_sub_log.sub (tendsto_const_nhds (x := Real.eulerMascheroniConstant))
    rw [sub_self] at h
    simpa only [Complex.norm_real, norm_zero] using h.norm
  have ht2 : Tendsto (fun N : ℕ => ‖Complex.log (N : ℂ) - Complex.log (z + (N : ℂ))‖) atTop (𝓝 0) := by
    have hrat : Tendsto (fun N : ℕ => (z + (N : ℂ)) / (N : ℂ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun N : ℕ => z * ((N : ℂ))⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => ‖((N : ℂ))⁻¹‖) atTop (𝓝 0) := by
          simpa [Function.comp_def, norm_inv, Complex.norm_natCast] using
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr h1).const_mul z
      have hcongr : (fun N : ℕ => z * ((N : ℂ))⁻¹ + 1) =ᶠ[atTop] fun N : ℕ => (z + (N : ℂ)) / (N : ℂ) := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hN0]
      simpa using (hinv.add tendsto_const_nhds).congr' hcongr
    have hlog_rat : Tendsto (fun N : ℕ => Complex.log ((z + (N : ℂ)) / (N : ℂ))) atTop (𝓝 0) := by
      have hc : ContinuousAt Complex.log (1 : ℂ) :=
        (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))).continuousAt
      simpa [Function.comp_def, Complex.log_one] using hc.tendsto.comp hrat
    have hdiff_eq : (fun N : ℕ => ‖Complex.log ((z + (N : ℂ)) / (N : ℂ))‖) =ᶠ[atTop]
        fun N : ℕ => ‖Complex.log (N : ℂ) - Complex.log (z + (N : ℂ))‖ := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hlog_div : Complex.log ((z + (N : ℂ)) / (N : ℂ)) = Complex.log (z + (N : ℂ)) - Complex.log (N : ℂ) := by
        have hre_pos : 0 < ((z + (N : ℂ)) / (N : ℂ)).re := by
          rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
          exact div_pos (by simp; linarith) hN_pos
        have hmul_eq : (z + (N : ℂ)) = ((z + (N : ℂ)) / (N : ℂ)) * (N : ℂ) := by
          have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hN0]
        have hN_arg : ((N : ℂ)).arg = 0 := by
          rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg hN_pos.le]
        have harg_mem : (((z + (N : ℂ)) / (N : ℂ)).arg + ((N : ℂ)).arg) ∈ Set.Ioc (-Real.pi) Real.pi := by
          rw [hN_arg, add_zero]
          exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
        have hadd := Complex.log_mul (Complex.ne_zero_of_re_pos hre_pos)
          (Nat.cast_ne_zero.mpr (by omega)) harg_mem
        rw [← hmul_eq] at hadd
        linear_combination -hadd
      rw [hlog_div, norm_sub_rev]
    have hnorm0 : Tendsto (fun N : ℕ => ‖Complex.log ((z + (N : ℂ)) / (N : ℂ))‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hlog_rat.norm
    exact hnorm0.congr' hdiff_eq
  have ht3 : Tendsto (fun N : ℕ => ‖1 / (2 * (z + (N : ℂ)))‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) * ((N : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hge : (N : ℝ) ≤ ‖z + (N : ℂ)‖ := by
      calc (N : ℝ) ≤ (z + (N : ℂ)).re := by simp; linarith
        _ ≤ ‖z + (N : ℂ)‖ := Complex.re_le_norm _
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
    have : 1 / (2 * ‖z + (N : ℂ)‖) ≤ 1 / (2 * (N : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [show 1 / (2 * (N : ℝ)) = (1 / 2 : ℝ) * ((N : ℝ))⁻¹ by ring]
  have hlim_rhs : Tendsto (fun N : ℕ =>
      ‖(((harmonic N : ℝ) - Real.log (N : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ)‖ +
      ‖Complex.log (N : ℂ) - Complex.log (z + (N : ℂ))‖ +
      ‖1 / (2 * (z + (N : ℂ)))‖ + 1 / (4 * ‖z‖ * (‖z‖ + z.re))) atTop
      (𝓝 (1 / (4 * ‖z‖ * (‖z‖ + z.re)))) := by
    simpa using (((ht1.add ht2).add ht3).add tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto (htend_seq.norm) hlim_rhs ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  rw [hseq_eq N hN]
  have t1 := norm_sub_le
    ((((harmonic N : ℝ) - Real.log (N : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ) +
      (Complex.log (N : ℂ) - Complex.log (z + (N : ℂ))) + 1 / (2 * (z + (N : ℂ))))
    (∑ k ∈ Finset.range N, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3)))
  have t2 := norm_add_le
    ((((harmonic N : ℝ) - Real.log (N : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ) +
      (Complex.log (N : ℂ) - Complex.log (z + (N : ℂ)))) (1 / (2 * (z + (N : ℂ))))
  have t3 := norm_add_le
    (((harmonic N : ℝ) - Real.log (N : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ)
    (Complex.log (N : ℂ) - Complex.log (z + (N : ℂ)))
  linarith [hrem_bound N]

theorem re_digamma_le_log_norm {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    (Complex.digamma z).re ≤ Real.log ‖z‖ := by
  have hz_pos : 0 < z.re := by linarith
  have hnorm_ge : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le hz_pos hnorm_ge
  have hb := (Complex.re_le_norm _).trans (norm_digamma_sub_log_add_inv_two_le hz_pos)
  have hre_split : (Complex.digamma z - Complex.log z + 1 / (2 * z)).re =
      (Complex.digamma z).re - Real.log ‖z‖ + z.re / (2 * ‖z‖ ^ 2) := by
    simp only [add_re, sub_re, Complex.log_re]
    congr 1
    rw [show (1 : ℂ) / (2 * z) = ((1 / 2 : ℝ) : ℂ) * z⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul, Complex.inv_re, Complex.sq_norm]
    ring
  rw [hre_split] at hb
  have hneg : 1 / (4 * ‖z‖ * (‖z‖ + z.re)) - z.re / (2 * ‖z‖ ^ 2) ≤ 0 := by
    have hden : 0 < 4 * ‖z‖ ^ 2 * (‖z‖ + z.re) := by positivity
    rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

theorem norm_digamma_le_log {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    ‖Complex.digamma z‖ ≤ 4 + Real.log (1 + ‖z‖) := by
  have hz_pos : 0 < z.re := by linarith
  have hnorm_ge : 1 / 2 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hnorm_pos : 0 < ‖z‖ := by linarith
  have hb := norm_digamma_sub_log_add_inv_two_le hz_pos
  have hsplit : Complex.digamma z =
      (Complex.digamma z - Complex.log z + 1 / (2 * z)) + Complex.log z - 1 / (2 * z) := by ring
  rw [hsplit]
  have htri1 := norm_sub_le ((Complex.digamma z - Complex.log z + 1 / (2 * z)) + Complex.log z) (1 / (2 * z))
  have htri2 := norm_add_le (Complex.digamma z - Complex.log z + 1 / (2 * z)) (Complex.log z)
  have hinv : ‖1 / (2 * z)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_le_one (by positivity)]
    linarith
  have hrem : 1 / (4 * ‖z‖ * (‖z‖ + z.re)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hlog : ‖Complex.log z‖ ≤ Real.log (1 + ‖z‖) + 5 / 2 := by
    have hre_abs : |Real.log ‖z‖| ≤ Real.log (1 + ‖z‖) + 7 / 10 := by
      rw [abs_le]
      constructor
      · have h1 : -Real.log 2 ≤ Real.log ‖z‖ := by
          rw [← Real.log_inv]
          exact Real.log_le_log (by norm_num) (by linarith)
        have h2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
        have h3 : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith)
        linarith
      · exact (Real.log_le_log hnorm_pos (by linarith : ‖z‖ ≤ 1 + ‖z‖)).trans (by linarith)
    have him_abs : |(Complex.log z).im| ≤ Real.pi / 2 := by
      rw [Complex.log_im]
      exact Complex.abs_arg_le_pi_div_two_iff.mpr (Or.inl hz_pos)
    have hpi : Real.pi / 2 ≤ 18 / 10 := by
      have : Real.pi < 3.15 := Real.pi_lt_d2
      linarith
    have hnorm_le : ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
      Complex.norm_le_abs_re_add_abs_im (Complex.log z)
    rw [Complex.log_re] at hnorm_le
    linarith
  linarith

def dirichletLogDeriv (σ : ℝ) : ℝ :=
  ∑' n : ℕ, Λ n / (n : ℝ) ^ σ

def clampedGAlpha (α : ℝ) : ℝ :=
  max 0 (2 * dirichletLogDeriv (1 / 2 + α) + 1 / (3 * (1 / 2 + α) ^ 2) - Real.log (628 / 100))

theorem clampedGAlpha_nonneg (α : ℝ) : 0 ≤ clampedGAlpha α :=
  le_max_left 0 _

section LSeriesLogDeriv


lemma norm_logDeriv_LFunction_le_dirichletLogDeriv {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) {σ y : ℝ} (hσ : 1 < σ) :
    ‖deriv (DirichletCharacter.LFunction ψ) ((σ : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.LFunction ψ ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      dirichletLogDeriv σ := by
  set s : ℂ := (σ : ℂ) + (y : ℂ) * I
  have hs_re : 1 < s.re := by simp [s, hσ]
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hs_re
  rw [← DirichletCharacter.LFunction_eq_LSeries ψ hs_re,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ hs_re] at hL
  have heq : deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s =
      -LSeries ((fun n : ℕ => (ψ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) s := by rw [hL, neg_div, neg_neg]
  rw [heq, norm_neg]
  have hsum_L := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hs_re).norm
  have hsum_ζ : Summable (fun n : ℕ => Λ n / (n : ℝ) ^ σ) := by
    have hZ := (ArithmeticFunction.LSeriesSummable_vonMangoldt (show (1 : ℝ) < (σ : ℂ).re by simp [hσ])).norm
    have hterm : (fun n : ℕ => ‖LSeries.term ((fun n : ℕ => (Λ n : ℂ))) (σ : ℂ) n‖) = fun n : ℕ => Λ n / (n : ℝ) ^ σ := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.ofReal_re]
    exact hterm ▸ hZ
  calc ‖LSeries ((fun n : ℕ => (ψ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term ((fun n : ℕ => (ψ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) s n‖ := norm_tsum_le_tsum_norm hsum_L
    _ ≤ ∑' n : ℕ, Λ n / (n : ℝ) ^ σ := by
        refine Summable.tsum_le_tsum (fun n => ?_) hsum_L hsum_ζ
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · simp only [LSeries.term_of_ne_zero hn0, Pi.mul_apply, norm_div, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
          simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]
          have h1 : ‖ψ n‖ * Λ n ≤ 1 * Λ n :=
            mul_le_mul_of_nonneg_right (ψ.norm_le_one n) ArithmeticFunction.vonMangoldt_nonneg
          rw [one_mul] at h1
          exact div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)

lemma dirichletLogDeriv_antitone {σ : ℝ} (hσ : 3 / 2 ≤ σ) :
    dirichletLogDeriv σ ≤ dirichletLogDeriv (3 / 2) := by
  have hsum_32 : Summable (fun n : ℕ => Λ n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
    have hZ := (ArithmeticFunction.LSeriesSummable_vonMangoldt (show (1 : ℝ) < (3 / 2 : ℂ).re by norm_num)).norm
    have hterm : (fun n : ℕ => ‖LSeries.term ((fun n : ℕ => (Λ n : ℂ))) (3 / 2 : ℂ) n‖) =
        fun n : ℕ => Λ n / (n : ℝ) ^ (3 / 2 : ℝ) := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; norm_num
    exact hterm ▸ hZ
  have hsum_σ : Summable (fun n : ℕ => Λ n / (n : ℝ) ^ σ) := by
    have hZ := (ArithmeticFunction.LSeriesSummable_vonMangoldt (show (1 : ℝ) < (σ : ℂ).re by simp; linarith)).norm
    have hterm : (fun n : ℕ => ‖LSeries.term ((fun n : ℕ => (Λ n : ℂ))) (σ : ℂ) n‖) = fun n : ℕ => Λ n / (n : ℝ) ^ σ := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.ofReal_re]
    exact hterm ▸ hZ
  refine Summable.tsum_le_tsum (fun n => ?_) hsum_σ hsum_32
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le hn1 hσ)

end LSeriesLogDeriv

lemma norm_logDeriv_gammaFactor_re_ge_one {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s‖ ≤
      3 + (1 / 2) * Real.log (1 + (‖s‖ + 1) / 2) := by
  have hlogpi : ‖-(Real.log Real.pi : ℂ) / 2‖ ≤ 3 / 4 := by
    rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
    have hpi : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log Real.pi_pos Real.pi_le_four
    have h4 : Real.log 4 ≤ 7 / 5 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num; linarith [Real.log_two_lt_d9]
    linarith
  have hstep : ∀ (w : ℂ), 1 ≤ w.re → ‖w‖ ≤ ‖s‖ + 1 →
      ‖deriv Gammaℝ w / Gammaℝ w‖ ≤ 3 + (1 / 2) * Real.log (1 + (‖s‖ + 1) / 2) := by
    intro w hw hw_norm
    rw [logDeriv_Gammaℝ_eq (by linarith)]
    have hw2_re : 1 / 2 ≤ (w / 2).re := by rw [div_ofNat_re]; linarith
    have hdig := norm_digamma_le_log hw2_re
    have htri := norm_add_le (-(Real.log Real.pi : ℂ) / 2) ((1 / 2 : ℂ) * Complex.digamma (w / 2))
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at htri
    have hlog_mono : Real.log (1 + ‖w / 2‖) ≤ Real.log (1 + (‖s‖ + 1) / 2) := by
      apply Real.log_le_log (by positivity)
      rw [norm_div, Complex.norm_ofNat]
      linarith
    linarith
  rcases ψ.even_or_odd with hψ | hψ
  · rw [show DirichletCharacter.gammaFactor ψ = Gammaℝ from funext hψ.gammaFactor_def]
    exact hstep s hs (by linarith)
  · have hd : deriv (DirichletCharacter.gammaFactor ψ) s = deriv Gammaℝ (s + 1) := by
      rw [show DirichletCharacter.gammaFactor ψ = fun w => Gammaℝ (w + 1) from funext hψ.gammaFactor_def,
        deriv_comp_add_const]
    have hv : DirichletCharacter.gammaFactor ψ s = Gammaℝ (s + 1) := hψ.gammaFactor_def s
    rw [hd, hv]
    have htri : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa [norm_one] using norm_add_le s (1 : ℂ)
    exact hstep (s + 1) (by simp; linarith) htri

lemma re_logDeriv_gammaFactor_le {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {σ y : ℝ} (hσ1 : 1 < σ) (hσ3 : σ ≤ 3) :
    (deriv (DirichletCharacter.gammaFactor ψ) ((σ : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ ((σ : ℂ) + (y : ℂ) * I)).re ≤
      -(1 / 2) * Real.log (628 / 100) + (1 / 2) * Real.log (4 + |y|) := by
  have hpi : (628 / 100 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d2]
  have hlog2pi : Real.log (628 / 100) ≤ Real.log (2 * Real.pi) :=
    Real.log_le_log (by norm_num) hpi
  have hstep : ∀ (κ : ℝ), 0 ≤ κ → κ ≤ 1 →
      (deriv Gammaℝ (((σ + κ : ℝ) : ℂ) + (y : ℂ) * I) /
        Gammaℝ (((σ + κ : ℝ) : ℂ) + (y : ℂ) * I)).re ≤
      -(1 / 2) * Real.log (628 / 100) + (1 / 2) * Real.log (4 + |y|) := by
    intro κ hκ0 hκ1
    set w : ℂ := ((σ + κ : ℝ) : ℂ) + (y : ℂ) * I
    have hw_re : 1 < w.re := by simp [w]; linarith
    rw [logDeriv_Gammaℝ_eq (by linarith), show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num]
    simp only [add_re, div_ofNat_re, neg_re, ofReal_re, Complex.re_ofReal_mul]
    have hw2_re : 1 / 2 ≤ (w / 2).re := by rw [div_ofNat_re]; linarith
    have hdig := re_digamma_le_log_norm hw2_re
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr (Complex.ne_zero_of_re_pos (by linarith))
    have hlog_w2 : Real.log ‖w / 2‖ = Real.log ‖w‖ - Real.log 2 := by
      rw [norm_div, Complex.norm_ofNat, Real.log_div hw_norm_pos.ne' (by norm_num)]
    have hw_le : ‖w‖ ≤ 4 + |y| := by
      have h1 := Complex.norm_le_abs_re_add_abs_im w
      have hre : w.re = σ + κ := by simp [w]
      have him : w.im = y := by simp [w]
      rw [hre, him, abs_of_pos (by linarith)] at h1
      linarith
    have hlog_w : Real.log ‖w‖ ≤ Real.log (4 + |y|) := Real.log_le_log hw_norm_pos hw_le
    have hlog_2pi_split : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
      Real.log_mul (by norm_num) Real.pi_pos.ne'
    linarith
  rcases ψ.even_or_odd with hψ | hψ
  · rw [show DirichletCharacter.gammaFactor ψ = Gammaℝ from funext hψ.gammaFactor_def]
    simpa [add_zero] using hstep 0 le_rfl zero_le_one
  · have hd : deriv (DirichletCharacter.gammaFactor ψ) ((σ : ℂ) + (y : ℂ) * I) =
        deriv Gammaℝ ((((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      rw [show DirichletCharacter.gammaFactor ψ = fun w => Gammaℝ (w + 1) from funext hψ.gammaFactor_def,
        deriv_comp_add_const]
      congr 1; push_cast; ring
    have hv : DirichletCharacter.gammaFactor ψ ((σ : ℂ) + (y : ℂ) * I) =
        Gammaℝ ((((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      rw [hψ.gammaFactor_def]; congr 1; push_cast; ring
    rw [hd, hv]
    exact hstep 1 zero_le_one le_rfl

lemma completedLFunction_neg_logDeriv_one_sub' {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {w : ℂ} (hw : DirichletCharacter.completedLFunction ψ w ≠ 0) :
    -(deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) =
      (Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w) /
          DirichletCharacter.completedLFunction ψ⁻¹ (1 - w) := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  set z : ℂ := 1 - w
  have h1z : 1 - z = w := by dsimp [z]; ring
  have hfe_fun : (fun u : ℂ => DirichletCharacter.completedLFunction ψ (1 - u)) =
      fun u : ℂ => ((f : ℂ) ^ (u - 1 / 2) * DirichletCharacter.rootNumber ψ) *
        DirichletCharacter.completedLFunction ψ⁻¹ u := by
    ext u; simpa [mul_assoc] using hprim.completedLFunction_one_sub u
  have hlhs_ld : logDeriv (fun u : ℂ => DirichletCharacter.completedLFunction ψ (1 - u)) z =
      -(deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) := by
    have hcomp := logDeriv_comp (f := DirichletCharacter.completedLFunction ψ)
      (g := fun u : ℂ => 1 - u) (x := z)
      (DirichletCharacter.differentiable_completedLFunction hψ (1 - z))
      ((differentiableAt_const 1).sub differentiableAt_id)
    have hd_sub : deriv (fun u : ℂ => (1 : ℂ) - u) z = -1 :=
      (((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).congr_deriv (zero_sub 1)).deriv
    change logDeriv (DirichletCharacter.completedLFunction ψ ∘ fun u : ℂ => 1 - u) z = _
    rw [hcomp, hd_sub, h1z, logDeriv_apply]; ring
  have hrhs_ne : (((f : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber ψ) *
      DirichletCharacter.completedLFunction ψ⁻¹ z) ≠ 0 := by
    have hval := congrFun hfe_fun z; rwa [← h1z, hval] at hw
  have hp1_ne : (f : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber ψ ≠ 0 :=
    fun h0 => hrhs_ne (by rw [h0, zero_mul])
  have hp2_ne : DirichletCharacter.completedLFunction ψ⁻¹ z ≠ 0 :=
    fun h0 => hrhs_ne (by rw [h0, mul_zero])
  have hr_ne : DirichletCharacter.rootNumber ψ ≠ 0 := fun h0 => hp1_ne (by rw [h0, mul_zero])
  have hpow_ne : (f : ℂ) ^ (z - 1 / 2) ≠ 0 := fun h0 => hp1_ne (by rw [h0, zero_mul])
  have hd_pow : HasDerivAt (fun u : ℂ => (f : ℂ) ^ (u - 1 / 2))
      ((f : ℂ) ^ (z - 1 / 2) * (Real.log (f : ℝ) : ℂ)) z := by
    refine (((hasDerivAt_id z).sub_const (1 / 2 : ℂ)).const_cpow (Or.inl hf_ne)).congr_deriv ?_
    dsimp only [id]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg f)]; ring
  have hrhs_ld : logDeriv (fun u : ℂ => ((f : ℂ) ^ (u - 1 / 2) * DirichletCharacter.rootNumber ψ) *
      DirichletCharacter.completedLFunction ψ⁻¹ u) z =
      (Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.completedLFunction ψ⁻¹) z /
          DirichletCharacter.completedLFunction ψ⁻¹ z := by
    rw [logDeriv_fun_mul z hp1_ne hp2_ne (hd_pow.differentiableAt.mul_const _)
        (DirichletCharacter.differentiable_completedLFunction hψinv z),
      logDeriv_mul_const z _ hr_ne, logDeriv_apply, hd_pow.deriv,
      mul_div_cancel_left₀ _ hpow_ne, logDeriv_apply]
  rw [← hlhs_ld, hfe_fun, hrhs_ld]

lemma completedLFunction_logDeriv_eq_right'_ms {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    (hL_ne : DirichletCharacter.LFunction ψ s ≠ 0) :
    deriv (DirichletCharacter.completedLFunction ψ) s / DirichletCharacter.completedLFunction ψ s =
      deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s +
        deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s := by
  have hf1 : f ≠ 1 := by rintro rfl; exact hψ (Subsingleton.elim ψ 1)
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg_ne : ∀ w : ℂ, 0 < w.re → DirichletCharacter.gammaFactor ψ w ≠ 0 := fun w hw => by
    rcases ψ.even_or_odd with h | h
    · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos hw
    · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hev : DirichletCharacter.completedLFunction ψ =ᶠ[𝓝 s]
      fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w := by
    filter_upwards [hopen.mem_nhds hs] with w hw
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inr hf1)
    exact ((eq_div_iff (hg_ne w hw)).mp h1).symm
  have hd_g : DifferentiableAt ℂ (DirichletCharacter.gammaFactor ψ) s := by
    have hGR : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ Gammaℝ w := fun w hw => by
      have hw2 : 0 < (w / 2).re := by rw [div_ofNat_re]; linarith
      have hm : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) := fun m h => by
        have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [show Gammaℝ = fun u => (Real.pi : ℂ) ^ (-u / 2) * Complex.Gamma (u / 2) from funext Gammaℝ_def]
      exact (((differentiableAt_id.neg).div_const 2).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).mul
        ((Complex.differentiableAt_Gamma (w / 2) hm).comp w (differentiableAt_id.div_const 2))
    rcases ψ.even_or_odd with h | h
    · rw [show DirichletCharacter.gammaFactor ψ = Gammaℝ from funext h.gammaFactor_def]
      exact hGR s hs
    · rw [show DirichletCharacter.gammaFactor ψ = fun u => Gammaℝ (u + 1) from funext h.gammaFactor_def]
      exact (hGR (s + 1) (by simp; linarith)).comp s (differentiableAt_id.add_const 1)
  change logDeriv (DirichletCharacter.completedLFunction ψ) s = _
  have hld : logDeriv (DirichletCharacter.completedLFunction ψ) s =
      logDeriv (fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [hld, logDeriv_fun_mul s hL_ne (hg_ne s hs) (DirichletCharacter.differentiable_LFunction hψ s) hd_g,
    logDeriv_apply, logDeriv_apply]

lemma completedLFunction_eq_zero_iff_crit'_ms {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine) (s : ℂ) :
    DirichletCharacter.completedLFunction ψ s = 0 ↔
      s.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ s = 0 := by
  have hf1 : f ≠ 1 := by rintro rfl; exact hψ (Subsingleton.elim ψ 1)
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hg_ne : ∀ {χ : DirichletCharacter ℂ f} {w : ℂ}, 0 < w.re → DirichletCharacter.gammaFactor χ w ≠ 0 := by
    intro χ w hw
    rcases χ.even_or_odd with h | h
    · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos hw
    · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  constructor
  · intro hc0
    by_cases hre : 0 < s.re
    · have hLz : DirichletCharacter.LFunction ψ s = 0 := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inr hf1), hc0, zero_div]
      have hlt1 : s.re < 1 := by
        by_contra hge; push Not at hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) hge hLz
      exact ⟨hPrimLine f ψ hprim s hre hlt1 hLz, hLz⟩
    · push Not at hre
      have h1s : 1 ≤ (1 - s).re := by simp; linarith
      have hL_ne := DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) h1s
      have hcomp_inv_ne : DirichletCharacter.completedLFunction ψ⁻¹ (1 - s) ≠ 0 := by
        intro hz
        have := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - s) (Or.inr hf1)
        rw [hz, zero_div] at this; exact hL_ne this
      have hfe := hprim.completedLFunction_one_sub (1 - s)
      rw [sub_sub_cancel, hc0] at hfe
      have hf_ne : (f : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]; exact Or.inl (NeZero.ne f)
      have hroot_ne : DirichletCharacter.rootNumber ψ ≠ 0 := by
        have hL2 := DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (s := 2) (by norm_num)
        have hc2 : DirichletCharacter.completedLFunction ψ 2 ≠ 0 := by
          intro hz
          have := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ 2 (Or.inr hf1)
          rw [hz, zero_div] at this; exact hL2 this
        have hfe2 := hprim.completedLFunction_one_sub (-1 : ℂ)
        rw [show (1 : ℂ) - (-1 : ℂ) = 2 by ring] at hfe2
        intro hr0; rw [hr0, mul_zero, zero_mul] at hfe2; exact hc2 hfe2
      exact absurd hfe.symm (mul_ne_zero (mul_ne_zero hf_ne hroot_ne) hcomp_inv_ne)
  · rintro ⟨hhalf, hLz⟩
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inr hf1)
    rw [hLz] at h1
    exact (div_eq_zero_iff.mp h1.symm).resolve_right (hg_ne (by linarith))

lemma analyticOrderNatAt_completedLFunction_eq' {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) {ρ : ℂ} (hρ : 0 < ρ.re) :
    analyticOrderNatAt (DirichletCharacter.completedLFunction ψ) ρ =
      analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ := by
  have hf1 : f ≠ 1 := by rintro rfl; exact hψ (Subsingleton.elim ψ 1)
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg_ne : ∀ w : ℂ, 0 < w.re → DirichletCharacter.gammaFactor ψ w ≠ 0 := fun w hw => by
    rcases ψ.even_or_odd with h | h
    · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos hw
    · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hev : DirichletCharacter.completedLFunction ψ =ᶠ[𝓝 ρ]
      fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w := by
    filter_upwards [hopen.mem_nhds hρ] with w hw
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inr hf1)
    exact ((eq_div_iff (hg_ne w hw)).mp h1).symm
  have hanL : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) ρ :=
    (DirichletCharacter.differentiable_LFunction hψ).analyticAt ρ
  have hanG : AnalyticAt ℂ (DirichletCharacter.gammaFactor ψ) ρ := by
    have hdG : DifferentiableOn ℂ (DirichletCharacter.gammaFactor ψ) {w : ℂ | 0 < w.re} := by
      intro w hw
      have hGR : ∀ u : ℂ, 0 < u.re → DifferentiableAt ℂ Gammaℝ u := fun u hu => by
        have hu2 : 0 < (u / 2).re := by rw [div_ofNat_re]; linarith
        have hm : ∀ m : ℕ, u / 2 ≠ -(m : ℂ) := fun m h => by
          have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
        rw [show Gammaℝ = fun v => (Real.pi : ℂ) ^ (-v / 2) * Complex.Gamma (v / 2) from funext Gammaℝ_def]
        exact (((differentiableAt_id.neg).div_const 2).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).mul
          ((Complex.differentiableAt_Gamma (u / 2) hm).comp u (differentiableAt_id.div_const 2))
      rcases ψ.even_or_odd with h | h
      · rw [show DirichletCharacter.gammaFactor ψ = Gammaℝ from funext h.gammaFactor_def]
        exact (hGR w hw).differentiableWithinAt
      · rw [show DirichletCharacter.gammaFactor ψ = fun u => Gammaℝ (u + 1) from funext h.gammaFactor_def]
        exact ((hGR (w + 1) (by simp; linarith [Set.mem_ofPred.mp hw])).comp w (differentiableAt_id.add_const 1)).differentiableWithinAt
    exact (hdG.analyticOnNhd hopen) ρ hρ
  have hord := analyticOrderAt_mul hanL hanG
  have hordG : analyticOrderAt (DirichletCharacter.gammaFactor ψ) ρ = 0 :=
    hanG.analyticOrderAt_eq_zero.mpr (hg_ne ρ hρ)
  rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr hev]
  change (analyticOrderAt (DirichletCharacter.LFunction ψ * DirichletCharacter.gammaFactor ψ) ρ).toNat = _
  rw [hord, hordG, add_zero]

private lemma LFunction_inv_eq_conj' {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction ψ⁻¹ s = starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ s)) := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hg_diff : Differentiable ℂ (fun w : ℂ => starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ w))) := by
    intro w
    have hd := (DirichletCharacter.differentiable_LFunction hψ (starRingEnd ℂ w)).hasDerivAt
    simpa [Function.comp_def] using (hd.conj_conj).differentiableAt
  have han1 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ⁻¹) Set.univ :=
    (DirichletCharacter.differentiable_LFunction hψinv).differentiableOn.analyticOnNhd isOpen_univ
  have han2 : AnalyticOnNhd ℂ (fun w : ℂ => starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ w))) Set.univ :=
    hg_diff.differentiableOn.analyticOnNhd isOpen_univ
  have heq_right : ∀ w : ℂ, 1 < w.re →
      DirichletCharacter.LFunction ψ⁻¹ w = starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ w)) := by
    intro w hw
    have hw' : 1 < (starRingEnd ℂ w).re := by simpa using hw
    rw [DirichletCharacter.LFunction_eq_LSeries ψ⁻¹ hw, DirichletCharacter.LFunction_eq_LSeries ψ hw']
    unfold LSeries
    rw [Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, map_div₀]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hcpow : (starRingEnd ℂ) ((n : ℂ) ^ (starRingEnd ℂ w)) = (n : ℂ) ^ w := by
        rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          ← Complex.exp_conj, map_mul, Complex.conj_conj, ← Complex.ofReal_log hn_pos.le, Complex.conj_ofReal]
      rw [hcpow]
      congr 1
      by_cases hu : IsUnit (n : ZMod f)
      · have hnorm : ‖ψ (n : ZMod f)‖ = 1 := by
          have := ψ.norm_le_one (n : ZMod f)
          have hinv := (ψ⁻¹).norm_le_one (n : ZMod f)
          have hmul : ψ (n : ZMod f) * ψ⁻¹ (n : ZMod f) = 1 := by
            rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
          have hn1 : ‖ψ (n : ZMod f)‖ * ‖ψ⁻¹ (n : ZMod f)‖ = 1 := by
            rw [← norm_mul, hmul, norm_one]
          nlinarith [norm_nonneg (ψ (n : ZMod f)), norm_nonneg (ψ⁻¹ (n : ZMod f))]
        have hmul1 : ψ (n : ZMod f) * starRingEnd ℂ (ψ (n : ZMod f)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
        have hmul2 : ψ (n : ZMod f) * ψ⁻¹ (n : ZMod f) = 1 := by
          rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
        have hne : ψ (n : ZMod f) ≠ 0 := by intro h; rw [h, zero_mul] at hmul2; exact zero_ne_one hmul2
        exact mul_left_cancel₀ hne (hmul2.trans hmul1.symm)
      · rw [MulChar.map_nonunit ψ hu, MulChar.map_nonunit ψ⁻¹ hu, (starRingEnd ℂ).map_zero]
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ),
      DirichletCharacter.LFunction ψ⁻¹ w = starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ w)) := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by simp
    exact ((eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hmem)).mono fun w hw => heq_right w hw).frequently
  exact han1.eqOn_of_preconnected_of_frequently_eq han2 isPreconnected_univ (Set.mem_univ (2 : ℂ)) hfreq (Set.mem_univ s)

private lemma deriv_LFunction_inv_eq_conj' {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) (s : ℂ) :
    deriv (DirichletCharacter.LFunction ψ⁻¹) s =
      starRingEnd ℂ (deriv (DirichletCharacter.LFunction ψ) (starRingEnd ℂ s)) := by
  have hd : HasDerivAt (fun w : ℂ => starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ w)))
      (starRingEnd ℂ (deriv (DirichletCharacter.LFunction ψ) (starRingEnd ℂ s))) s := by
    simpa [Function.comp_def] using
      (DirichletCharacter.differentiable_LFunction hψ (starRingEnd ℂ s)).hasDerivAt.conj_conj
  have hfun : (fun w : ℂ => starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ w))) =
      DirichletCharacter.LFunction ψ⁻¹ := funext fun w => (LFunction_inv_eq_conj' ψ hψ w).symm
  rw [hfun] at hd
  exact hd.deriv

lemma log_one_add_le_sqrt' {u : ℝ} (hu : 0 ≤ u) : Real.log (1 + u) ≤ Real.sqrt u := by
  have hmono : MonotoneOn (fun x : ℝ => x - Real.log (1 + x ^ 2)) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 1 - 2 * x / (1 + x ^ 2))
      (convex_Ici 0) ?_ ?_ ?_
    · intro x _
      exact (continuousAt_id.sub ((Real.continuousAt_log (by dsimp only [Pi.add_apply, Pi.pow_apply, id_eq]; positivity)).comp
        (continuousAt_const.add (continuousAt_id.pow 2)))).continuousWithinAt
    · intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x)
      exact ((hasDerivAt_id x).fun_sub (h1.log (by positivity))).hasDerivWithinAt
    · intro x _
      have hpos : 0 < 1 + x ^ 2 := by positivity
      rw [sub_nonneg, div_le_one hpos]
      nlinarith [sq_nonneg (x - 1)]
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Real.sqrt_nonneg u)) (Real.sqrt_nonneg u)
  dsimp only at h
  rw [Real.sq_sqrt hu] at h
  norm_num at h
  linarith

lemma grh_poisson_good_height
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hLine_ψ : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2)
    {β : ℝ} (hβ : 8 ≤ β) {M : ℕ} (hM : 4 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (x η : ℝ), 1 / 2 - β ≤ x → x ≤ 1 / 2 + β → (η = T' ∨ η = -T') →
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (η : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (η : ℂ) * I) /
            DirichletCharacter.completedLFunction ψ ((x : ℂ) + (η : ℂ) * I)‖ ≤
          Real.log (f : ℝ) + dirichletLogDeriv (3 / 2) + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  set D0 : ℝ := dirichletLogDeriv (3 / 2)
  have hD0_nn : 0 ≤ D0 := tsum_nonneg fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ M)
  obtain ⟨T', hT1, hT2, hTψ⟩ := exists_good_shift_height_LFunction ψ hψ hLine_ψ hM2
  refine ⟨T', hT1, hT2, fun x η hx1 hx2 hη => ?_⟩
  have hright_bound : ∀ (χ : DirichletCharacter ℂ f), χ ≠ 1 →
      ∀ (η' : ℝ), (η' = T' ∨ η' = -T') →
      (∀ u : ℝ, 1 / 2 ≤ u → u ≤ 3 / 2 →
        DirichletCharacter.LFunction χ ((u : ℂ) + (η' : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((u : ℂ) + (η' : ℂ) * I) /
          DirichletCharacter.LFunction χ ((u : ℂ) + (η' : ℂ) * I)‖ ≤
          3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2) →
      ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 1 / 2 + β →
        DirichletCharacter.completedLFunction χ ((u : ℂ) + (η' : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.completedLFunction χ) ((u : ℂ) + (η' : ℂ) * I) /
            DirichletCharacter.completedLFunction χ ((u : ℂ) + (η' : ℂ) * I)‖ ≤
          D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 := by
    intro χ hχ η' hη' hχ_mid u hu1 hu2
    set s : ℂ := (u : ℂ) + (η' : ℂ) * I
    have hs_re : s.re = u := by
      simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
    have hs_im : s.im = η' := by
      simp only [s, add_im, ofReal_im, ofReal_re, mul_im, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
    have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    have hL_ne_and_bd : DirichletCharacter.LFunction χ s ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
          D0 + 3000 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 := by
      by_cases hu32 : u ≤ 3 / 2
      · obtain ⟨hne, hbd⟩ := hχ_mid u hu1 hu32
        refine ⟨hne, ?_⟩
        have h680 : Real.log (680 * ((M : ℝ) + 3)) ≤ 15 + (M : ℝ) + β := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hp : (680 : ℝ) ≤ Real.exp 10 := by
            have hpow : (680 : ℝ) ≤ (Real.exp 1) ^ (10 : ℕ) :=
              le_trans (by norm_num : (680 : ℝ) ≤ 2 ^ 10) (pow_le_pow_left₀ (by norm_num) h2e 10)
            rwa [← Real.exp_nat_mul, show (10 : ℕ) * (1 : ℝ) = 10 by norm_num] at hpow
          have hl680 : Real.log 680 ≤ 10 := (Real.log_le_iff_le_exp (by norm_num)).mpr hp
          rw [Real.log_mul (by norm_num) (by positivity)]
          have hlM : Real.log ((M : ℝ) + 3) ≤ (M : ℝ) + 2 := by
            linarith [Real.log_le_sub_one_of_pos (show 0 < (M : ℝ) + 3 by positivity)]
          linarith [hl680, hlM, hβ]
        have hl680_nn : 0 ≤ Real.log (680 * ((M : ℝ) + 3)) :=
          Real.log_nonneg (by linarith [hM2])
        have hsq : (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 ≤
            (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 :=
          pow_le_pow_left₀ (by linarith [hlogf_nn, hl680_nn]) (by linarith [h680]) 2
        linarith [hbd, hsq, hD0_nn]
      · push Not at hu32
        have hne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (s := s)
          (by linarith [hs_re, hu32])
        have hbd := (norm_logDeriv_LFunction_le_dirichletLogDeriv χ (by linarith [hu32] : 1 < u) (y := η')).trans
          (dirichletLogDeriv_antitone hu32.le)
        refine ⟨hne, ?_⟩
        have hnn : (0 : ℝ) ≤ 3000 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 := by positivity
        linarith [hbd, hnn]
    have hcomp_ne : DirichletCharacter.completedLFunction χ s ≠ 0 := by
      intro hc0
      have hf1 : f ≠ 1 := by rintro rfl; exact hχ (Subsingleton.elim χ 1)
      have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hf1)
      rw [hc0, zero_div] at h1
      exact hL_ne_and_bd.1 h1
    refine ⟨hcomp_ne, ?_⟩
    rw [completedLFunction_logDeriv_eq_right'_ms χ hχ (by linarith [hs_re, hu1]) hL_ne_and_bd.1]
    have htri := norm_add_le
      (deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)
      (deriv (DirichletCharacter.gammaFactor χ) s / DirichletCharacter.gammaFactor χ s)
    have hη'_le : |η'| ≤ (M : ℝ) + 1 := by
      rcases hη' with rfl | rfl
      · rw [abs_of_pos (by linarith [hT1, hM2])]; exact hT2
      · rw [abs_neg, abs_of_pos (by linarith [hT1, hM2])]; exact hT2
    have hG_bd : ‖deriv (DirichletCharacter.gammaFactor χ) s / DirichletCharacter.gammaFactor χ s‖ ≤
        10 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 := by
      have hG1 : ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 3 / 2 + β → |w.im| ≤ (M : ℝ) + 1 →
          ‖deriv Gammaℝ w / Gammaℝ w‖ ≤ 10 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 := by
        intro w hw1 hw2 hwim
        rw [logDeriv_Gammaℝ_eq (by linarith [hw1])]
        have hdig := norm_digamma_le_of_quarter_le_re (z := w / 2)
          (by rw [div_ofNat_re]; linarith [hw1])
        have hw_norm : ‖w / 2 - 1‖ ≤ (3 / 2 + β + (M : ℝ) + 1) / 2 + 1 := by
          have h1 := norm_sub_le (w / 2) (1 : ℂ)
          rw [norm_one, norm_div, Complex.norm_ofNat] at h1
          have h2 := Complex.norm_le_abs_re_add_abs_im w
          rw [abs_of_pos (by linarith [hw1])] at h2
          linarith [h1, h2, hw2, hwim]
        have hlogpi : ‖-(Real.log Real.pi : ℂ) / 2‖ ≤ 1 := by
          rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_ofNat,
            Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
          have h1 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log Real.pi_pos Real.pi_le_four
          have h2 : Real.log 4 ≤ 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
            norm_num; linarith [Real.log_two_lt_d9]
          linarith [h1, h2]
        have ht := norm_add_le (-(Real.log Real.pi : ℂ) / 2) ((1 / 2 : ℂ) * Complex.digamma (w / 2))
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at ht
        have hsum_ge : 1 ≤ Real.log (f : ℝ) + 15 + (M : ℝ) + β := by linarith [hlogf_nn, hM2, hβ]
        have hlin_bd : ‖-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (w / 2)‖ ≤
            10 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) := by
          linarith [ht, hdig, hw_norm, hlogpi, hlogf_nn, hM2, hβ]
        have hsq_ge : Real.log (f : ℝ) + 15 + (M : ℝ) + β ≤
            (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 := by
          nlinarith [hsum_ge]
        linarith [hlin_bd, hsq_ge]
      rcases χ.even_or_odd with h | h
      · rw [show DirichletCharacter.gammaFactor χ = Gammaℝ from funext h.gammaFactor_def]
        exact hG1 s (by linarith [hs_re, hu1]) (by linarith [hs_re, hu2]) (by rw [hs_im]; exact hη'_le)
      · have hd : deriv (DirichletCharacter.gammaFactor χ) s = deriv Gammaℝ (s + 1) := by
          rw [show DirichletCharacter.gammaFactor χ = fun w => Gammaℝ (w + 1) from funext h.gammaFactor_def,
            deriv_comp_add_const]
        rw [hd, h.gammaFactor_def]
        have hs1_re : (s + 1).re = u + 1 := by simp only [add_re, hs_re, one_re]
        have hs1_im : (s + 1).im = η' := by simp only [add_im, hs_im, one_im, add_zero]
        exact hG1 (s + 1) (by linarith [hs1_re, hu1]) (by linarith [hs1_re, hu2]) (by rw [hs1_im]; exact hη'_le)
    linarith [htri, hL_ne_and_bd.2, hG_bd]
  have hmid_ψ : ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 3 / 2 →
      DirichletCharacter.LFunction ψ ((u : ℂ) + (η : ℂ) * I) ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction ψ) ((u : ℂ) + (η : ℂ) * I) /
        DirichletCharacter.LFunction ψ ((u : ℂ) + (η : ℂ) * I)‖ ≤
        3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := fun u hu1 hu2 =>
    hTψ u η (by linarith [hu1]) hu2 hη
  have hmid_inv : ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 3 / 2 →
      DirichletCharacter.LFunction ψ⁻¹ ((u : ℂ) + ((-η : ℝ) : ℂ) * I) ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction ψ⁻¹) ((u : ℂ) + ((-η : ℝ) : ℂ) * I) /
        DirichletCharacter.LFunction ψ⁻¹ ((u : ℂ) + ((-η : ℝ) : ℂ) * I)‖ ≤
        3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
    intro u hu1 hu2
    have hstar : starRingEnd ℂ ((u : ℂ) + ((-η : ℝ) : ℂ) * I) = (u : ℂ) + (η : ℂ) * I := by
      apply Complex.ext <;> simp
    obtain ⟨hne, hbd⟩ := hTψ u η (by linarith [hu1]) hu2 hη
    rw [LFunction_inv_eq_conj' ψ hψ, deriv_LFunction_inv_eq_conj' ψ hψ, hstar]
    refine ⟨by simpa using hne, ?_⟩
    rw [← map_div₀, Complex.norm_conj]
    exact hbd
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  by_cases hx_half : 1 / 2 ≤ x
  · obtain ⟨hne, hbd⟩ := hright_bound ψ hψ η hη hmid_ψ x hx_half hx2
    exact ⟨hne, by linarith [hbd, hlogf_nn]⟩
  · push Not at hx_half
    have h1x_lo : 1 / 2 ≤ 1 - x := by linarith [hx_half]
    have h1x_hi : 1 - x ≤ 1 / 2 + β := by linarith [hx1]
    have hη_neg : (-η = T' ∨ -η = -T') := by
      rcases hη with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg T')
    have hinv_res := hright_bound ψ⁻¹ hψinv (-η) hη_neg hmid_inv (1 - x) h1x_lo h1x_hi
    have h1eq : (1 : ℂ) - ((x : ℂ) + (η : ℂ) * I) = ((1 - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    have hcomp_ne : DirichletCharacter.completedLFunction ψ ((x : ℂ) + (η : ℂ) * I) ≠ 0 := by
      intro hc0
      have hfe := hprim.completedLFunction_one_sub (1 - ((x : ℂ) + (η : ℂ) * I))
      rw [sub_sub_cancel, hc0, h1eq] at hfe
      have hf_ne : (f : ℂ) ^ ((((1 - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I) - 1 / 2) ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]; exact Or.inl (NeZero.ne f)
      have hroot_ne : DirichletCharacter.rootNumber ψ ≠ 0 := by
        have hL2 := DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (s := 2) (by norm_num)
        have hf1 : f ≠ 1 := by rintro rfl; exact hψ (Subsingleton.elim ψ 1)
        have hc2 : DirichletCharacter.completedLFunction ψ 2 ≠ 0 := by
          intro hz; have := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ 2 (Or.inr hf1)
          rw [hz, zero_div] at this; exact hL2 this
        have hfe2 := hprim.completedLFunction_one_sub (-1 : ℂ)
        rw [show (1 : ℂ) - (-1 : ℂ) = 2 by ring] at hfe2
        intro hr0; rw [hr0, mul_zero, zero_mul] at hfe2; exact hc2 hfe2
      exact absurd hfe.symm (mul_ne_zero (mul_ne_zero hf_ne hroot_ne) hinv_res.1)
    refine ⟨hcomp_ne, ?_⟩
    rw [← norm_neg, completedLFunction_neg_logDeriv_one_sub' ψ hprim hψ hcomp_ne, h1eq]
    have htri := norm_add_le (Real.log (f : ℝ) : ℂ)
      (deriv (DirichletCharacter.completedLFunction ψ⁻¹) (((1 - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ⁻¹ (((1 - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I))
    rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn] at htri
    linarith [htri, hinv_res.2]

lemma grh_poisson_vertical_integrals {A : ℝ} (hA_pos : 0 < A) (y : ℝ) :
    (∀ T' : ℝ, 0 ≤ T' → ∫ t in (-T')..T', (1 : ℝ) / (A ^ 2 + (t - y) ^ 2) ≤ Real.pi / A) ∧
    (∀ T' : ℝ, |y| ≤ T' → ∫ t in (-T')..T', Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2) ≤ 8 / Real.sqrt A) := by
  refine ⟨?_, ?_⟩
  · intro T' _
    have hd : ∀ t ∈ Set.uIcc (-T') T',
        HasDerivAt (fun u : ℝ => Real.arctan ((u - y) / A) / A) ((1 : ℝ) / (A ^ 2 + (t - y) ^ 2)) t := by
      intro t _
      have hlin : HasDerivAt (fun u : ℝ => (u - y) / A) (1 / A) t := by
        simpa using ((hasDerivAt_id t).sub_const y).div_const A
      refine ((hlin.arctan).div_const A).congr_deriv ?_
      field_simp [hA_pos.ne']
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (A ^ 2 + (t - y) ^ 2)) (Set.uIcc (-T') T') := by
      refine continuousOn_const.div (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).pow 2)) ?_
      intro t _; exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hA_pos) (sq_nonneg (t - y))).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    have h1 := (Real.arctan_lt_pi_div_two ((T' - y) / A)).le
    have h2 := (Real.neg_pi_div_two_lt_arctan ((-T' - y) / A)).le
    have hsub : Real.arctan ((T' - y) / A) - Real.arctan ((-T' - y) / A) ≤ Real.pi := by linarith
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hsub hA_pos.le
  · intro T' hT'y
    have hyl : -T' ≤ y := by linarith [neg_abs_le y]
    have hyr : y ≤ T' := (le_abs_self y).trans hT'y
    have hpw : ∀ v : ℝ, 0 ≤ v →
        Real.sqrt v / (A ^ 2 + v ^ 2) ≤ 2 / ((A + v) * Real.sqrt (A + v)) := by
      intro v hv
      have hAv_pos : 0 < A + v := by linarith
      have hden_pos : 0 < (A + v) * Real.sqrt (A + v) := mul_pos hAv_pos (Real.sqrt_pos.mpr hAv_pos)
      rw [div_le_div_iff₀ (by positivity) hden_pos,
        ← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hden_pos.le) (by positivity)]
      rw [mul_pow, Real.sq_sqrt hv, mul_pow, Real.sq_sqrt hAv_pos.le]
      nlinarith [sq_nonneg (2 * A ^ 2 - A * v), sq_nonneg (A - v), sq_nonneg v]
    have hc_l : ContinuousOn (fun t : ℝ => Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2)) (Set.uIcc (-T') y) :=
      ((Real.continuous_sqrt.comp (continuous_abs.comp (continuous_id.sub continuous_const))).div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        fun _ => by dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]; positivity).continuousOn
    have hc_r : ContinuousOn (fun t : ℝ => Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2)) (Set.uIcc y T') :=
      ((Real.continuous_sqrt.comp (continuous_abs.comp (continuous_id.sub continuous_const))).div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        fun _ => by dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]; positivity).continuousOn
    rw [← intervalIntegral.integral_add_adjacent_intervals hc_l.intervalIntegrable hc_r.intervalIntegrable]
    have hR_le : ∫ t in y..T', Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2) ≤ 4 / Real.sqrt A := by
      have hd : ∀ t ∈ Set.uIcc y T',
          HasDerivAt (fun u : ℝ => -(4 / Real.sqrt (A + u - y)))
            (2 / ((A + (t - y)) * Real.sqrt (A + (t - y)))) t := fun t ht => by
        rw [Set.uIcc_of_le hyr] at ht
        have hpos : 0 < A + t - y := by linarith [ht.1]
        have hlin : HasDerivAt (fun u : ℝ => A + u - y) 1 t := by
          simpa using ((hasDerivAt_const t A).add (hasDerivAt_id t)).sub_const y
        have hsq := hlin.sqrt hpos.ne'
        have hd1 := ((hasDerivAt_const t (4 : ℝ)).fun_div hsq (Real.sqrt_pos.mpr hpos).ne').neg
        refine hd1.congr_deriv ?_
        have hsq2 : Real.sqrt (A + t - y) ^ 2 = A + t - y := Real.sq_sqrt hpos.le
        have hrew : A + (t - y) = A + t - y := by ring
        rw [hrew]
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
        rw [hsq2]; ring
      have hcr : ContinuousOn (fun t : ℝ => 2 / ((A + (t - y)) * Real.sqrt (A + (t - y)))) (Set.uIcc y T') := by
        rw [Set.uIcc_of_le hyr]; intro t ht
        have hpos : 0 < A + (t - y) := by linarith [ht.1]
        exact (continuousAt_const.div ((continuousAt_const.add (continuousAt_id.sub continuousAt_const)).mul
          (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (continuousAt_id.sub continuousAt_const))))
          (mul_ne_zero hpos.ne' (Real.sqrt_pos.mpr hpos).ne')).continuousWithinAt
      have hmono := intervalIntegral.integral_mono_on hyr (hc_r.intervalIntegrable (μ := volume))
        (hcr.intervalIntegrable (μ := volume))
        fun t ht => by
          rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - y)]
          exact hpw (t - y) (by linarith [ht.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcr.intervalIntegrable] at hmono
      have hnn : 0 ≤ 4 / Real.sqrt (A + T' - y) := by positivity
      rw [add_sub_cancel_right] at hmono
      linarith
    have hL_le : ∫ t in (-T')..y, Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2) ≤ 4 / Real.sqrt A := by
      have hd : ∀ t ∈ Set.uIcc (-T') y,
          HasDerivAt (fun u : ℝ => 4 / Real.sqrt (A + y - u))
            (2 / ((A + (y - t)) * Real.sqrt (A + (y - t)))) t := fun t ht => by
        rw [Set.uIcc_of_le hyl] at ht
        have hpos : 0 < A + y - t := by linarith [ht.2]
        have hlin : HasDerivAt (fun u : ℝ => A + y - u) (-1) t := by
          simpa using (hasDerivAt_const t (A + y)).fun_sub (hasDerivAt_id t)
        have hsq := hlin.sqrt hpos.ne'
        have hd1 := (hasDerivAt_const t (4 : ℝ)).fun_div hsq (Real.sqrt_pos.mpr hpos).ne'
        refine hd1.congr_deriv ?_
        have hsq2 : Real.sqrt (A + y - t) ^ 2 = A + y - t := Real.sq_sqrt hpos.le
        have hrew : A + (y - t) = A + y - t := by ring
        rw [hrew]
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
        rw [hsq2]; ring
      have hcl : ContinuousOn (fun t : ℝ => 2 / ((A + (y - t)) * Real.sqrt (A + (y - t)))) (Set.uIcc (-T') y) := by
        rw [Set.uIcc_of_le hyl]; intro t ht
        have hpos : 0 < A + (y - t) := by linarith [ht.2]
        exact (continuousAt_const.div ((continuousAt_const.add (continuousAt_const.sub continuousAt_id)).mul
          (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (continuousAt_const.sub continuousAt_id))))
          (mul_ne_zero hpos.ne' (Real.sqrt_pos.mpr hpos).ne')).continuousWithinAt
      have hmono := intervalIntegral.integral_mono_on hyl (hc_l.intervalIntegrable (μ := volume))
        (hcl.intervalIntegrable (μ := volume))
        fun t ht => by
          have habs : |t - y| = y - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
          have hsq : (t - y) ^ 2 = (y - t) ^ 2 := by ring
          rw [habs, hsq]
          exact hpw (y - t) (by linarith [ht.2])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcl.intervalIntegrable] at hmono
      have hnn : 0 ≤ 4 / Real.sqrt (A + y - (-T')) := by positivity
      rw [add_sub_cancel_right] at hmono
      linarith
    calc (∫ x in (-T')..y, Real.sqrt |x - y| / (A ^ 2 + (x - y) ^ 2)) +
          (∫ x in y..T', Real.sqrt |x - y| / (A ^ 2 + (x - y) ^ 2))
        ≤ 4 / Real.sqrt A + 4 / Real.sqrt A := add_le_add hL_le hR_le
      _ = 8 / Real.sqrt A := by ring

end

end BuchstabSwitchingK2.FiniteSlabs
