import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Basic

/-!
# Removing the elementary Mellin pole

We split off the Mellin integral of `1/t` on the interval `(0,1]`.
For the continuation across 1 we use Mathlib's entire `riemannZeta₁`,
which agrees with `(z - 1) * riemannZeta z` off the pole.
-/

noncomputable section
open MeasureTheory Set Complex
namespace CesOsc.MellinDCore

theorem dir_vonMangoldt {z : ℂ} (hz : 1 < z.re) :
    dir (fun n => ArithmeticFunction.vonMangoldt n) z = -logDeriv riemannZeta z := by
  rw [logDeriv_apply, ← neg_div,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz]
  unfold dir LSeries
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn, LSeries.term_def]
  · rw [LSeries.term_of_ne_zero hn]

private theorem reciprocal {z : ℂ} (hz : 1 < z.re) :
    good01 (fun t => 1 / t) z ∧ mell01 (fun t => 1 / t) z = 1 / (z - 1) := by
  have hx : -1 < (z - 1 - 1).re := by simp only [sub_re, one_re]; linarith
  have hn : z - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; simp [h] at hz)
  have h : EqOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * ((1 / t : ℝ) : ℂ))
      (fun t : ℝ => (t : ℂ) ^ (z - 1 - 1)) (Ioc (0 : ℝ) 1) := by
    intro t ht
    dsimp only
    rw [cpow_sub (z - 1) 1 (ofReal_ne_zero.mpr ht.1.ne'), cpow_one,
      ofReal_div, ofReal_one, mul_one_div]
  refine ⟨?_, ?_⟩
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_cpow' hx)).congr_fun h.symm measurableSet_Ioc
  · unfold mell01
    rw [setIntegral_congr_fun measurableSet_Ioc h,
      ← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hx),
      sub_add_cancel, ofReal_one, ofReal_zero, one_cpow, zero_cpow hn, sub_zero]

theorem subtract_reciprocal {z : ℂ} (hz : 1 < z.re) (hP : good01 P z) :
    good01 D z ∧ mell01 D z = mell01 P z - 1 / (z - 1) := by
  obtain ⟨hi, he⟩ := reciprocal hz
  have h : (fun t : ℝ => (t : ℂ) ^ (z - 1) * (D t : ℂ)) =
      (fun t : ℝ => (t : ℂ) ^ (z - 1) * (P t : ℂ)) -
      (fun t : ℝ => (t : ℂ) ^ (z - 1) * ((1 / t : ℝ) : ℂ)) := by
    funext t
    simp only [D, ofReal_sub, mul_sub, Pi.sub_apply]
  constructor
  · unfold good01
    rw [h]
    exact Integrable.sub hP hi
  · rw [← he]
    unfold mell01
    rw [h]
    exact integral_sub hP hi

theorem gamma_analytic {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Gamma z := by
  have h : DifferentiableOn ℂ Gamma {w : ℂ | 0 < w.re} := by
    intro w hw
    refine (differentiableAt_Gamma _ ?_).differentiableWithinAt
    rintro n rfl
    change 0 < (-(n : ℂ)).re at hw
    simp only [neg_re, natCast_re] at hw
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact h.analyticOnNhd (isOpen_lt continuous_const continuous_re) z hz

theorem zeta_reg_eq {z : ℂ} (hz : z ≠ 1) : riemannZeta₁ z = (z - 1) * riemannZeta z := by
  rw [riemannZeta_eq_inv_sub_mul hz, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_mul]

theorem regularized {z : ℂ} (hz : z ≠ 1) (hn : riemannZeta z ≠ 0) :
    -Gamma z * logDeriv riemannZeta₁ z + dslope Gamma 1 z =
      -Gamma z * logDeriv riemannZeta z - 1 / (z - 1) := by
  have hr : riemannZeta₁ z ≠ 0 := by
    rw [zeta_reg_eq hz]
    exact mul_ne_zero (sub_ne_zero.mpr hz) hn
  rw [dslope_of_ne _ hz, slope_def_field, Gamma_one,
    logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz,
    riemannZeta_eq_inv_sub_mul hz]
  field_simp [sub_ne_zero.mpr hz, hr]
  ring

end CesOsc.MellinDCore
