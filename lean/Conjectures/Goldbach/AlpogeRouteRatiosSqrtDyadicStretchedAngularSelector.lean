import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMellinKernel

open Set Filter MeasureTheory Complex
open scoped ComplexConjugate

/-!
# The normalized triangular transform on a stretched interval

The unit-band calculation below adapts `triangle_sinc` from the Goldbach
project's `AlpogeRouteRatiosSqrtConcentratedMellinKernel.lean` (b564aee400f1),
using its `fejer_integral` and `triangle_integral`. Dilation cancels the
normalizing denominator before the unit-band identity is applied.
-/

open ConcentratedKernel84

private lemma triangle_sinc (r : ℝ) :
    (∫ θ : ℝ in Icc (-1 : ℝ) 1,
      ((1 - |θ| : ℝ) : ℂ) * Complex.exp (2 * (r : ℂ) * I * (θ : ℂ))) =
      (Real.sinc r : ℂ) ^ 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  by_cases hr : r = 0
  · subst r
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      Real.sinc_zero, Complex.ofReal_one, one_pow]
    rw [intervalIntegral.integral_ofReal, triangle_integral, Complex.ofReal_one]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [fejer_integral _ (by exact mul_ne_zero (mul_ne_zero two_ne_zero hr') I_ne_zero)]
  rw [← neg_mul, ← Complex.two_cos, Complex.cos_two_mul_eq_one_sub,
      Real.sinc_of_ne_zero hr, Complex.ofReal_div, Complex.ofReal_sin]
  rw [mul_pow (2 * (r : ℂ)) I, Complex.I_sq]
  field_simp
  ring

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicStretchedAngularSelector : (by
  classical
  exact
    let selector := fun (k : ℕ) (r : ℝ) =>
      Real.sinc (Real.pi*(k : ℝ)*(r-1))^2
    ∀ (k : ℕ) (r : ℝ), 0 < k →
      (∫ θ : ℝ in Set.Icc (-(k : ℝ)) (k : ℝ),
        (((1-|θ|/(k : ℝ))/(k : ℝ) : ℝ) : ℂ)*
          Complex.exp (((2*Real.pi*θ*(r-1) : ℝ) : ℂ)*Complex.I)) =
        (selector k r : ℂ)) := by
  intro selector k r hk
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  let f := fun θ : ℝ => (((1-|θ|/(k : ℝ))/(k : ℝ) : ℝ) : ℂ) *
    Complex.exp (((2*Real.pi*θ*(r-1) : ℝ) : ℂ)*Complex.I)
  have sub := intervalIntegral.smul_integral_comp_mul_left (a := (-1:ℝ)) (b := 1) f (k : ℝ)
  rw [mul_neg_one, mul_one, Complex.real_smul, ← intervalIntegral.integral_const_mul] at sub
  change (∫ θ in Icc (-(k:ℝ)) (k:ℝ), f θ) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), ← sub]
  unfold selector
  rw [Complex.ofReal_pow, ← triangle_sinc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only [f]
  rw [abs_mul, abs_of_pos hp, mul_div_cancel_left₀ _ hp.ne', ← mul_assoc,
    ← Complex.ofReal_mul, mul_div_cancel₀ _ hp.ne']
  push_cast
  ring_nf
