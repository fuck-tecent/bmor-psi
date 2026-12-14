import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.GainTaylor

/-! A lower bound with a certified phase error relative to an odd multiple of π. -/

noncomputable section
namespace CesOsc
namespace GainPhase

/-- Dependence on the ordinate and on the (unreduced) phase, kept separate. -/
def value (x y : ℝ) : ℝ :=
  1 / ‖rho x‖ ^ 2 + (Complex.exp ((y : ℂ) * Complex.I) / (rho x * (rho x + 1))).re

theorem real_form (x y : ℝ) : value x y =
    1 / (x ^ 2 + 1 / 4) + ((3 / 4 - x ^ 2) * Real.cos y + 2 * x * Real.sin y) /
      ((x ^ 2 + 1 / 4) * (x ^ 2 + 9 / 4)) := by
  have h0 : Complex.normSq (rho x) = x ^ 2 + 1 / 4 := by
    simp [Complex.normSq_apply, rho]
    ring
  have h1 : Complex.normSq (rho x + 1) = x ^ 2 + 9 / 4 := by
    simp [Complex.normSq_apply, rho]
    ring
  unfold value
  rw [Complex.sq_norm, h0, Complex.div_re, Complex.normSq_mul, h0, h1, ← add_div]
  congr 2
  simp [Complex.exp_re, Complex.exp_im, rho]
  ring

theorem reduced (x y : ℝ) (ℓ : ℤ) :
    value x y = 1 / (x ^ 2 + 1 / 4) +
      ((x ^ 2 - 3 / 4) * Real.cos (y - (2 * ℓ + 1) * Real.pi) -
        2 * x * Real.sin (y - (2 * ℓ + 1) * Real.pi)) /
      ((x ^ 2 + 1 / 4) * (x ^ 2 + 9 / 4)) := by
  rw [real_form, show y - (2 * ℓ + 1) * Real.pi =
    y - Real.pi - (ℓ : ℝ) * (2 * Real.pi) by ring,
    Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi, Real.cos_sub_pi, Real.sin_sub_pi]
  ring

theorem polynomial {x y r e : ℝ} {ℓ : ℤ} (hx : 10 ≤ x)
    (h : |y - (2 * (ℓ : ℝ) + 1) * Real.pi - r| ≤ e) : gainPoly x r e ≤ value x y := by
  let a := y - (2 * (ℓ : ℝ) + 1) * Real.pi
  have hc : cosLower r - e ≤ Real.cos a := by
    have he := (abs_le.mp ((Real.abs_cos_sub_cos_le a r).trans h)).1
    linarith [GainTaylor.cos_lower r]
  have hs : Real.sin a ≤ sinUpper r + e := by
    have he := (abs_le.mp ((Real.abs_sin_sub_sin_le a r).trans h)).2
    linarith [GainTaylor.sin_upper r]
  rw [gainPoly, reduced x y ℓ]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left hc (by nlinarith))
      (mul_le_mul_of_nonneg_left hs (by linarith))) (by positivity))

end GainPhase

theorem gain_lower {v t r e : ℝ} {ℓ : ℤ} (hv : 10 ≤ v)
    (h : |v * t - (2 * (ℓ : ℝ) + 1) * Real.pi - r| ≤ e) : gainPoly v r e ≤ gain v t :=
  GainPhase.polynomial hv h

end CesOsc
