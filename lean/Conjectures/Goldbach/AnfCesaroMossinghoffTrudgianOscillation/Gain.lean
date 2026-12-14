import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.GainPhase

/-!
The phase in the gain can be certified separately from the much less
sensitive rational coefficients. We keep the phase fixed while replacing
the ordinate in those coefficients by a nearby rational approximation.
-/

noncomputable section
namespace CesOsc
namespace GainPhase

private theorem inv_diff {z w : ℂ} (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖) :
    ‖z⁻¹ - w⁻¹‖ ≤ ‖z - w‖ := by
  have h₁ : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  have h₂ : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
  rw [inv_sub_inv h₁ h₂, norm_div, norm_mul, norm_sub_rev w]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hz hw)

private theorem sq_diff {z w : ℂ} (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖) :
    1 / ‖z‖ ^ 2 - 1 / ‖w‖ ^ 2 ≤ 2 * ‖z - w‖ := by
  have hs : ‖z⁻¹‖ + ‖w⁻¹‖ ≤ 2 := by
    rw [norm_inv, norm_inv]
    linarith [inv_le_one_of_one_le₀ hz, inv_le_one_of_one_le₀ hw]
  have hd := (abs_norm_sub_norm_le _ _).trans (inv_diff hz hw)
  rw [one_div, one_div, ← inv_pow, ← inv_pow, ← norm_inv, ← norm_inv, sq_sub_sq]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hd) (by positivity)).trans
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

private theorem product_diff {z w z' w' : ℂ} (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖)
    (hz' : 1 ≤ ‖z'‖) (hw' : 1 ≤ ‖w'‖) :
    ‖(z * z')⁻¹ - (w * w')⁻¹‖ ≤ ‖z - w‖ + ‖z' - w'‖ := by
  rw [mul_inv, mul_inv, show z⁻¹ * z'⁻¹ - w⁻¹ * w'⁻¹ =
    (z⁻¹ - w⁻¹) * z'⁻¹ + w⁻¹ * (z'⁻¹ - w'⁻¹) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_inv]
    exact (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hz')).trans
      (inv_diff hz hw)
  · rw [norm_mul, norm_inv]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hw)).trans
      (inv_diff hz' hw')

theorem sensitivity {x v : ℝ} (hx : 10 ≤ x) (hv : 10 ≤ v) (y : ℝ) :
    value x y - value v y ≤ 4 * |x - v| := by
  have hnorm (a : ℝ) (ha : 10 ≤ a) :
      1 ≤ ‖rho a‖ ∧ 1 ≤ ‖rho a + 1‖ := by
    constructor
    · apply le_trans _ (Complex.abs_im_le_norm _)
      simp only [rho, Complex.add_im, Complex.div_ofNat_im, Complex.one_im,
        Complex.mul_I_im, Complex.ofReal_re, zero_div, zero_add]
      exact (show 1 ≤ a by linarith).trans (le_abs_self _)
    · apply le_trans _ (Complex.abs_im_le_norm _)
      simp only [rho, Complex.add_im, Complex.div_ofNat_im, Complex.one_im,
        Complex.mul_I_im, Complex.ofReal_re, zero_div, zero_add, add_zero]
      exact (show 1 ≤ a by linarith).trans (le_abs_self _)
  obtain ⟨hx₁, hx₂⟩ := hnorm x hx
  obtain ⟨hv₁, hv₂⟩ := hnorm v hv
  have hd : ‖rho x - rho v‖ = |x - v| := by
    rw [rho, rho, add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub, norm_mul]
    rw [Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hs := sq_diff hx₁ hv₁
  rw [hd] at hs
  let w := Complex.exp ((y : ℂ) * Complex.I)
  have hw : ‖w‖ = 1 := by simp [w, Complex.norm_exp]
  have hp : (w / (rho x * (rho x + 1))).re - (w / (rho v * (rho v + 1))).re ≤
      |x - v| + |x - v| := by
    rw [← Complex.sub_re, div_eq_mul_inv, div_eq_mul_inv, ← mul_sub]
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, hw, one_mul]
    simpa only [add_sub_add_right_eq_sub, hd] using product_diff hx₁ hv₁ hx₂ hv₂
  unfold value
  unfold w at hp
  linarith

end GainPhase

theorem gain_lower_near {v t r e x : ℝ} {ℓ : ℤ} (hv : 10 ≤ v) (hx : 10 ≤ x)
    (hxv : |x - v| ≤ 1 / 2 ^ 38)
    (h : |v * t - (2 * (ℓ : ℝ) + 1) * Real.pi - r| ≤ e) :
    gainPoly x r e - 1 / 10 ^ 10 ≤ gain v t := by
  have h₁ := GainPhase.polynomial hx h
  have h₂ := GainPhase.sensitivity hx hv (v * t)
  change _ ≤ GainPhase.value v (v * t)
  linarith

end CesOsc
