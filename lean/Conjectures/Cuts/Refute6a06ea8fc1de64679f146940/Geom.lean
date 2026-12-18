import Conjectures.Cuts.Refute6a06ea8fc1de64679f146940.Base
namespace GU
noncomputable section
private theorem chord_bound (t : ℝ) (ht : |t| ≤ 1 / 2) :
    4 * |t| ≤ ‖Complex.exp (Complex.I * ((2*Real.pi*t:ℝ):ℂ)) - 1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2), show 2*Real.pi*t/2 = Real.pi*t by ring]
  have hπ := Real.pi_pos
  have h := Real.mul_abs_le_abs_sin (x := Real.pi*t)
    (by rw [abs_mul,abs_of_pos hπ]; nlinarith)
  rw [abs_mul,abs_of_pos hπ] at h
  have e : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
  rw [e] at h
  linarith

theorem geom (x : ℝ) (a b : ℕ) (r : ℝ) (hr : 0 < r)
    (hx : ∀ k : ℤ, r ≤ |x-k|) :
    ‖∑ j ∈ Finset.Ico a b, e (x * (j : ℝ))‖ ≤ 1/r := by
  by_cases hab : a ≤ b
  · have hshift : Complex.exp (Complex.I * ((2*Real.pi*(x-round x):ℝ):ℂ)) = e x := by
      unfold e
      push_cast
      rw [show Complex.I * (2 * (Real.pi:ℂ) * ((x:ℂ) - ↑(round x))) =
          2 * (Real.pi:ℂ) * Complex.I * (x:ℂ) - ↑(round x) * (2 * (Real.pi:ℂ) * Complex.I) by ring,
        Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    have hz := chord_bound (x-round x) (abs_sub_round x)
    rw [hshift] at hz
    have hl : 4*r ≤ ‖e x - 1‖ := by linarith [hx (round x)]
    have he : ‖e x‖ = 1 := by simp [e, Complex.norm_exp]
    have hp (j : ℕ) : e (x*(j:ℝ)) = e x ^ j := by
      unfold e
      rw [← Complex.exp_nat_mul]
      push_cast
      congr 1
      ring
    simp_rw [hp]
    have h := norm_sub_le (e x ^ b) (e x ^ a)
    rw [← geom_sum_Ico_mul (e x) hab, norm_mul, norm_pow, norm_pow, he, one_pow,one_pow] at h
    apply (le_div_iff₀ hr).mpr
    have hn := mul_le_mul_of_nonneg_left hl (norm_nonneg (∑ j ∈ Finset.Ico a b, e x ^ j))
    linarith
  · rw [Finset.Ico_eq_empty_of_le (by omega : b ≤ a),Finset.sum_empty,norm_zero]
    positivity

end
end GU
