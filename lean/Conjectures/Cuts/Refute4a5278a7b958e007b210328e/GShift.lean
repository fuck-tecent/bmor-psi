import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Basic

open Real
noncomputable section
namespace Shift18

theorem halfwin_lip (x y : ℝ) : |halfwin x-halfwin y| ≤ |x-y|/2 := by
  have h₁ : |min (|x|/a) 1-min (|y|/a) 1| ≤ |x-y|/a := by
    have h := (LipschitzWith.id.const_min (1:ℝ)).dist_le_mul (|x| / a) (|y| / a)
    simp only [id_eq, NNReal.coe_one, one_mul, Real.dist_eq, ←sub_div,
      abs_div,abs_of_pos a_pos] at h
    simpa only [min_comm (1:ℝ)] using h.trans (div_le_div_of_nonneg_right (abs_abs_sub_abs_le x y) a_pos.le)
  have h₂ : Real.pi*(|x-y|/a) ≤ |x-y| := by
    rw [←mul_div_assoc,div_le_iff₀ a_pos]
    nlinarith [abs_nonneg (x-y),Real.pi_lt_four,a_bounds.1]
  unfold halfwin
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [←sub_div,← mul_sub, abs_div,abs_mul, abs_of_pos pi_pos, abs_of_pos (by norm_num: (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left h₁ pi_pos.le).trans h₂)
    (by norm_num)

theorem g_lip (x y : ℝ) : |g x-g y| ≤ |x-y| := by
  have hx : |halfwin x| ≤ 1 := Real.abs_cos_le_one _
  have hy : |halfwin y| ≤ 1 := Real.abs_cos_le_one _
  rw [g_half,g_half,sq_sub_sq,abs_mul]
  nlinarith [mul_le_mul ((abs_add_le _ _).trans (add_le_add hx hy)) (halfwin_lip x y)
    (abs_nonneg _) (by norm_num : (0:ℝ)≤1+1)]

end Shift18
