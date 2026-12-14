import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Core

open Filter
namespace Slim

/-- A fixed logarithmic loss can be paid for by the power saving in the strip width. -/
theorem log_scale (δ : ℝ) (H : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ c : ℝ, (Real.log (N^2)) ^ (-δ) ≤ c →
      0 < c ∧ 2 * (H:ℝ) ≤ c * (N ^ ((16:ℝ)⁻¹)) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop δ (show (0:ℝ) < 1/32 by norm_num)).bound
    (show 0 < (2*(H:ℝ)+1)⁻¹ by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).eventually hlog] with N hn h
  intro c hc
  have hn' : 0 < N := zero_lt_one.trans hn
  have hl : 0 < Real.log (N^2) := Real.log_pos (by nlinarith)
  have hr : (N^2) ^ (1/32:ℝ) = N ^ ((16:ℝ)⁻¹) := by
    rw [← Real.rpow_natCast N 2, ← Real.rpow_mul hn'.le]
    norm_num
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _), hr,
    le_inv_mul_iff₀ (by positivity)] at h
  refine ⟨(Real.rpow_pos_of_pos hl _).trans_le hc, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [Real.rpow_neg hl.le, le_inv_mul_iff₀ (by positivity), mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith : 2*(H:ℝ) ≤ 2*H+1)
    (Real.rpow_nonneg hl.le _)) h

end Slim
