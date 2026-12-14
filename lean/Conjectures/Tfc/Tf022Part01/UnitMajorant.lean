import Conjectures.Tfc.Tf022Part01.PowerWeights
open TfcTf000 MeasureTheory Set
namespace HardCap
theorem inner_nonneg {N : ℕ} (d R : ℝ) (x : Space N) : 0 ≤ innerWeight d R x :=
  Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg y) _) _
theorem outer_nonneg {N : ℕ} (d : ℝ) (x : Space N) : 0 ≤ outerWeight d x :=
  Set.indicator_nonneg (fun y (hy : 1 ≤ y) => Real.rpow_nonneg (by linarith) _) _
theorem unit_power_majorant {N : ℕ} {e : Space N} (he : ‖e‖=1) {k d : ℝ}
    (hk : 0 < k) (hd : 0 < d) (y : Space N) :
    ‖e-y‖^(-k)*‖y‖^(-d) ≤ (1/2:ℝ)^(-k)*innerWeight d (1/2) y+
      (1/2:ℝ)^(-d)*innerWeight k 3 (e-y)+(1/2:ℝ)^(-k)*outerWeight (k+d) y := by
  let A := (1/2:ℝ)^(-k)
  let B := (1/2:ℝ)^(-d)
  have ha : 0 ≤ A := by positivity
  have hb : 0 ≤ B := by positivity
  have hn₁ := mul_nonneg ha (inner_nonneg d (1/2) y)
  have hn₂ := mul_nonneg hb (inner_nonneg k 3 (e-y))
  have hn₃ := mul_nonneg ha (outer_nonneg (k+d) y)
  change _ ≤ A*_+B*_+A*_
  have hh : 1 ≤ ‖e-y‖+‖y‖ := by simpa [he] using norm_add_le (e-y) y
  have hh' : ‖y‖ ≤ 1+‖e-y‖ := by simpa [he] using norm_sub_le e (e-y)
  by_cases hsmall : ‖y‖ < 1/2
  · have hdist : (1/2:ℝ) ≤ ‖e-y‖ := by linarith
    have hn := Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (1/2:ℝ)) hdist (by linarith : -k ≤ 0)
    have hm : y∈Metric.ball 0 (1/2:ℝ) := by simpa using hsmall
    have hweight : innerWeight d (1/2) y=‖y‖^(-d) := indicator_of_mem hm _
    have hh₁ := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (norm_nonneg y) (-d))
    change _ ≤ A*_ at hh₁
    rw [hweight]
    linarith
  · by_cases hclose : ‖e-y‖ < 3
    · have hn := Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (1/2:ℝ)) (le_of_not_gt hsmall) (by linarith : -d ≤ 0)
      have hm : e-y∈Metric.ball 0 (3:ℝ) := by simpa using hclose
      have hweight : innerWeight k 3 (e-y)=‖e-y‖^(-k) := indicator_of_mem hm _
      have hh₂ := mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg (norm_nonneg (e-y)) (-k))
      change _ ≤ _*B at hh₂
      rw [hweight]
      rw [mul_comm _ B] at hh₂
      linarith
    · have hh₃ : ‖e-y‖ ≤ 1+‖y‖ := by simpa [he] using norm_sub_le e y
      have hy : 1 ≤ ‖y‖ := by linarith
      have hy0 : 0 < ‖y‖ := by linarith
      have hs : (1/2:ℝ)*‖y‖ ≤ ‖e-y‖ := by linarith
      have hn := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1/2:ℝ)*‖y‖) hs (by linarith : -k ≤ 0)
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at hn
      have eqw : outerWeight (k+d) y=‖y‖^(-(k+d)) := indicator_of_mem hy _
      have hh₄ := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (norm_nonneg y) (-d))
      change _ ≤ A*_*_ at hh₄
      rw [mul_assoc,← Real.rpow_add hy0,← neg_add,← eqw] at hh₄
      linarith
end HardCap
