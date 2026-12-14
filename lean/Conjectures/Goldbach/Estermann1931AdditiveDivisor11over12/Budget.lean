import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Estermann

set_option maxHeartbeats 700000 in
theorem budget_absorption {x : ℝ} (hx : 1 ≤ x) :
    (x^(3/4 + 1/96 : ℝ) * x^(1/8 : ℝ) + x / x^(1/8 : ℝ)) * (1+Real.log x)^2
       ≤ (2*97^2 : ℝ) * x^(29/32 : ℝ) := by
  have hp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : (1 : ℝ) ≤ x^(1/96 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hlog := Real.log_le_rpow_div hp.le (by norm_num : (0 : ℝ) < 1/96)
  have hpow : 1 + Real.log x ≤ 97 * x^(1/96 : ℝ) := by linarith
  have hsq : (1+Real.log x)^2 ≤ (97*x^(1/96 : ℝ))^2 := by
    have h0 := Real.log_nonneg hx
    gcongr
  have hquo : x / x^(1/8 : ℝ) = x^(7/8 : ℝ) := by
    apply (div_eq_iff (Real.rpow_pos_of_pos hp _).ne').mpr
    rw [← Real.rpow_add hp]
    norm_num
  have hblock : x^(3/4+1/96 : ℝ) * x^(1/8 : ℝ) = x^(85/96 : ℝ) := by
    rw [← Real.rpow_add hp]
    norm_num
  have hsum : x^(3/4+1/96 : ℝ)*x^(1/8 : ℝ) + x/x^(1/8 : ℝ) ≤ 2*x^(85/96 : ℝ) := by
    rw [hblock, hquo]
    have he : (7/8 : ℝ) ≤ 85/96 := by norm_num
    have hh := Real.rpow_le_rpow_of_exponent_le hx he
    linarith only [hh]
  refine (mul_le_mul hsum hsq (sq_nonneg _) (by positivity)).trans_eq ?_
  calc
    _ = (2*97^2) * (x^(85/96 : ℝ) * (x^(1/96 : ℝ))^2) := by ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
      norm_num

end Estermann
