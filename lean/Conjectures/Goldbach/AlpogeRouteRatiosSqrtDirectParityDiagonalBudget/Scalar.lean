import Mathlib

namespace DirectDiagonalBound
private abbrev base : ℝ := 4000000000000000000

theorem scalar {x v : ℝ} (hx : base ≤ x) (hv : v ≤ 8*x^(1/160:ℝ)) :
    Real.exp 20*(1+Real.log x)^2*v ≤ (1/2^18)*x := by
  let z := x/base
  have hb : 0 < base := by norm_num [base]
  have hz : 1 ≤ z := (le_div_iff₀ hb).2 (by simpa using hx)
  have hz0 : 0 < z := by linarith
  have he : x = base*z := by dsimp only [z,base]; ring
  have hlogbase : Real.log base ≤ 44 := by
    apply (Real.log_le_iff_le_exp hb).2
    calc
      base ≤ (27/10:ℝ)^44 := by norm_num [base]
      _ ≤ (Real.exp 1)^44 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = Real.exp 44 := by norm_num [← Real.exp_nat_mul]
  have hlog : 1+Real.log x ≤ 45*z^(1/4:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz0 (1/4:ℝ))
    rw [Real.log_rpow hz0] at h
    have h1 := Real.one_le_rpow hz (by norm_num : (0:ℝ) ≤ 1/4)
    rw [he,Real.log_mul hb.ne' hz0.ne']
    linarith
  have hx1 : 1 ≤ x := le_trans (by norm_num [base]) hx
  have hlog0 : 0 ≤ 1+Real.log x := by linarith only [Real.log_nonneg hx1]
  have hroot : base^(1/160:ℝ) ≤ 4/3 := by
    rw [one_div,Real.rpow_inv_le_iff_of_pos hb.le (by norm_num) (by norm_num)]
    norm_num [base]
  have hratio : v ≤ (32/3)*z^(1/160:ℝ) := by
    rw [he,Real.mul_rpow hb.le hz0.le] at hv
    linarith only [hv,mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hz0.le (1/160:ℝ))]
  have hexp : Real.exp 20 ≤ 500000000 := by
    calc
      _ = (Real.exp 1)^20 := by norm_num [← Real.exp_nat_mul]
      _ ≤ (272/100:ℝ)^20 := pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ _ := by norm_num
  have hzpow : z^(1/160:ℝ)*(z^(1/4:ℝ))^2 ≤ z := by
    rw [← Real.rpow_mul_natCast hz0.le,← Real.rpow_add hz0]
    exact (Real.rpow_le_rpow_of_exponent_le hz (by norm_num : (1/160:ℝ)+1/4*(2:ℕ) ≤ 1)).trans_eq (Real.rpow_one _)
  calc
    _ ≤ Real.exp 20*(1+Real.log x)^2*((32/3)*z^(1/160:ℝ)) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ 500000000*(45*z^(1/4:ℝ))^2*((32/3)*z^(1/160:ℝ)) := by gcongr
    _ = (500000000*45^2*(32/3))*(z^(1/160:ℝ)*(z^(1/4:ℝ))^2) := by ring
    _ ≤ (500000000*45^2*(32/3))*z := mul_le_mul_of_nonneg_left hzpow (by norm_num)
    _ ≤ _ := by rw [he]; dsimp only [base]; linarith only [hz0]
end DirectDiagonalBound
