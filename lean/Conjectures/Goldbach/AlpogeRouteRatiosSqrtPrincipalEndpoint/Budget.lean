import Mathlib

namespace SqrtPrincipalEndpoint

noncomputable def K (x : ℝ) := 9+(1+Real.log x)^2/(8*Real.pi)

private abbrev B : ℝ := 4000000000000000000

private theorem logB : Real.log B ≤ 44 := by
  apply (Real.log_le_iff_le_exp (by norm_num : 0 < B)).2
  have h : (27/10:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    B ≤ (27/10 : ℝ)^44 := by norm_num [B]
    _ ≤ (Real.exp 1)^44 := pow_le_pow_left₀ (by norm_num) h _
    _ = _ := by norm_num [← Real.exp_nat_mul]

private theorem K_scale {z : ℝ} (hz : 1 ≤ z) : K (B*z) ≤ 90*z^(1/8 : ℝ) := by
  have hz0 : 0 < z := by linarith
  let v := z^(1/16 : ℝ)
  have hv : 1 ≤ v := Real.one_le_rpow hz (by norm_num)
  have hlog : Real.log z ≤ 16*(v-1) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz0 (1/16:ℝ))
    rw [Real.log_rpow hz0] at h
    dsimp [v]
    linarith
  have hb : 0 < B := by norm_num
  have h1 : 1+Real.log (B*z) ≤ 45*v := by rw [Real.log_mul hb.ne' hz0.ne']; linarith [logB]
  have h2 : 0 ≤ 1+Real.log (B*z) := by
    have h := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num : 1 ≤ B) hz)
    linarith
  have hsq := pow_le_pow_left₀ h2 h1 2
  have hpi : 25 ≤ 8*Real.pi := by linarith [Real.pi_gt_d20]
  have hden : 0 < 8*Real.pi := by positivity
  have hv2 : 1 ≤ v^2 := one_le_pow₀ hv
  have hpow : v^2 = z^(1/8 : ℝ) := by
    dsimp [v]
    rw [← Real.rpow_mul_natCast hz0.le]; norm_num
  rw [← hpow]
  unfold K
  have hd : (1+Real.log (B*z))^2/(8*Real.pi) ≤ 81*v^2 := by
    apply (div_le_iff₀ hden).2
    nlinarith only [hsq,mul_le_mul_of_nonneg_right hpi (show 0 ≤ 81*v^2 by positivity)]
  linarith

theorem budget {x : ℝ} (hx : B ≤ x) :
    8*x^(1/160:ℝ)*(256000*K x/Real.sqrt x + 1160000*(K x)^2/x) ≤ 1/8 := by
  let z := x/B
  have hz : 1 ≤ z := (le_div_iff₀ (by norm_num : 0 < B)).2 (by simpa using hx)
  have hz0 : 0 < z := by linarith
  have he : x = B*z := by dsimp [z,B]; ring
  have hb : 0 < B := by norm_num
  have hroot : B^(1/160:ℝ) ≤ 4/3 := by
    rw [one_div,Real.rpow_inv_le_iff_of_pos hb.le (by norm_num) (by norm_num)]
    norm_num [B]
  have hratio : 8*x^(1/160:ℝ) ≤ (32/3)*z^(1/160:ℝ) := by
    rw [he,Real.mul_rpow hb.le hz0.le]
    linarith only [mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hz0.le (1/160:ℝ))]
  have hK : K x ≤ 90*z^(1/8:ℝ) := he ▸ K_scale hz
  have hK0 : 0 ≤ K x := by unfold K; positivity
  have hx0 : 0 < x := hb.trans_le hx
  have hsqrt : Real.sqrt x = 2000000000*z^(1/2:ℝ) := by
    rw [he,Real.sqrt_mul hb.le,Real.sqrt_eq_rpow z]
    norm_num [B]
  have cone : z^(1/160:ℝ)*z^(1/8:ℝ) ≤ z^(1/2:ℝ) := by
    rw [← Real.rpow_add hz0]; exact Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  have ctwo : z^(1/160:ℝ)*(z^(1/8:ℝ))^2 ≤ z := by
    rw [← Real.rpow_mul_natCast hz0.le,← Real.rpow_add hz0]
    exact (Real.rpow_le_rpow_of_exponent_le hz (by norm_num : 1/160+(1/8:ℝ)*(2:ℕ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hc1 : ((32/3)*z^(1/160:ℝ))*(256000*K x/Real.sqrt x) ≤ (32/3)*256000*90/2000000000 := by
    rw [← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos.2 hx0),hsqrt]
    nlinarith only [mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hz0.le (1/160:ℝ)),cone]
  have hc2 : ((32/3)*z^(1/160:ℝ))*(1160000*(K x)^2/x) ≤ (32/3)*1160000*90^2/B := by
    rw [← mul_div_assoc,div_le_iff₀ hx0]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0 hK 2) (Real.rpow_nonneg hz0.le (1/160:ℝ))
    rw [he] at *
    dsimp [B] at *
    nlinarith only [h,ctwo]
  calc
    _ ≤ ((32/3)*z^(1/160:ℝ))*(256000*K x/Real.sqrt x + 1160000*(K x)^2/x) :=
      mul_le_mul_of_nonneg_right hratio (by positivity)
    _ ≤ (32/3)*256000*90/2000000000+(32/3)*1160000*90^2/B := by rw [mul_add]; exact add_le_add hc1 hc2
    _ ≤ _ := by norm_num [B]
end SqrtPrincipalEndpoint
