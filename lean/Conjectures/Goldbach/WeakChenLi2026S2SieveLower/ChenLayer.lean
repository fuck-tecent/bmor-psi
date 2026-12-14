import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Levels

/-! A rational lower bound on log (l - 1) near l = 1 + e. -/

namespace Wang2

open Finset

private theorem room_of_approx {l z δ rate t : ℝ} {n : ℕ}
    (hlz : 0 < l*z) (ht : |t| < 1) (hle : 2.7182818286 * (1 - t) ≤ l - 1)
    (h : (rate + δ) * (l*z) < 4 * (1 -
      (∑ i ∈ range n, t ^ (i + 1) / ((i:ℝ) + 1)) -
        |t| ^ (n + 1) / (1 - |t|))) :
    rate < 4 * Real.log (l - 1) / (l * z) - δ := by
  have h₁ := (abs_le.mp (Real.abs_log_sub_add_sum_range_le ht n)).1
  have h₂ := sub_pos.mpr (abs_lt.mp ht).2
  have h₃ := Real.log_le_log (mul_pos (Real.exp_pos 1) h₂)
    ((mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le h₂.le).trans hle)
  rw [Real.log_mul (Real.exp_pos _).ne' h₂.ne',Real.log_exp] at h₃
  rw [lt_sub_iff_add_lt,lt_div_iff₀ hlz]
  linarith only [h,h₁,h₃]

noncomputable def chenLayer : Layer where
  Θ := 0.58
  z := 50/309
  δ := 0.0142
  l := 3.58439
  rate := 6.534
  zlo := by norm_num
  zhi := by norm_num
  θlo := by norm_num
  θhi := by norm_num
  δnn := by norm_num
  llo := by norm_num
  lhi := by norm_num
  cut := by norm_num
  pos := by norm_num
  room := by
    apply room_of_approx (t := 0.0492561) (n := 4) <;> norm_num [sum_range_succ]

theorem chen_margin : (6.533916:ℝ) < 99999/100000 * chenLayer.rate := by
  norm_num [chenLayer]

end Wang2
