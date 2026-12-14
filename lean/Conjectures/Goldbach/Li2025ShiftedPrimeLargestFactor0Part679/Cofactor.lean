import Mathlib

namespace Li679

theorem large_factor {prime marker factor auxiliary : ℕ}
    (hprime : 256 ≤ prime)
    (haux : (auxiliary : ℝ) ≤ (prime : ℝ) ^ 2)
    (hmarker : (marker : ℝ) ≤ (auxiliary : ℝ) ^ (2 * (1 / 200 : ℝ)))
    (hproduct : 2 * marker * factor = prime - 1) :
    (prime : ℝ) ^ ((679 : ℝ) / 1000) < (factor : ℝ) := by
  have hpos : (0 : ℝ) < prime := by exact_mod_cast (show 0 < prime by omega)
  have hone : (1 : ℝ) ≤ prime := by exact_mod_cast (show 1 ≤ prime by omega)
  have hmark : (marker : ℝ) ≤ (prime : ℝ) ^ (1 / 20 : ℝ) := calc
    (marker : ℝ) ≤ (auxiliary : ℝ) ^ (2 * (1 / 200 : ℝ)) := hmarker
    _ ≤ ((prime : ℝ) ^ 2) ^ (2 * (1 / 200 : ℝ)) :=
      Real.rpow_le_rpow (by positivity) haux (by norm_num)
    _ = (prime : ℝ) ^ (1 / 50 : ℝ) := by
      rw [← Real.rpow_natCast_mul hpos.le]
      norm_num
    _ ≤ (prime : ℝ) ^ (1 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hone (by norm_num)
  have hquarter : (4 : ℝ) ≤ (prime : ℝ) ^ (1 / 4 : ℝ) := calc
    (4 : ℝ) = ((4 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    _ ≤ (prime : ℝ) ^ (1 / 4 : ℝ) := by
      apply Real.rpow_le_rpow (by norm_num) _ (by norm_num)
      norm_num
      exact_mod_cast hprime
  by_contra! hsmall
  have hfactor : (factor : ℝ) ≤ (prime : ℝ) ^ (7 / 10 : ℝ) :=
    hsmall.trans (Real.rpow_le_rpow_of_exponent_le hone (by norm_num))
  have hprod : (marker : ℝ) * (factor : ℝ) ≤ (prime : ℝ) ^ (3 / 4 : ℝ) := calc
    (marker : ℝ) * factor ≤ (prime : ℝ) ^ (1 / 20 : ℝ) * (prime : ℝ) ^ (7 / 10 : ℝ) :=
      mul_le_mul hmark hfactor (by positivity) (by positivity)
    _ = (prime : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hpos]; norm_num
  have hscale : 4 * (prime : ℝ) ^ (3 / 4 : ℝ) ≤ (prime : ℝ) := calc
    4 * (prime : ℝ) ^ (3 / 4 : ℝ) ≤
        (prime : ℝ) ^ (1 / 4 : ℝ) * (prime : ℝ) ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hquarter (by positivity)
    _ = (prime : ℝ) := by rw [← Real.rpow_add hpos]; norm_num
  have hcast := congrArg (fun value : ℕ => (value : ℝ)) hproduct
  push_cast [Nat.cast_sub (by omega : 1 ≤ prime)] at hcast
  have htwo : (2 : ℝ) < prime := by exact_mod_cast (show 2 < prime by omega)
  linarith

end Li679
