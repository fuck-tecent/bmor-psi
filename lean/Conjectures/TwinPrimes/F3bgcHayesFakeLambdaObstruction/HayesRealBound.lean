import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace HayesReal

theorem sqrt_pow_three (n : ℕ) :
    Real.sqrt ((3 : ℝ) ^ n) = (3 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  ring

theorem sqrt_div_pow_three (n : ℕ) :
    Real.sqrt ((3 : ℝ) ^ n) / (3 : ℝ) ^ n = (3 : ℝ) ^ (-(n : ℝ) / 2) := by
  rw [sqrt_pow_three, ← Real.rpow_natCast, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 3)]
  congr 1
  ring

theorem normalize_error (n : ℕ) (A t C : ℝ)
    (h : |A - (3 : ℝ) ^ n * t| ≤ C * (n : ℝ) * Real.sqrt ((3 : ℝ) ^ n)) :
    |A / (3 : ℝ) ^ n - t| ≤ C * (n : ℝ) * (3 : ℝ) ^ (-(n : ℝ) / 2) := by
  have hp : 0 < (3 : ℝ) ^ n := pow_pos (by norm_num) _
  have he : A / (3 : ℝ) ^ n - t = (A - (3 : ℝ) ^ n * t) / (3 : ℝ) ^ n := by
    field_simp
  rw [he, abs_div, abs_of_pos hp]
  calc
    |A - (3 : ℝ) ^ n * t| / (3 : ℝ) ^ n ≤
        (C * (n : ℝ) * Real.sqrt ((3 : ℝ) ^ n)) / (3 : ℝ) ^ n :=
      div_le_div_of_nonneg_right h hp.le
    _ = C * (n : ℝ) * (3 : ℝ) ^ (-(n : ℝ) / 2) := by
      rw [mul_div_assoc, sqrt_div_pow_three]

theorem absorb_degree (n d : ℕ) (hd : d ≤ n / 2) :
    3 * (d : ℝ) * (Real.sqrt ((3 : ℝ) ^ n) + 1) ≤
      3 * (n : ℝ) * Real.sqrt ((3 : ℝ) ^ n) := by
  have hdn : 2 * (d : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 2 * d ≤ n by omega)
  have hs : 1 ≤ Real.sqrt ((3 : ℝ) ^ n) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    simpa using (one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 3 by norm_num))
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  nlinarith

theorem normalize_three_error (n d : ℕ) (hd : d ≤ n / 2) (A t : ℝ)
    (h : |A - (3 : ℝ) ^ n * t| ≤
      3 * (d : ℝ) * Real.sqrt ((3 : ℝ) ^ n) + 3 * (d : ℝ)) :
    |A / (3 : ℝ) ^ n - t| ≤ 3 * (n : ℝ) * (3 : ℝ) ^ (-(n : ℝ) / 2) := by
  apply normalize_error
  calc
    _ ≤ 3 * (d : ℝ) * Real.sqrt ((3 : ℝ) ^ n) + 3 * (d : ℝ) := h
    _ = 3 * (d : ℝ) * (Real.sqrt ((3 : ℝ) ^ n) + 1) := by ring
    _ ≤ _ := absorb_degree n d hd

end HayesReal
