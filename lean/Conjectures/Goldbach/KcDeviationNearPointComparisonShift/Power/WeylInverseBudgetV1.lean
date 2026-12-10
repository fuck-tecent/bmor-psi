import Mathlib

namespace KcNpcShift

theorem inverse_denominator_budget (T : ℝ) (d D : ℕ)
    (hT : 2 ≤ T) (hd : 1 ≤ d) :
    8 * (d : ℝ) * T ^ (2 + 10 * D) ≤ T ^ (32 * d * (D + 1)) := by
  have hT0 : 0 ≤ T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have h8 : (8 : ℝ) ≤ T ^ 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 3
    norm_num at hh
    exact hh
  have hd2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by
    exact_mod_cast (show d ≤ 2 ^ d from Nat.lt_two_pow_self.le)
  have hdT : (d : ℝ) ≤ T ^ d :=
    hd2.trans (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT d)
  have hcoef : 8 * (d : ℝ) ≤ T ^ (d + 3) := by
    calc
      _ ≤ T ^ 3 * T ^ d := mul_le_mul h8 hdT (Nat.cast_nonneg _) (pow_nonneg hT0 _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ T ^ (d + 3) * T ^ (2 + 10 * D) :=
      mul_le_mul_of_nonneg_right hcoef (pow_nonneg hT0 _)
    _ = T ^ (d + 5 + 10 * D) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := by
      apply pow_le_pow_right₀ hT1
      nlinarith

theorem inverse_error_budget (T : ℝ) (d D : ℕ)
    (hT : 2 ≤ T) (hd : 2 ≤ d) :
    896 * T ^ (4 + 20 * D) ≤ T ^ (32 * d * (D + 1)) := by
  have hT0 : 0 ≤ T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hc : (896 : ℝ) ≤ T ^ 10 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 10
    norm_num at hh
    linarith
  calc
    _ ≤ T ^ 10 * T ^ (4 + 20 * D) :=
      mul_le_mul_of_nonneg_right hc (pow_nonneg hT0 _)
    _ = T ^ (14 + 20 * D) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := by
      apply pow_le_pow_right₀ hT1
      nlinarith

theorem next_parameter_bound (T : ℝ) (D : ℕ) (hT : 2 ≤ T) :
    (8 * T ^ 2) ^ D ≤ T ^ (5 * D) := by
  have hT0 : 0 ≤ T := by linarith
  have h8 : (8 : ℝ) ≤ T ^ 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 3
    norm_num at hh
    exact hh
  calc
    _ ≤ (T ^ 3 * T ^ 2) ^ D := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_right h8 (sq_nonneg T)
    _ = _ := by rw [← pow_add, ← pow_mul]

end KcNpcShift
