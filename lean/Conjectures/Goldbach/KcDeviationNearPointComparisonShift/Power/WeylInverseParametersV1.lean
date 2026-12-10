import Mathlib

namespace KcNpcShift

def inverseExponent : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else 32 * (n + 1) * (inverseExponent n + 1)

theorem inverseExponent_one : inverseExponent 1 = 1 := by
  rfl

theorem inverseExponent_step (d : ℕ) (hd : 1 ≤ d) :
    inverseExponent (d + 1) = 32 * (d + 1) * (inverseExponent d + 1) := by
  rw [inverseExponent, if_neg (by omega)]

theorem inverseExponent_pos (d : ℕ) : 0 < inverseExponent d := by
  cases d with
  | zero => norm_num [inverseExponent]
  | succ d =>
    rw [inverseExponent]
    split_ifs <;> positivity

theorem small_scale_absorb (T N : ℝ) (d D : ℕ)
    (hT : 2 ≤ T) (hN0 : 0 ≤ N)
    (hN : N ≤ 448 * T ^ (2 + 10 * D)) :
    N ^ d ≤ T ^ (32 * d * (D + 1)) := by
  have hT0 : 0 ≤ T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have h448 : (448 : ℝ) ≤ T ^ 9 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 9
    norm_num at hp
    linarith
  have hbase : N ≤ T ^ (11 + 10 * D) := by
    calc
      N ≤ 448 * T ^ (2 + 10 * D) := hN
      _ ≤ T ^ 9 * T ^ (2 + 10 * D) :=
        mul_le_mul_of_nonneg_right h448 (pow_nonneg hT0 _)
      _ = T ^ (11 + 10 * D) := by
        rw [← pow_add]
        congr 1
        omega
  calc
    N ^ d ≤ (T ^ (11 + 10 * D)) ^ d := pow_le_pow_left₀ hN0 hbase d
    _ = T ^ ((11 + 10 * D) * d) := by rw [pow_mul]
    _ ≤ T ^ (32 * d * (D + 1)) := by
      apply pow_le_pow_right₀ hT1
      nlinarith

theorem small_scale_ratio (T N : ℝ) (d D : ℕ)
    (hT : 2 ≤ T) (hN0 : 0 < N)
    (hN : N ≤ 448 * T ^ (2 + 10 * D)) :
    1 ≤ T ^ (32 * d * (D + 1)) / N ^ d := by
  apply (le_div_iff₀ (pow_pos hN0 d)).mpr
  simpa only [one_mul] using small_scale_absorb T N d D hT hN0.le hN

end KcNpcShift
