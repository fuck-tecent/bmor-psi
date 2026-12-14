import Mathlib

theorem Conjectures.Goldbach.BealGap : by
  classical
  exact
    ∀ C R : ℕ, 1 < C → R^12 ≤ C^11 → R^13 < C^12 := by
  intro C R hC h
  have hCpos : 0 < C := by omega
  have hC12 : C^11 < C^12 := Nat.pow_lt_pow_succ hC
  have hRlt : R < C := by
    rcases Nat.eq_zero_or_pos R with h0 | hR
    · omega
    · exact (Nat.pow_lt_pow_iff_left (by norm_num : 12 ≠ 0)).mp (lt_of_le_of_lt h hC12)
  calc R^13 = R^12 * R := by rw [pow_succ]
    _ ≤ C^11 * R := Nat.mul_le_mul_right R h
    _ < C^11 * C := (Nat.mul_lt_mul_left (Nat.pow_pos hCpos)).mpr hRlt
    _ = C^12 := by ring
