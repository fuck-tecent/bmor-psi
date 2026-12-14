import Mathlib

theorem Conjectures.Goldbach.BealTowerStep : (by
  classical
  exact
    ∀ m : ℕ, 27 ≤ m → 3*10^8 + 60*2^m < 2^(m+6)) := by
  intro m hm
  have h : (134217728:ℕ) ≤ 2^m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
  have h2 : (2:ℕ)^(m+6) = 64 * 2^m := by ring
  rw [h2]
  omega
