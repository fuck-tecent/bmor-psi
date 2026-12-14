import Mathlib

theorem Conjectures.Goldbach.BealCeiling : (by
  classical
  exact
    1 + ⌈1/(1/12 : ℝ)⌉₊ = 13) := by
  have h : (1 / (1 / 12 : ℝ)) = ((12 : ℕ) : ℝ) := by norm_num
  rw [h, Nat.ceil_natCast]
