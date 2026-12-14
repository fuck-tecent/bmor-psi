import Mathlib

theorem Conjectures.Goldbach.OaiDec12D03BlocksExp : (by
  classical
  exact
    ∀ (n : ℕ) (a : ℝ), n * Real.exp a ≤ Real.exp (a + n)) := by
  intro n a
  rw [Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (by linarith [Real.add_one_le_exp (n:ℝ)] : (n:ℝ) ≤ Real.exp n) (Real.exp_pos a).le
