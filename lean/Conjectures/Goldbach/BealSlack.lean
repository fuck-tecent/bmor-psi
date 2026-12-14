import Mathlib

theorem Conjectures.Goldbach.BealSlack : (by
  classical
  exact
    ∀ σ p : ℝ, σ ≤ 41/42 → 2 ≤ p → 0 < 2440*p/63-2 ∧ 2440*p/63-2 ≤ p*((1-σ)*20000/3-3*20040+60000)-2) := by
  intro σ p hσ hp
  have hc : (2440:ℝ)/63 ≤ (1-σ)*20000/3-3*20040+60000 := by linarith
  have hp0 : (0:ℝ) ≤ p := by linarith
  have hm := mul_le_mul_of_nonneg_left hc hp0
  constructor
  · linarith
  · linarith
