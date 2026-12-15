import Mathlib

theorem Conjectures.Goldbach.AlpiecePerturbationBound : (by
  classical
  exact
    ∀ {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400), (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5) := by
  intro η h0 h1
  have hb : (1 + η) ^ 2 ≤ (1 + 1 / 400 : ℝ) ^ 2 := by gcongr
  calc
    _ ≤ (1 + 1 / 400 : ℝ) ^ 2 * (3 / 8 + 3 * (1 / 400)) := by gcongr
    _ ≤ _ := by norm_num
