import Mathlib

theorem Conjectures.Goldbach.AcantDensityG2 : (by
  classical
  exact ∀ A : Set ℕ, schnirelmannDensity A ≤ 1) := by
  classical
  intro A
  exact schnirelmannDensity_le_one
