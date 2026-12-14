import Mathlib

theorem Conjectures.Goldbach.AcantDensityG3 : (by
  classical
  exact ∀ A B : Set ℕ, A ⊆ B → schnirelmannDensity A ≤ schnirelmannDensity B) := by
  classical
  intro A B h
  exact schnirelmannDensity_le_of_subset h
