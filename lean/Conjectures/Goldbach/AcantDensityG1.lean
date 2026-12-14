import Mathlib.Combinatorics.Schnirelmann

theorem Conjectures.Goldbach.AcantDensityG1 : (by
  classical
  exact ∀ A : Set ℕ, 0 ≤ schnirelmannDensity A) := by
  classical
  intro A
  exact schnirelmannDensity_nonneg
