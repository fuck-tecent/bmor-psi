import Mathlib

theorem Conjectures.Goldbach.AcantDensityG4 : (by
  classical
  exact ∀ A B : Set ℕ, 0 ∈ B → schnirelmannDensity A ≤ schnirelmannDensity {x : ℕ | ∃ a ∈ A, ∃ b ∈ B, a+b=x}) := by
  classical
  intro A B hB
  apply schnirelmannDensity_le_of_subset
  intro a ha
  exact ⟨a, ha, 0, hB, add_zero a⟩
