import Mathlib

theorem Conjectures.Goldbach.AcantDensityS04 : (by
  classical
  exact ∀ A B : Set ℕ, schnirelmannDensity (A ∩ B) ≤ min (schnirelmannDensity A) (schnirelmannDensity B)) := by
  classical
  intro A B
  exact le_min (schnirelmannDensity_le_of_subset Set.inter_subset_left)
               (schnirelmannDensity_le_of_subset Set.inter_subset_right)
