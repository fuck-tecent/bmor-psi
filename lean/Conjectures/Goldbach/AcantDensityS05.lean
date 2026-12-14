import Mathlib

theorem Conjectures.Goldbach.AcantDensityS05 : (by
  classical
  exact ∀ A B : Set ℕ, max (schnirelmannDensity A) (schnirelmannDensity B) ≤ schnirelmannDensity (A ∪ B)) := by
  classical
  intro A B
  exact max_le (schnirelmannDensity_le_of_subset (Set.subset_union_left))
    (schnirelmannDensity_le_of_subset (Set.subset_union_right))
