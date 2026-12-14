import Mathlib

theorem Conjectures.Goldbach.AcantSumfreeG1 : (by
  classical
  exact ∀ A B : Finset ℤ, (∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) → B ⊆ A → (∀ x ∈ B, ∀ y ∈ B, x+y ∉ B)) := by
  classical
  aesop
