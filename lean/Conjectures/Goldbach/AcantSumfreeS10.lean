import Mathlib

theorem Conjectures.Goldbach.AcantSumfreeS10 : (by
  classical
  exact ∀ A : Finset ℤ, (∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) → ∀ z ∈ A, z ≠ 0) := by
  intro A hsum z hz hzero
  subst hzero
  exact hsum 0 hz 0 hz (by simpa using hz)
