import Mathlib

theorem Conjectures.Goldbach.R20FnCyclotomicMonic : (by
    classical
    exact ∀ (N : ℕ), 1 ≤ N → (Polynomial.cyclotomic N ℤ).Monic) := by
  intro N _
  exact Polynomial.cyclotomic.monic N ℤ

-- r20 / fn-cyclotomic-degree
