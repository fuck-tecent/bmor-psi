import Mathlib

theorem Conjectures.Goldbach.AcantRomanovS04 : (by
  classical
  exact ∀ n p k : ℕ, n = p + 2 ^ k → p = n - 2 ^ k) := by
  classical
  intro n p k h
  omega
