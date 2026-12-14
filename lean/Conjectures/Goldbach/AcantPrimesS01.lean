import Mathlib

theorem Conjectures.Goldbach.AcantPrimesS01 : (by
  classical
  exact ∀ p : ℕ, p.Prime → p+p=2*p) := by
  intro p _
  exact (two_mul p).symm
