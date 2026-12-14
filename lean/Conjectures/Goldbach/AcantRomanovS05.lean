import Mathlib

theorem Conjectures.Goldbach.AcantRomanovS05 : (by
  classical
  exact ∀ p k : ℕ, p + 2 ^ (k + 1) = (p + 2 ^ k) + 2 ^ k) := by
  classical
  intro p k
  rw [pow_succ]
  ring
