import Mathlib

theorem Conjectures.Goldbach.AcantZerosumS04 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n], ∑ _i : Fin n, (1 : ZMod n) = 0) := by
  classical
  aesop
