import Mathlib

theorem Conjectures.Goldbach.AcantZerosumS05 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (S : Finset (Fin n)), ∑ _i ∈ S, (0 : ZMod n) = 0) := by
  intro n _ S
  simp
