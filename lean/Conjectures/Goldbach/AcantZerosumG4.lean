import Mathlib

theorem Conjectures.Goldbach.AcantZerosumG4 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (a : Fin n → ZMod n) (t : ZMod n) (S : Finset (Fin n)), t ≠ 0 → (∑ i ∈ S, a i = 0) → ∑ i ∈ S, t*a i = 0) := by
  intro n _ a t S ht h
  rw [← Finset.mul_sum, h, mul_zero]
