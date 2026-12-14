import Mathlib

theorem Conjectures.Goldbach.AcantZerosumS08 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (a : Fin n → ZMod n) (S : Finset (Fin n)), (∑ i ∈ S, a i = 0) → (∀ T : Finset (Fin n), T ⊂ S → T.Nonempty → ∑ i ∈ T, a i ≠ 0) → S.Nonempty → ∀ T : Finset (Fin n), T ⊂ S → T.Nonempty → ∑ i ∈ T, a i ≠ 0) := by
  intro n inst a S hsum hminimal hS
  exact hminimal
