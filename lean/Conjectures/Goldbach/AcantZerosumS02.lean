import Mathlib

theorem Conjectures.Goldbach.AcantZerosumS02 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (a : Fin n → ZMod n) (S : Finset (Fin n)), (∑ i, a i = 0) → (∑ i ∈ S, a i = 0) → ∑ i ∈ Sᶜ, a i = 0) := by
  classical
  intro n _ a S h1 h2
  have h3 : ∑ i ∈ Sᶜ, a i = 0 := by
    have h := Finset.sum_add_sum_compl S a
    rw [h1, h2] at h
    simpa using h
  exact h3
