import Mathlib

theorem Conjectures.Goldbach.AcantZerosumS10 :
    (by
      classical
      exact ∀ (n : ℕ) [NeZero n] (a : Fin n → ZMod n) (S T : Finset (Fin n)), (∑ i ∈ S, a i = 0) → (∑ i ∈ T, a i = 0) → Disjoint S T → ∑ i ∈ S ∪ T, a i = 0) := by
  intro n _ a S T h1 h2 hd
  rw [Finset.sum_union hd, h1, h2, add_zero]
