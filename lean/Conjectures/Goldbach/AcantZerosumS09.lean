import Mathlib

-- zerosum-s09
theorem Conjectures.Goldbach.AcantZerosumS09 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (a : Fin n → ZMod n) (S T : Finset (Fin n)),
    Disjoint S T → (∑ i ∈ S ∪ T, a i) = (∑ i ∈ S, a i) + (∑ i ∈ T, a i)) := by
  intro n _ a S T hdisj
  rw [Finset.sum_union hdisj]
