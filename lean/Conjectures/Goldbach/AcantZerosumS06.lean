import Mathlib

theorem Conjectures.Goldbach.AcantZerosumS06 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (a : Fin n → ZMod n) (S : Finset (Fin n)), (∑ i ∈ S, a i = 0) → ∑ i ∈ S, -a i = 0) := by
  intro n hn a S hS
  rw [Finset.sum_neg_distrib, hS, neg_zero]
