import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Defs

theorem Conjectures.Goldbach.Gs04AdjacentExtension : (by
  classical
  exact
    let C := fun A : Finset ℕ => ∀ t : ℕ, t ≤ (∑ a ∈ A, a) → ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, a) = t
    ∀ A : Finset ℕ, ∀ b : ℕ, C A → b ≤ 1+(∑ x ∈ A, x) → C (insert b A)) := by
  intro C A b hA hb
  by_cases h : b ∈ A
  · rw [Finset.insert_eq_of_mem h]
    exact hA
  intro t ht
  by_cases small : t ≤ ∑ x ∈ A, x
  · obtain ⟨S, hS, hs⟩ := hA t small
    exact ⟨S, fun _ hx => Finset.mem_insert_of_mem (hS hx), hs⟩
  rw [Finset.sum_insert h] at ht
  obtain ⟨S, hS, hs⟩ := hA (t - b) (by omega)
  refine ⟨insert b S, Finset.insert_subset_insert b hS, ?_⟩
  rw [Finset.sum_insert (show b ∉ S from fun hx => h (hS hx)), hs]
  omega
