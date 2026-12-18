import Mathlib

theorem Conjectures.Goldbach.Gs04PrefixGap : (by
  classical
  exact
    let C := fun A : Finset ℕ => ∀ t : ℕ, t ≤ (∑ a ∈ A, a) → ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, a) = t
    ∀ A : Finset ℕ, C A → ∀ r ∈ A, r ≤ 1 + ∑ x ∈ A.filter (fun x => x<r), x) := by
  intro C A hA r hr
  by_contra! h
  have hrA : r ≤ ∑ a ∈ A, a :=
    Finset.single_le_sum (f := fun a : ℕ => a) (fun _ _ => Nat.zero_le _) hr
  obtain ⟨S, hS, he⟩ := hA _ (h.le.trans hrA)
  have hs : S ⊆ A.filter (fun x => x < r) := by
    intro x hx
    have hxS : x ≤ ∑ a ∈ S, a :=
      Finset.single_le_sum (f := fun a : ℕ => a) (fun _ _ => Nat.zero_le _) hx
    exact Finset.mem_filter.mpr ⟨hS hx, hxS.trans_lt (he.trans_lt h)⟩
  have hm := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => a)
    hs (fun _ _ _ => Nat.zero_le _)
  omega
