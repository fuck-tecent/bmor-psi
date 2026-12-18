import Mathlib

theorem Conjectures.Goldbach.Gs08ResiduePermutation : (by
  classical
  exact
    ∀ p q : ℕ, 0 < p → Nat.Coprime p q → ((Finset.range p).image (fun j => q*j % p)) = Finset.range p) := by
  intro p q hp hcop
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
  · apply le_of_eq
    symm
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have h : Nat.ModEq p (q * a) (q * b) := hab
    exact (h.cancel_left_of_coprime hcop).eq_of_lt_of_lt
      (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
