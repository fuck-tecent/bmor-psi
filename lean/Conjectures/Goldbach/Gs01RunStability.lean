import Mathlib

theorem Conjectures.Goldbach.Gs01RunStability : (by
  classical
  exact
    ∀ A B : Finset ℕ,
      let R := fun A : Finset ℕ => A.filter (fun x => x = 0 ∨ x-1 ∉ A)
      let E := fun A B : Finset ℕ => (A \ B).card + (B \ A).card
      Nat.dist (R A).card (R B).card ≤ E A B) := by
  classical
  intro A B R E
  have bound (S T : Finset ℕ) :
      (R S).card ≤ (R T).card + (S \ T).card + (T \ S).card := by
    have sub : R S ⊆ (R T ∪ (S \ T)) ∪ (T \ S).image Nat.succ := by
      intro x hx
      obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_union, Finset.mem_union]
      by_cases ht : x ∈ T
      · by_cases hr : x = 0 ∨ x - 1 ∉ T
        · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨ht, hr⟩))
        · push Not at hr
          exact Or.inr (Finset.mem_image.mpr
            ⟨x - 1, Finset.mem_sdiff.mpr ⟨hr.2, hp.resolve_left hr.1⟩, by omega⟩)
      · exact Or.inl (Or.inr (Finset.mem_sdiff.mpr ⟨hs, ht⟩))
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le))
  have h := bound A B
  have k := bound B A
  unfold Nat.dist E
  omega
