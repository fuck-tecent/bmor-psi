import Mathlib

theorem Conjectures.Goldbach.Gs01InsertGain : (by
  classical
  exact
    ∀ A B : Finset ℕ, ∀ x ∉ B,
      let E := fun A B : Finset ℕ => (A \ B).card + (B \ A).card
      E A (insert x B) + (if x ∈ A then 2 else 0) = E A B + 1) := by
  intro A B x hx
  dsimp only
  by_cases h : x ∈ A
  · rw [if_pos h, Finset.sdiff_insert, Finset.insert_sdiff_of_mem B h]
    have hc := Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨h, hx⟩)
    omega
  · rw [if_neg h, Finset.sdiff_insert_of_notMem h B, Finset.insert_sdiff_of_notMem B h,
      Finset.card_insert_of_notMem (show x ∉ B \ A by simp [hx])]
    omega
