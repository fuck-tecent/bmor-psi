import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Gs05DeletionCost : (by
  classical
  exact
    ∀ A B : Finset ℕ, (A.filter (fun j => j ∈ B ∨ j+30 ∈ B)).card ≤ 2*B.card) := by
  intro A B
  have h : A.filter (fun j => j ∈ B ∨ j+30 ∈ B) ⊆ B ∪ B.image (fun b => b - 30) := by
    intro j hj
    apply Finset.mem_union.mpr
    rcases (Finset.mem_filter.mp hj).2 with hleft | hright
    · exact Or.inl hleft
    · exact Or.inr (Finset.mem_image.mpr ⟨j + 30, hright, Nat.add_sub_cancel j 30⟩)
  rw [Nat.two_mul]
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))
