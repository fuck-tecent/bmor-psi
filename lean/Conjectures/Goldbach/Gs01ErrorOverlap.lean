import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Gs01ErrorOverlap : (by
  classical
  exact
    ∀ A B : Finset ℕ,
      let E := fun A B : Finset ℕ => (A \ B).card + (B \ A).card
      E A B + 2*(A ∩ B).card = A.card + B.card) := by
  intro A B
  dsimp only
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hB
  omega
