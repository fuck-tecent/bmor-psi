import Mathlib

theorem Conjectures.Goldbach.Gs01RestrictPartition : (by
  classical
  exact
    ∀ A B W : Finset ℕ,
      let E := fun A B : Finset ℕ => (A \ B).card + (B \ A).card
      E A B = E (A ∩ W) (B ∩ W) + E (A \ W) (B \ W)) := by
  intro A B W
  dsimp only
  have splitCard (X Y : Finset ℕ) :
      (X \ Y).card = ((X ∩ W) \ (Y ∩ W)).card + ((X \ W) \ (Y \ W)).card := by
    have hi : (X ∩ W) \ (Y ∩ W) = (X \ Y) ∩ W := by
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have ho : (X \ W) \ (Y \ W) = (X \ Y) \ W := by
      ext n
      simp only [Finset.mem_sdiff]
      tauto
    rw [hi, ho, Finset.card_inter_add_card_sdiff]
  rw [splitCard A B, splitCard B A]
  omega
