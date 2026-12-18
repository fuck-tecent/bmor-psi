import Mathlib

theorem Conjectures.Goldbach.Gs01DisjointConflicts : (by
  classical
  exact
    ∀ A B X : Finset ℕ, ∀ f : ℕ → ℕ, X ⊆ A → Set.InjOn f (↑X : Set ℕ) → (∀ x ∈ X, f x ∉ A ∧ (x ∈ B → f x ∈ B)) →
      let E := fun A B : Finset ℕ => (A \ B).card + (B \ A).card
      X.card ≤ E A B) := by
  intro A B X f hX hf h
  have h₁ : X \ B ⊆ A \ B := by
    intro x hx
    obtain ⟨hx, hb⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hX hx, hb⟩
  have h₂ : (X ∩ B).card ≤ (B \ A).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      obtain ⟨hx, hb⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_sdiff.mpr ⟨(h x hx).2 hb, (h x hx).1⟩
    · exact hf.mono fun x hx => (Finset.mem_inter.mp hx).1
  exact (Finset.card_sdiff_add_card_inter X B).symm.le.trans
    (Nat.add_le_add (Finset.card_le_card h₁) h₂)
