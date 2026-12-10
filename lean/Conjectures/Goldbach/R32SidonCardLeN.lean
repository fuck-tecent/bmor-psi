import Mathlib

theorem Conjectures.Goldbach.R32SidonCardLeN : (by
    classical
    have Sidon : Finset ℕ → Prop := fun A =>
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
        Multiset.ofList [a, b] = Multiset.ofList [c, d]
    exact ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → Sidon A → A.card ≤ N) := by
  dsimp only
  intro N A hA _
  simpa using Finset.card_le_card hA
