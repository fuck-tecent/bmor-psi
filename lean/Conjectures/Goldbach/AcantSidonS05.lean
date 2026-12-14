import Mathlib

theorem Conjectures.Goldbach.AcantSidonS05 : (by
  classical
  exact ∀ A : Finset ℤ, (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d]) → ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ b → c ≠ d → a+b=c+d → a=c ∧ b=d ∨ a=d ∧ b=c) := by
  intro A h a ha b hb c hc d hd _ _ e
  have hm := h a ha b hb c hc d hd e
  have hmem : a ∈ (Multiset.ofList [c, d]) := by
    rw [← hm]
    simp
  simp at hmem
  rcases hmem with h1 | h1
  · left
    constructor <;> omega
  · right
    constructor <;> omega
