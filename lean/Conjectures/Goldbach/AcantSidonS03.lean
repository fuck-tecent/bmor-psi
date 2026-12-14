import Mathlib

theorem Conjectures.Goldbach.AcantSidonS03 : (by
  classical
  exact ∀ A B : Finset ℤ, (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d]) → B ⊆ A → (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d])) := by
  intro A B h hB a ha b hb c hc d hd e
  exact h a (hB ha) b (hB hb) c (hB hc) d (hB hd) e
