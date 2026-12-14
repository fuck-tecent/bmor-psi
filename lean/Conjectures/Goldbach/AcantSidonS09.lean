import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Basic

theorem Conjectures.Goldbach.AcantSidonS09 : (by
  classical
  exact ∀ A : Finset ℤ, A.card ≤ 1 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d])) := by
  intro A hcard a ha b hb c hc d hd _hsum
  have hab : a = b := Finset.card_le_one.mp hcard a ha b hb
  have hac : a = c := Finset.card_le_one.mp hcard a ha c hc
  have had : a = d := Finset.card_le_one.mp hcard a ha d hd
  rw [hab.symm, hac.symm, had.symm]
