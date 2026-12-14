import Mathlib

-- sidon-s06
theorem Conjectures.Goldbach.AcantSidonS06 : (by
  classical
  exact ∀ A : Finset ℤ, (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d]) →
    ∀ a b : ℤ, a ∈ A → b ∈ A → 2*a=2*b → a=b) := by
  intro A _ a b _ _ h
  linarith
