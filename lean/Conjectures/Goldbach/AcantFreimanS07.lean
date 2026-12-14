import Mathlib

theorem Conjectures.Goldbach.AcantFreimanS07 : (by
  classical
  exact ∀ A B : Finset ℤ, (A ×ˢ B).card = A.card*B.card) := by
  intro A B
  exact Finset.card_product A B
