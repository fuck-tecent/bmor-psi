import Mathlib

theorem Conjectures.Goldbach.AcantRuzsaG4 : (by
  classical
  exact ∀ A B : Finset ℤ, (((A ×ˢ B).image (fun x : ℤ × ℤ => x.1-x.2)).card) ≤ A.card*B.card) := by
  intro A B
  simpa using (Finset.card_image_le (s := A ×ˢ B) (f := fun x : ℤ × ℤ => x.1-x.2))
