import Mathlib

theorem Conjectures.Goldbach.AcantIntsumG1 : (by
  classical
  exact ∀ A B : Finset ℤ, (((A ×ˢ B).image (fun x : ℤ × ℤ => x.1 + x.2)).card ≤ A.card * B.card)) := by
  intro A B
  exact Finset.card_image_le.trans_eq (Finset.card_product A B)
