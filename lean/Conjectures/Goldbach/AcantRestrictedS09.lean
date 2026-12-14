import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedS09 : (by
  classical
  exact ∀ A : Finset ℤ, (A.image (fun a => 2*a)).card = A.card) := by
  intro A
  rw [Finset.card_image_of_injective]
  intro x y h
  exact mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) h
