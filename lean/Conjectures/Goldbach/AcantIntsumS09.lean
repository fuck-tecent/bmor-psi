import Mathlib

theorem Conjectures.Goldbach.AcantIntsumS09 : (by
  classical
  exact ∀ A B : Finset ℤ, ((((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2)) = ∅) ↔ (A = ∅ ∨ B = ∅)) := by
  intro A B
  rw [Finset.image_eq_empty, Finset.product_eq_empty]
