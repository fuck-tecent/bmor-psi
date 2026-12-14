import Mathlib

theorem Conjectures.Goldbach.AcantIntsumS08 : (by
  classical
  exact ∀ A B C : Finset ℤ, (((A) ×ˢ (B ∪ C)).image (fun x : ℤ × ℤ => x.1+x.2)) = ((((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2)) ∪ (((A) ×ˢ (C)).image (fun x : ℤ × ℤ => x.1+x.2)))) := by
  intro A B C
  rw [Finset.product_union, Finset.image_union]
