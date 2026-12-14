import Mathlib

theorem Conjectures.Goldbach.AcantIntsumS05 : (by
  classical
  exact ∀ A B C : Finset ℤ, A ⊆ C → (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2)) ⊆ (((C) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2))) := by
  intro A B C h
  exact Finset.image_subset_image (Finset.product_subset_product h (Finset.Subset.refl _))
