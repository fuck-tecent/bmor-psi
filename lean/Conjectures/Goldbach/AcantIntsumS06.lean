import Mathlib

theorem Conjectures.Goldbach.AcantIntsumS06 : (by
  classical
  exact ∀ A B C : Finset ℤ, B ⊆ C → (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2)) ⊆ (((A) ×ˢ (C)).image (fun x : ℤ × ℤ => x.1+x.2))) := by
  intro A B C h
  exact Finset.image_subset_image (Finset.product_subset_product (Finset.Subset.refl _) h)
