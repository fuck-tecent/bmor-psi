import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedG1 : (by
  classical
  exact ∀ A B : Finset ℤ, (((A ×ˢ B).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) ⊆ ((A ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2))) := by
  intro A B
  exact Finset.image_subset_image (Finset.filter_subset _ _)
