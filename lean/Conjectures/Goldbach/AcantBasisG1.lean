import Mathlib

open scoped Pointwise

theorem Conjectures.Goldbach.AcantBasisG1 : (by
  classical
  exact ∀ A B C : Finset ℤ, ((((A ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2)) ×ˢ C).image (fun x : ℤ × ℤ => x.1+x.2)) = ((A ×ˢ ((B ×ˢ C).image (fun x : ℤ × ℤ => x.1+x.2))).image (fun x : ℤ × ℤ => x.1+x.2))) := by
  intro A B C
  simp only [Finset.image_add_product]
  exact add_assoc A B C
