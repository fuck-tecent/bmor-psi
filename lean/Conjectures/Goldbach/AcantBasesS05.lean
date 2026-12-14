import Mathlib

theorem Conjectures.Goldbach.AcantBasesS05 : (by
  classical
  exact ∀ A B T : Finset ℤ,
    T.Nonempty →
    T ⊆ ((A ×ˢ B).image (fun x : ℤ × ℤ => x.1 + x.2)) →
    A.Nonempty) := by
  classical
  intro A B T hT hsub
  rcases hT with ⟨t, ht⟩
  rcases Finset.mem_image.mp (hsub ht) with ⟨⟨a, b⟩, hab, _⟩
  exact ⟨a, (Finset.mem_product.mp hab).1⟩
