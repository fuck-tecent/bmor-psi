import Mathlib

/-
Acant bases, statement 01.

Enlarging the first summand set preserves every covering that the original
sumset already achieves: the old sumset is a subset of the new one, and the
image of a subset under the sum map stays a subset of the image.
-/

theorem Conjectures.Goldbach.AcantBasesS01 : (by
  classical
  exact ∀ A B C T : Finset ℤ, T ⊆ (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2)) → T ⊆ ((A ∪ C) ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2)) := by
  intro A B C T hT y hy
  obtain ⟨⟨a, b⟩, hab, hsum⟩ := Finset.mem_image.mp (hT hy)
  refine Finset.mem_image.mpr ⟨(a, b), ?_, hsum⟩
  simp only [Finset.mem_product] at hab ⊢
  exact ⟨Finset.mem_union.mpr (Or.inl hab.1), hab.2⟩
