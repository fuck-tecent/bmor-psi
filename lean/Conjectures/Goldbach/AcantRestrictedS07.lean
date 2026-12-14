import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedS07 : (by
  classical
  exact ∀ A B C : Finset ℤ,
    ((((A ∩ C) ×ˢ B).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image
      (fun x => x.1 + x.2)) ⊆
    (((A ×ˢ B).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image
      (fun x => x.1 + x.2))) := by
  classical
  intro A B C x hx
  rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at hab
  rcases hab with ⟨⟨⟨haA, haC⟩, hbB⟩, hne⟩
  refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨haA, hbB⟩, hne⟩
