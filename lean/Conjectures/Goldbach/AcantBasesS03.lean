import Mathlib

theorem Conjectures.Goldbach.AcantBasesS03 : (by
  classical
  exact ∀ (A B T : Finset ℤ) (t : ℤ), t ≠ 0 → T ⊆ (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2)) → T.image (fun x => t*x) ⊆ ((A.image (fun x => t*x)) ×ˢ (B.image (fun x => t*x))).image (fun x : ℤ × ℤ => x.1+x.2)) := by
  classical
  intro A B T t ht hT y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp (hT hz)
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  exact Finset.mem_image.mpr ⟨(t * a, t * b), Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩, by ring⟩
