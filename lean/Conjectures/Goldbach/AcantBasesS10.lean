import Mathlib

theorem Conjectures.Goldbach.AcantBasesS10 : (by
  classical
  exact ∀ (A B T : Finset ℤ), T ⊆ (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2)) → T.image (fun x => -x) ⊆ ((A.image (fun x => -x)) ×ˢ (B.image (fun x => -x))).image (fun x : ℤ × ℤ => x.1+x.2)) := by
  classical
  intro A B T h z hz
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp (h ht)
  have ha := (Finset.mem_product.mp hab).1
  have hb := (Finset.mem_product.mp hab).2
  refine Finset.mem_image.mpr ⟨(-a, -b), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
  · simpa only [neg_add] using congrArg (fun x : ℤ => -x) he
