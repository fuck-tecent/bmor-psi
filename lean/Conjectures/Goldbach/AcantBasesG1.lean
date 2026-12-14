import Mathlib

theorem Conjectures.Goldbach.AcantBasesG1 : (by
  classical
  exact ∀ A A₂ B T : Finset ℤ, A ⊆ A₂ → T ⊆ ((A ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2)) → T ⊆ ((A₂ ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2))) := by
  intro A A₂ B T hA hT n hn
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hT hn)
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
  exact Finset.mem_image.mpr ⟨x, Finset.mem_product.mpr ⟨hA ha, hb⟩, rfl⟩
