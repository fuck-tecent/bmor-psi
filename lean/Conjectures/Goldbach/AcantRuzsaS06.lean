import Mathlib

theorem Conjectures.Goldbach.AcantRuzsaS06 : (by
  classical
  exact ∀ (A B : Finset ℤ) (t : ℤ), t ≠ 0 → (((A.image (fun x => t*x)) ×ˢ (B.image (fun x => t*x))).image (fun x : ℤ × ℤ => x.1-x.2)) = ((((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1-x.2))).image (fun x => t*x)) := by
  classical
  intro A B t _
  ext z
  constructor
  · intro hz
    obtain ⟨⟨x, y⟩, hxy, hz⟩ := Finset.mem_image.mp hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨a - b, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    · simpa only [mul_sub] using hz
  · intro hz
    obtain ⟨v, hv, hz⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    refine Finset.mem_image.mpr ⟨(t*a,t*b), Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩, Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩, ?_⟩
    simpa only [mul_sub] using hz
