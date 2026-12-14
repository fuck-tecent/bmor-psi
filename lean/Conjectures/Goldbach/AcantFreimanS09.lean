import Mathlib

theorem Conjectures.Goldbach.AcantFreimanS09 : (by
  classical
  exact ∀ (A B : Finset ℤ) (s t : ℤ), ((A.image (fun x => x+s)) ×ˢ (B.image (fun x => x+t))).image (fun x : ℤ × ℤ => x.1+x.2) = ((A ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2)).image (fun x => x+s+t)) := by
  classical
  intro A B s t
  ext z
  constructor
  · intro hz
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨a + b, Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, by ring⟩
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_image.mpr ⟨(a + s, b + t), Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩, by ring⟩
