import Mathlib

theorem Conjectures.Goldbach.AcantCriticalS04 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p] (A B : Finset (ZMod p)), (((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1+x.2)).card = A.card+B.card-1) → (((A.image (fun x => -x)) ×ˢ (B.image (fun x => -x))).image (fun x : ZMod p × ZMod p => x.1+x.2)).card = A.card+B.card-1) := by
  classical
  intro p _ A B h
  have heq : ((A.image (fun x => -x)) ×ˢ (B.image (fun x => -x))).image (fun x : ZMod p × ZMod p => x.1 + x.2)
      = ((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2)).image (fun x => -x) := by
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
      exact Finset.mem_image.mpr ⟨(-a, -b), Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩, by ring⟩
  rw [heq]
  have hinj : Function.Injective (fun x : ZMod p => -x) := fun x y hxy => neg_inj.mp hxy
  rw [Finset.card_image_of_injective _ hinj]
  exact h
