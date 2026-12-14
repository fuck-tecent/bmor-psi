import Mathlib

theorem Conjectures.Goldbach.AcantModsumG3 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p] (A B : Finset (ZMod p)) (t : ZMod p),
    p.Prime → t ≠ 0 →
    ((((A.image (fun x => t * x)) ×ˢ (B.image (fun x => t * x))).image
      (fun x : ZMod p × ZMod p => x.1 + x.2)).card) =
    (((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2)).card)) := by
  intro p _ A B t hp ht
  letI : Fact p.Prime := ⟨hp⟩
  have hid : ((A.image (fun x => t * x)) ×ˢ (B.image (fun x => t * x))).image
      (fun x : ZMod p × ZMod p => x.1 + x.2)
      = ((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2)).image (fun x => t * x) := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
      obtain ⟨a, ha, hat⟩ := Finset.mem_image.mp hz1
      obtain ⟨b, hb, hbt⟩ := Finset.mem_image.mp hz2
      refine Finset.mem_image.mpr ⟨a + b, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
      · show t * (a + b) = x
        rw [← hzx, ← hat, ← hbt]; ring
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hy
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
      refine Finset.mem_image.mpr ⟨(t * z.1, t * z.2), ?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨z.1, hz1, rfl⟩, Finset.mem_image.mpr ⟨z.2, hz2, rfl⟩⟩
      · show t * z.1 + t * z.2 = x
        rw [← hyx, ← hzy]; ring
  rw [hid]
  exact Finset.card_image_of_injective _ (fun x y hxy => mul_left_cancel₀ ht hxy)
