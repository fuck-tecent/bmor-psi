import Mathlib

theorem Conjectures.Goldbach.AcantModsumG2 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p] (A B : Finset (ZMod p)) (t : ZMod p),
    ((((A.image (fun x => x + t)) ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2)).card) =
    (((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2)).card)) := by
  intro p _ A B t
  have hid : ((A.image (fun x => x + t)) ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2)
      = ((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2)).image (fun x => x + t) := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
      obtain ⟨a, ha, hat⟩ := Finset.mem_image.mp hz1
      refine Finset.mem_image.mpr ⟨a + z.2, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨(a, z.2), Finset.mem_product.mpr ⟨ha, hz2⟩, rfl⟩
      · show (a + z.2) + t = x
        rw [← hzx, ← hat]; ring
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hy
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
      refine Finset.mem_image.mpr ⟨(z.1 + t, z.2), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨z.1, hz1, rfl⟩, hz2⟩
      · show (z.1 + t) + z.2 = x
        rw [← hyx, ← hzy]; ring
  rw [hid]
  exact Finset.card_image_of_injective _ (fun x y h => add_right_cancel h)
