import Mathlib

theorem Conjectures.Goldbach.AcantModsumS04 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p] (A : Finset (ZMod p)), A.Nonempty → (0 : ZMod p) ∈ ((A ×ˢ A.image (fun x => -x)).image (fun x : ZMod p × ZMod p => x.1+x.2))) := by
  classical
  intro p _ A hA
  obtain ⟨a, ha⟩ := hA
  exact Finset.mem_image.mpr ⟨(a, -a),
    Finset.mem_product.mpr ⟨ha, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩, add_neg_cancel a⟩
