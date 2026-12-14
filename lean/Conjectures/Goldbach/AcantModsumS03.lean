import Mathlib

theorem Conjectures.Goldbach.AcantModsumS03 :
    (by
      classical
      exact ∀ (p : ℕ) [NeZero p] (A B : Finset (ZMod p)), 0 ∈ A → B ⊆ ((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1+x.2))) := by
  intro p _ A B h0 b hb
  exact Finset.mem_image.mpr ⟨(0, b), by simp [h0, hb], by simp⟩
