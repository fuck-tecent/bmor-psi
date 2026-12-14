import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod

theorem Conjectures.Goldbach.AcantModsumS02 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p] (A B : Finset (ZMod p)), 0 ∈ B → A ⊆ ((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1+x.2))) := by
  classical
  intro p _ A B h0 a ha
  exact Finset.mem_image.mpr ⟨(a, 0), Finset.mem_product.mpr ⟨ha, h0⟩, add_zero a⟩
