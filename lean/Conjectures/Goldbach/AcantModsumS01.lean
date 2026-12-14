import Mathlib

theorem Conjectures.Goldbach.AcantModsumS01 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p] (A : Finset (ZMod p)), A.Nonempty → ((A ×ˢ Finset.univ).image (fun x : ZMod p × ZMod p => x.1+x.2)) = Finset.univ) := by
  classical
  intro p hp A hA
  obtain ⟨a, ha⟩ := hA
  ext x
  constructor
  · intro _
    exact Finset.mem_univ x
  · intro _
    refine Finset.mem_image.mpr ⟨(a, x - a), Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, ?_⟩
    change a + (x - a) = x
    rw [add_comm, sub_add_cancel]
