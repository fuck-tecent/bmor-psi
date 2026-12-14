import Mathlib

theorem Conjectures.Goldbach.AcantModsumG4 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p] (A B : Finset (ZMod p)),
    ((((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2)) = Finset.univ) ↔
      ∀ c : ZMod p, ∃ a ∈ A, ∃ b ∈ B, a + b = c)) := by
  intro p _ A B
  constructor
  · intro h c
    have hc : c ∈ (A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2) := by
      rw [h]; exact Finset.mem_univ c
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hc
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
    exact ⟨z.1, hz1, z.2, hz2, hzx⟩
  · intro h
    apply Finset.eq_univ_iff_forall.mpr
    intro c
    obtain ⟨a, ha, b, hb, hab⟩ := h c
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
