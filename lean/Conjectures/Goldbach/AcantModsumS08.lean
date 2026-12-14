import Mathlib

theorem Conjectures.Goldbach.AcantModsumS08 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p] (A B : Finset (ZMod p)) (t : ZMod p), p.Prime → t ≠ 0 → (((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1+x.2)) = Finset.univ) → (((A.image (fun x => t*x)) ×ˢ (B.image (fun x => t*x))).image (fun x : ZMod p × ZMod p => x.1+x.2)) = Finset.univ) := by
  classical
  intro p _ A B t hp ht h
  letI : Fact p.Prime := ⟨hp⟩
  apply Finset.eq_univ_of_forall
  intro z
  have hz : z / t ∈ (A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2) := by
    rw [h]
    exact Finset.mem_univ _
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at hz ⊢
  obtain ⟨a, b, hab, he⟩ := hz
  refine ⟨t*a, t*b, ⟨⟨a, hab.1, rfl⟩, ⟨b, hab.2, rfl⟩⟩, ?_⟩
  rw [← mul_add, he]
  field_simp
