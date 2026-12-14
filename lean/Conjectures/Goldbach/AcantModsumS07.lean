import Mathlib

theorem Conjectures.Goldbach.AcantModsumS07 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p] (A B : Finset (ZMod p)) (t : ZMod p), (((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1+x.2)) = Finset.univ) → (((A.image (fun x => x+t)) ×ˢ B).image (fun x : ZMod p × ZMod p => x.1+x.2)) = Finset.univ) := by
  intro p _ A B t h
  rw [Finset.eq_univ_iff_forall] at h ⊢
  intro c
  obtain ⟨x, hx, hsum⟩ := Finset.mem_image.1 (h (c - t))
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
  have h3 : (x.1 + t, x.2) ∈ (A.image (fun x => x+t)) ×ˢ B :=
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ h1, h2⟩
  refine Finset.mem_image.2 ⟨(x.1 + t, x.2), h3, ?_⟩
  show x.1 + t + x.2 = c
  have h5 : x.1 + t + x.2 = (x.1 + x.2) + t := by ring
  rw [h5, hsum]
  simp
