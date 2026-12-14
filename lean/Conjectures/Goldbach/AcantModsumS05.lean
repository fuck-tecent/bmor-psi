import Mathlib

theorem Conjectures.Goldbach.AcantModsumS05 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p] (A B : Finset (ZMod p)) (c : ZMod p), (c ∉ ((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1+x.2))) ↔ ∀ a ∈ A, c-a ∉ B) := by
  intro p _ A B c
  constructor
  · intro h a ha hb
    apply h
    refine Finset.mem_image.mpr ⟨(a, c - a), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
    show a + (c - a) = c
    ring
  · intro h hc
    obtain ⟨⟨x, y⟩, hxy, hc'⟩ := Finset.mem_image.mp hc
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    have hsum : x + y = c := hc'
    apply h x hx
    have hy' : c - x = y := by rw [← hsum]; ring
    rw [hy']
    exact hy
