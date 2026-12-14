import Mathlib

theorem Conjectures.Goldbach.AcantCriticalS05 :
    (by
      classical
      exact ∀ (p : ℕ) [NeZero p] (A B : Finset (ZMod p)),
        (((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2)).card = A.card + B.card - 1) →
        (((B ×ˢ A).image (fun x : ZMod p × ZMod p => x.1 + x.2)).card = B.card + A.card - 1)) := by
  classical
  intro p _ A B h
  have key : (B ×ˢ A).image (fun x : ZMod p × ZMod p => x.1 + x.2)
      = (A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2) := by
    ext c
    constructor
    · intro hc
      obtain ⟨⟨b, a⟩, hba, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hb, ha⟩ := Finset.mem_product.mp hba
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, add_comm a b⟩
    · intro hc
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_product.mpr ⟨hb, ha⟩, add_comm b a⟩
  rw [key, h]
  omega
