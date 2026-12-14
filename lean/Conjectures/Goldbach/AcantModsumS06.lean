import Mathlib

theorem Conjectures.Goldbach.AcantModsumS06 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p] (A : Finset (ZMod p)) (t : ZMod p), ((A ×ˢ ({t} : Finset (ZMod p))).image (fun x : ZMod p × ZMod p => x.1+x.2)) = A.image (fun x => x+t)) := by
  classical
  intro p _ A t
  ext z
  constructor
  · intro hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    rw [Finset.mem_singleton] at hb
    rw [hb]
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  · intro hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨(a, t), Finset.mem_product.mpr ⟨ha, Finset.mem_singleton_self t⟩, rfl⟩
