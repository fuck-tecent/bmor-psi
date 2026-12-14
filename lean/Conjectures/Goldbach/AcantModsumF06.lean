import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod

theorem Conjectures.Goldbach.AcantModsumF06 : (by
  classical
  exact (((({0, 1, 4, 9} : Finset (ZMod 13))) ×ˢ (({2, 5, 11} : Finset (ZMod 13)))).image (fun x : ZMod 13 × ZMod 13 => x.1+x.2)) = ({1, 2, 3, 5, 6, 7, 9, 11, 12} : Finset (ZMod 13))) := by
  classical
  ext y
  simp only [Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact (by decide : ∀ x ∈ ({0, 1, 4, 9} : Finset (ZMod 13)), ∀ z ∈ ({2, 5, 11} : Finset (ZMod 13)), x + z ∈ ({1, 2, 3, 5, 6, 7, 9, 11, 12} : Finset (ZMod 13))) a ha b hb
  · intro hy
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      (by decide : ∀ z ∈ ({1, 2, 3, 5, 6, 7, 9, 11, 12} : Finset (ZMod 13)), ∃ x ∈ ({0, 1, 4, 9} : Finset (ZMod 13)), ∃ w ∈ ({2, 5, 11} : Finset (ZMod 13)), x + w = z) y hy
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
