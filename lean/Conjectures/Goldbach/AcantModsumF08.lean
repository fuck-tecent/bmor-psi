import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod

theorem Conjectures.Goldbach.AcantModsumF08 : (by
  classical
  exact (((({0, 2, 3} : Finset (ZMod 5))) ×ˢ (({1, 2, 4} : Finset (ZMod 5)))).image (fun x : ZMod 5 × ZMod 5 => x.1+x.2)) = ({0, 1, 2, 3, 4} : Finset (ZMod 5))) := by
  classical
  ext y
  simp only [Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact (by decide : ∀ x ∈ ({0, 2, 3} : Finset (ZMod 5)), ∀ z ∈ ({1, 2, 4} : Finset (ZMod 5)), x + z ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 5))) a ha b hb
  · intro hy
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      (by decide : ∀ z ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 5)), ∃ x ∈ ({0, 2, 3} : Finset (ZMod 5)), ∃ w ∈ ({1, 2, 4} : Finset (ZMod 5)), x + w = z) y hy
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
