import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod

theorem Conjectures.Goldbach.AcantModsumF09 : (by
  classical
  exact (((({0, 1, 2, 4} : Finset (ZMod 7))) ×ˢ (({3, 5} : Finset (ZMod 7)))).image (fun x : ZMod 7 × ZMod 7 => x.1+x.2)) = ({0, 2, 3, 4, 5, 6} : Finset (ZMod 7))) := by
  classical
  ext y
  simp only [Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact (by decide : ∀ x ∈ ({0, 1, 2, 4} : Finset (ZMod 7)), ∀ z ∈ ({3, 5} : Finset (ZMod 7)), x + z ∈ ({0, 2, 3, 4, 5, 6} : Finset (ZMod 7))) a ha b hb
  · intro hy
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      (by decide : ∀ z ∈ ({0, 2, 3, 4, 5, 6} : Finset (ZMod 7)), ∃ x ∈ ({0, 1, 2, 4} : Finset (ZMod 7)), ∃ w ∈ ({3, 5} : Finset (ZMod 7)), x + w = z) y hy
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
