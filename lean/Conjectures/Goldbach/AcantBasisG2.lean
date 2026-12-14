import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Prod

theorem Conjectures.Goldbach.AcantBasisG2 : (by
  classical
  exact ∀ A C B : Finset ℤ, (((A ∪ C) ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2)) = (((A ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2)) ∪ ((C ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2)))) := by
  intro A C B
  ext z
  constructor
  · intro hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hac, hb⟩ := Finset.mem_product.mp hp
    rcases Finset.mem_union.mp hac with ha | hc
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨hc, hb⟩, rfl⟩))
  · intro hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨Finset.mem_union.mpr (Or.inl ha), hb⟩, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hc, hb⟩ := Finset.mem_product.mp hp
      exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨Finset.mem_union.mpr (Or.inr hc), hb⟩, rfl⟩
