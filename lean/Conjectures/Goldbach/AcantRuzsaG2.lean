import Mathlib

theorem Conjectures.Goldbach.AcantRuzsaG2 : (by
  classical
  exact ∀ A B : Finset ℤ, (((A ×ˢ B).image (fun x : ℤ × ℤ => x.1-x.2)).card) = (((B ×ˢ A).image (fun x : ℤ × ℤ => x.1-x.2)).card)) := by
  classical
  intro A B
  have neg_mem (U V : Finset ℤ) (z : ℤ)
      (hz : z ∈ (U ×ˢ V).image (fun x : ℤ × ℤ => x.1-x.2)) :
      -z ∈ (V ×ˢ U).image (fun x : ℤ × ℤ => x.1-x.2) := by
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
    exact Finset.mem_image.mpr ⟨(v,u),Finset.mem_product.mpr ⟨hv,hu⟩,by dsimp; omega⟩
  apply Finset.card_nbij' (fun z : ℤ => -z) (fun z : ℤ => -z)
  · exact fun z hz => neg_mem A B z hz
  · exact fun z hz => neg_mem B A z hz
  · exact fun z _ => neg_neg z
  · exact fun z _ => neg_neg z
