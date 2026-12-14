import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic

theorem Conjectures.Goldbach.AcantRestrictedS06 : (by
  classical
  exact ∀ A B C : Finset ℤ, A ⊆ C → ((((A) ×ˢ (B)).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) ⊆ ((((C) ×ˢ (B)).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2))) := by
  classical
  intro A B C h z hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hp, hn⟩ := Finset.mem_filter.mp hw
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
  exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h ha,hb⟩,hn⟩,rfl⟩
