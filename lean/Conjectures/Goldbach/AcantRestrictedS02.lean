import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic

theorem Conjectures.Goldbach.AcantRestrictedS02 : (by
  classical
  exact ∀ A B : Finset ℤ, ((((A) ×ˢ (B)).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ((((B) ×ˢ (A)).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2))) := by
  classical
  intro A B
  ext z
  constructor <;> intro h
  all_goals
    obtain ⟨⟨a, b⟩, hab, hsum⟩ := Finset.mem_image.mp h
    obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
    exact Finset.mem_image.mpr
      ⟨(b, a), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hb, ha⟩, Ne.symm hne⟩,
        (add_comm b a).trans hsum⟩
