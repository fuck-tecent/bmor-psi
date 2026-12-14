import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic

theorem Conjectures.Goldbach.AcantRestrictedS05 : (by
  classical
  exact ∀ (A B : Finset ℤ) (t : ℤ), t ≠ 0 → ((((A.image (fun x => t*x)) ×ˢ (B.image (fun x => t*x))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = (((((A) ×ˢ (B)).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2))).image (fun x => t*x)) := by
  classical
  intro A B t ht
  ext z
  constructor
  · intro h
    obtain ⟨⟨x,y⟩, hxy, hz⟩ := Finset.mem_image.mp h
    obtain ⟨hprod,hne⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hprod
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    have hab : a ≠ b := fun e => hne (congrArg (fun u : ℤ => t*u) e)
    exact Finset.mem_image.mpr ⟨a+b,
      Finset.mem_image.mpr ⟨(a,b),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hab⟩,rfl⟩,
      (Int.mul_add t a b).trans hz⟩
  · intro h
    obtain ⟨s,hs,hz⟩ := Finset.mem_image.mp h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hprod,hne⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hprod
    exact Finset.mem_image.mpr ⟨(t*a,t*b),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩,
        fun e => hne (Int.eq_of_mul_eq_mul_left ht e)⟩,
      (Int.mul_add t a b).symm.trans hz⟩
