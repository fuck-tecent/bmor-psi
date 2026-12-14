import Conjectures.Goldbach.Anon16Fermat5p7.Part106

namespace F57Half.COverlap
open Polynomial CLocalTwo
open LocalTwo (B upP up down)
noncomputable section

def finiteI (x z : B) : Ideal Rational :=
  Ideals.pairIdeal c7f (upP (X-C x)) (C (up z+125/2))

theorem finiteDiv {x z : B} (he : z^2+125*z=x^7+5^6) :
    upP (X-C x) ∣ c7f - C (up z+125/2)^2 := by
  have hh := congrArg up he
  rw [map_add,map_add,map_mul,map_pow,map_pow,map_pow,map_ofNat,map_ofNat] at hh
  change (X-C x : B[X]).map up ∣ _
  rw [Polynomial.map_sub,map_X,map_C,dvd_iff_isRoot,IsRoot.def,
    c7f,eval_sub,eval_sub,eval_pow,eval_X,eval_C,eval_pow,eval_C]
  linear_combination -hh

theorem finiteGood (x z : B) : Good (finiteI x z) := by
  refine ⟨X-C x,monic_X_sub_C _,?_⟩
  rw [inc_affine]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem finiteP : finiteI 5 250 = pointP := by
  have hx : upP (X-C 5) = X-C 5 := by
    change (X-C 5 : B[X]).map up = _
    rw [Polynomial.map_sub,map_X,map_C,map_ofNat]
  have hz : up 250+125/2 = 625/2 := by rw [map_ofNat];norm_num
  rw [finiteI,hx,hz]
  rfl

theorem finiteDvd {x z : B} (he : z^2+125*z=x^7+5^6) (m : ℕ) {w : Integral}
    (hw : w ∈ ((finiteI x z).comap inc*(pointP.comap inc)^m)^11) :
    ((X-C x)*(X-5)^m)^11 ∣ w.norm := by
  have h := twist_norm_dvd (monic_X_sub_C x) (finiteDiv he) m hw
  rwa [map_ofNat] at h

theorem finiteVertical {x z : B} (he : z^2+125*z=x^7+5^6) (hz : down z = 0) :
    x-5 ∣ z-250 := by
  have hunit : IsUnit (z+375) := by
    apply unitLC
    rw [map_add,hz,map_ofNat,zero_add]
    decide
  apply hunit.dvd_mul_right.mp
  rw [show (z-250)*(z+375) = x^7-5^7 by linear_combination he]
  exact sub_dvd_pow_sub_pow _ _ _

theorem finiteX (x z : B) : affine (X-C x) ∈ (finiteI x z).comap inc := by
  rw [Ideal.mem_comap,inc_affine]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem finiteZ (x z : B) : (⟨-C z,1⟩ : Integral) ∈ (finiteI x z).comap inc := by
  have he : inc (⟨-C z,1⟩ : Integral) = Ideals.sectionY c7f (C (up z+125/2)) := by
    apply QuadraticAlgebra.ext
    · change upP (-C z)-CLocalTwo.shift*upP 1= -C (up z+125/2)
      rw [map_one,mul_one,map_neg,CLocalTwo.shift,map_add,show upP (C z) = C (up z) from map_C _]
      ring
    · exact map_one _
  rw [Ideal.mem_comap,he]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

end
end F57Half.COverlap
