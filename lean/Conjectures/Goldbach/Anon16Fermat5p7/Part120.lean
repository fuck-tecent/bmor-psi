import Conjectures.Goldbach.Anon16Fermat5p7.Part119
import Conjectures.Goldbach.Anon16Fermat5p7.Part108
import Conjectures.Goldbach.Anon16Fermat5p7.Part109

namespace F57Half.COverlap.Fast
open Polynomial F57Lattice F57Profile GoodTwo CLocalTwo
open LocalTwo (B)
noncomputable section

def seedF : Integral := ⟨seedA (X-5),seedB (X-5)⟩

private theorem powerCancel {D : Type*} [CommRing D] {I : Ideal D}
    {a b : D} {n : ℕ} (h : F57Lattice.Approx (I^n) 1 (a*b))
    (h' : F57Lattice.Approx I 1 (1-b)) :
    F57Lattice.Approx (I^n) 1 a := by
  obtain ⟨c,hc,e,he⟩ := h
  obtain ⟨d,hd,hd'⟩ := h'
  obtain ⟨f,hf⟩ := hd'.pow n
  have hh := sub_dvd_pow_sub_pow (1:D) (1-b) n
  rw [sub_sub_cancel,one_pow] at hh
  obtain ⟨v,hv⟩ := hh
  refine ⟨c*v+a*d^n,Ideal.add_mem _ (Ideal.mul_mem_right _ _ hc)
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hd n)),e*v+a*f,?_⟩
  linear_combination v*he + a*hv + a*hf

private def T : Integral := affine (X-5)
private def z : Integral := ⟨-C 250,1⟩
private def P : Ideal Integral := pointP.comap inc

private theorem tm : T ∈ P := by
  have hh := finiteX 5 250
  rw [finiteP,map_ofNat] at hh
  exact hh
private theorem zm : z ∈ P := by
  have hh := finiteZ 5 250
  rw [finiteP] at hh
  exact hh

private theorem star_expand : 1-star seedF =
    z + T*((1+T)*(375+z)-(1+T+T^4)) + 2*188 := by
  have hh : star seedF =
      T+T^2+T^5-(1+T+T^2)*(375+z) := by
    have he : 375+z = (⟨125,1⟩ : Integral) := by
      apply QuadraticAlgebra.ext
      · change 375+(-C 250: B[X])=125
        rw [map_ofNat];ring
      · change 0+(1:B[X])=1
        rw [zero_add]
    rw [he]
    unfold T
    rw [←map_pow,←map_pow,←map_add,←map_add,←map_one affine,←map_add,←map_add]
    let t : B[X] := X-5
    change star (⟨t+t^2+t^5,1+t+t^2⟩ : Integral) = _
    rw [QuadraticAlgebra.star_mk]
    apply QuadraticAlgebra.ext
    · change (t+t^2+t^5) + (-125)*(1+t+t^2) =
        (t+t^2+t^5)-((1+t+t^2)*125+(X^7+5^6)*0*1)
      ring
    · change -(1+t+t^2) = 0-((1+t+t^2)*1+0*125+(-125)*0*1)
      ring
  rw [hh];ring

theorem seedApprox : F57Lattice.Approx ((pointP.comap inc)^11) 1 seedF := by
  apply powerCancel (b:=star seedF)
  · refine ⟨-(T^11),(P^11).neg_mem (Ideal.pow_mem_pow tm 11),
       affine (seedOdd (X-5)+2*seedHigh (X-5)),?_⟩
    have h : seedF.norm=baseNorm B := by
      rw [QuadraticAlgebra.norm_def]
      unfold seedF baseNorm F57BoundedPole.normPoly
      dsimp
      ring
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,h,base_expansion]
    change affine _ = _
    rw [map_add,map_neg,map_pow,map_mul,map_ofNat,pow_one]
    rfl
  · refine ⟨z+T*((1+T)*(375+z)-(1+T+T^4)),
      Ideal.add_mem _ zm (Ideal.mul_mem_right _ _ tm),188,?_⟩
    rw [pow_one];exact star_expand

end
end F57Half.COverlap.Fast
