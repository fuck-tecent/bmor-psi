import Conjectures.Goldbach.Anon16Fermat5p13.A107

/- Adapted from Anon16Fermat5p11.Part110 by bangbangcow. -/
namespace F513Half.COverlap
open Polynomial GoodTwo CLocalTwo
open LocalTwo (B upP downP up down translate)
noncomputable section

theorem translateStar {D E : Type*} [CommRing D] [CommRing E] (φ : D →+* E)
    {A B : D} {F G : E} (c : E)
    (ha : φ A = F+G*c-c^2) (hb : φ B = G-2*c)
    (x : QuadraticAlgebra D A B) :
    translate φ c ha hb (star x) = star (translate φ c ha hb x) := by
  apply QuadraticAlgebra.ext
  · change φ (star x).re - c*φ (star x).im = φ x.re - c*φ x.im + G*φ x.im
    rw [QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,map_add,map_mul,hb,map_neg]; ring
  · change φ (star x).im = -φ x.im
    rw [QuadraticAlgebra.im_star,map_neg]

theorem incStar (x : Integral) : inc (star x) = star (inc x) := by
  unfold inc
  apply translateStar

theorem redStar (x : Integral) : red (star x) = star (red x) := by
  unfold red
  apply translateStar

abbrev barFiber : Fiber ≃ₐ[K[X]] Fiber := QuadraticAlgebra.starAlgEquiv

theorem fiberConj (I : Ideal Rational) :
    (((I.map (Ideals.conjugate c13f)).comap inc).map red) =
      ((I.comap inc).map red).map barFiber := by
  apply Ideal.ext
  intro y
  rw [Ideal.mem_map_iff_of_surjective _ redSurj,
    Ideal.mem_map_iff_of_surjective _ barFiber.surjective]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [Ideal.mem_comap,Ideal.mem_map_iff_of_surjective _
      (Ideals.conjugate c13f).surjective] at hx
    obtain ⟨z,hz,he⟩ := hx
    change star z = inc x at he
    have hm : star x ∈ I.comap inc := by
      rw [Ideal.mem_comap,incStar,←he,star_star]; exact hz
    exact ⟨red (star x),Ideal.mem_map_of_mem red hm,by
      change star (red (star x)) = red x
      rw [redStar,star_star]⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ redSurj).mp hu
    refine ⟨star x,?_,redStar x⟩
    rw [Ideal.mem_comap,incStar]
    exact Ideal.mem_map_of_mem (Ideals.conjugate c13f) (show inc x ∈ I from hx)

theorem affineRed (p : B[X]) :
    red (affine p) = algebraMap K[X] Fiber (p.map down) := by
  apply QuadraticAlgebra.ext
  · change downP p - 0*downP 0 = downP p
    rw [zero_mul,sub_zero]
  · exact map_zero downP

theorem pin_fiber {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) (hp : p.Monic)
    {g : Fiber} (hg : ((I.comap inc).map CLocalTwo.red)^exponent=Ideal.span {g}) :
    g.norm=(p.map down)^exponent := by
  let _ := ASDomain chartThirteen
  have hn : red (affine p) ≠ 0 := by
    rw [affineRed]
    exact (map_ne_zero_iff _ QuadraticAlgebra.algebraMap_injective).mpr (hp.map down).ne_zero
  have h := congrArg (fun J : Ideal Rational => ((J.comap inc).map red)^exponent) hi
  rw [contractMul,Ideal.map_mul,fiberConj,mul_pow,←Ideal.map_pow barFiber,hg,Ideal.map_span,
      Set.image_singleton,Ideal.span_singleton_mul_span_singleton,contractPrimitive hn,
      Ideal.map_span,Set.image_singleton,affineRed,Ideal.span_singleton_pow,
      ←map_pow,Ideal.span_singleton_eq_span_singleton] at h
  obtain ⟨u,hu⟩ := h
  rw [LocalTwo.fiber_unit u.isUnit,mul_one] at hu
  change g * star g = _ at hu
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hu
  exact QuadraticAlgebra.algebraMap_injective hu

end
end F513Half.COverlap
