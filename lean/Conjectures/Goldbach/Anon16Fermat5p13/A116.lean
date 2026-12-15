import Conjectures.Goldbach.Anon16Fermat5p13.A114
import Conjectures.Goldbach.Anon16Fermat5p13.A109

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part116. -/
/-! A square signed norm gives an ideal-class half. Only the nonvanishing
of the signed norm is required; the principal factor is not cancelled in
the ideal semiring. -/
noncomputable section
namespace F513Half.COverlap
open Polynomial CLocalTwo Ideals
open LocalTwo (B upP)

theorem signed_pin {b u : ℚ[X]} {p : B[X]} (hb : b ≠ 0) (hu : u.Monic)
    (hp : upP p=(normalize b)^2*u) :
    AdjoinRoot.mk c13f ((-1)^(upP p).natDegree*(upP p)) =
      AdjoinRoot.mk c13f ((-1)^u.natDegree*u) * (AdjoinRoot.mk c13f (normalize b))^2 := by
  rw [hp,natDegree_mul (pow_ne_zero _ (monic_normalize hb).ne_zero) hu.ne_zero,natDegree_pow,
    pow_add,pow_mul,neg_sq,one_pow,one_pow,one_mul,map_mul,map_mul,map_mul,map_pow _ (normalize b)]
  ring

theorem halve_of_square {I : Ideal Rational} {b u v : ℚ[X]} {p : B[X]}
    (hi : Irreducible c13f) (hb : b≠0) (hu : u.Monic) (hdiv : u ∣ c13f-v^2)
    (hI : I = Ideal.span {embed c13f b} * pairIdeal c13f u v)
    (hp : upP p=(normalize b)^2*u)
    (hn : AdjoinRoot.mk c13f ((-1)^(upP p).natDegree*(upP p)) ≠ 0)
    (hs : IsSquare (AdjoinRoot.mk c13f ((-1)^(upP p).natDegree*(upP p)))) :
    HasHalf I := by
  let _ : Fact (Irreducible c13f) := ⟨hi⟩
  rw [signed_pin hb hu hp] at hn hs
  have hb' : AdjoinRoot.mk c13f (normalize b) ≠ 0 := by
    intro h
    exact hn (by rw [h]; simp)
  have hcop : IsCoprime c13f u := by
    apply hi.coprime_iff_not_dvd.mpr
    intro h
    exact hn (by rw [map_mul,AdjoinRoot.mk_eq_zero.mpr h,mul_zero,zero_mul])
  have hsq : IsSquare (AdjoinRoot.mk c13f ((-1)^u.natDegree*u)) := by
    obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp hs
    refine (isSquare_iff_exists_sq _).mpr ⟨s/AdjoinRoot.mk c13f (normalize b),?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ hb'),hs]
  have hbe : embed c13f b ≠ 0 := by
    intro he
    exact hb (congrArg QuadraticAlgebra.re he)
  have hd : c13f.natDegree=13 := natDegree_X_pow_sub_C _
  rw [hI]
  by_cases hdeg : u.natDegree=0
  · have hpair : pairIdeal c13f u v = ⊤ := by
      rw [eq_one_of_monic_natDegree_zero hu hdeg,pairIdeal,map_one,Ideal.span_insert,
          Ideal.span_singleton_one,top_sup_eq]
    refine ⟨1,embed c13f b,hbe,?_⟩
    rw [hpair,←Ideal.one_eq_top,one_pow,mul_one,mul_one]
  have hm : c13f.Monic := monic_X_pow_sub_C _ (by decide)
  obtain ⟨J,s,hs',he⟩ := halveSmall hm hd sep11 hu (by omega) hcop hdiv hsq
  refine ⟨J,embed c13f b*s,curveMulNe hd hbe hs',?_⟩
  rw [mul_assoc,he,Ideal.span_singleton_mul_span_singleton]

end F513Half.COverlap
