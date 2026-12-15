import Conjectures.Goldbach.Anon16Fermat7p11.Part5QZMap
import Conjectures.Goldbach.Anon16Fermat7p11.Part7Pairs

noncomputable section
namespace F711.Descent
open Polynomial
open D0 (pairIdeal sectionY)

variable {p u v : K[X]}

set_option maxHeartbeats 800000 in
theorem pair_product (hc : IsCoprime p u) (hv : u ∣ p-v^2) :
    pairIdeal p u v * conjIdeal (pairIdeal p u v) = Ideal.span {base p u} := by
  let l := sectionY p v
  let e := base p
  obtain ⟨g,hg⟩ := dvd_sub_comm.mp hv
  have hn : l * star l = e u * e g := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,← map_mul,← hg]
    apply congrArg e
    rw [norm_formula]
    change (-v)^2-p*1^2 = _
    ring
  have hc' : IsCoprime (e u) (l+star l) := by
    have hl : l + star l = e (-2*v) := by
      rw [← QuadraticAlgebra.algebraMap_trace_eq_add_star]
      apply congrArg e
      change 2*(-v)+0*1 = -2*v
      ring
    rw [hl]
    apply IsCoprime.map
    have h2 : IsUnit (-2:K[X]) := by
      simpa only [map_neg,map_ofNat] using
        (isUnit_iff_ne_zero.mpr (show (-2:K) ≠ 0 by norm_num)).map C
    apply (isCoprime_mul_unit_left_right h2 _ _).mpr
    obtain ⟨a,b,h⟩ := hc
    exact ⟨b-a*g,a*v,by linear_combination h + a*hg⟩
  have hb : starRingAut (e u) = e u := by
    change star (⟨u,0⟩ : Coord p) = ⟨u,0⟩
    rw [QuadraticAlgebra.star_mk,zero_mul,add_zero,neg_zero]
  rw [conj_map]
  change Ideal.span {e u,l} * (Ideal.span {e u,l}).map starRingAut = _
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,hb,Ideal.span_pair_mul_span_pair]
  change Ideal.span {e u*e u,e u*star l,l*e u,l*star l} = Ideal.span {e u}
  rw [hn]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  · rw [Ideal.span_singleton_le_iff_mem]
    let I := Ideal.span {e u*e u,e u*star l,l*e u,e u*e g}
    obtain ⟨a,b,h⟩ := hc'
    have he : e u = a*(e u*e u)+b*(e u*star l+l*e u) := by
      linear_combination -e u*h
    have hm : a*(e u*e u)+b*(e u*star l+l*e u) ∈ I := I.add_mem (I.mul_mem_left a (Ideal.subset_span (by simp)))
      (I.mul_mem_left b (I.add_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))))
    rw [← he] at hm
    exact hm

theorem square_of_sc {E : Type} [Field E] {z : E} (h : sc z = 0) : IsSquare z := by
  by_cases hz : z = 0
  · exact hz ▸ IsSquare.zero
  rw [sc,dite_eq_right hz,ofMul_eq_zero,QuotientGroup.eq_one_iff] at h
  obtain ⟨a,ha⟩ := h
  change a^2 = Units.mk0 z hz at ha
  apply (isSquare_iff_exists_sq _).mpr
  exact ⟨a,congrArg Units.val ha.symm⟩

variable [Fact (Irreducible p)]

theorem delta_pair (ho : Odd p.natDegree) (hu : u.Monic) (hc : IsCoprime p u)
    (hv : u ∣ p-v^2) :
    delta ho (cls (pairIdeal p u v)) = sc (AdjoinRoot.mk p (adjust p u)) := by
  rw [delta_cls,idealValue_eq hu.ne_zero (pair_product hc hv),value,
    strip_id ((Fact.out : Irreducible p).coprime_iff_not_dvd.mp hc)]

theorem halve_adjusted (hd : p.natDegree = 11) (hu : u.Monic) (hc : IsCoprime p u)
    (hv : u ∣ p-v^2) (hs : IsSquare (AdjoinRoot.mk p (adjust p u))) :
    ∃ Q : Jac p, cls (pairIdeal p u v) = 2 • Q := by
  have hp : Irreducible p := Fact.out
  by_cases h0 : u.natDegree = 0
  · refine ⟨0, ?_⟩
    rw [eq_one_of_monic_natDegree_zero hu h0, pairIdeal, map_one, Ideal.span_insert,
      Ideal.span_singleton_one, top_sup_eq, smul_zero]
    simpa using cls_principal (1 : Coord p)
  let c := u.leadingCoeff * (-p.leadingCoeff)^u.natDegree
  have hn : c ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.mpr hu.ne_zero)
    (pow_ne_zero _ (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp.ne_zero)))
  have hunit : IsUnit (C c) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn)
  have hass : Associated u (adjust p u) := ⟨hunit.unit,rfl⟩
  obtain ⟨D⟩ := D0.CInterp.halfFromSquare hp.ne_zero hd hu (by omega)
    (dvd_mul_right u (C c)) (natDegree_mul_C hn) hc hv hs
  have hw := mul_ne_zero hu.ne_zero hunit.ne_zero
  obtain ⟨g,m,w,q,hform,hq,hprim,hN⟩ := D0.primitiveForm hw (hass.dvd'.trans hv)
    D.hq (hass.dvd'.trans D.hpoint) D.hnorm
  obtain ⟨J,s,hs',he⟩ := D0.halvePrimitive hw (hc.of_isCoprime_of_dvd_right hass.dvd')
    hp.separable hform hq hprim hN
  have heq : pairIdeal p u v = pairIdeal p (u*C c) v := by
    have : IsDomain (Coord p) := coord_domain (by rw [hd]; decide)
    rw [pairIdeal,pairIdeal,Ideal.span_insert,Ideal.span_insert,
      Ideal.span_singleton_eq_span_singleton.mpr (hass.map (D0.embed p))]
    rfl
  rw [← heq] at he
  have hJ2 : J^2 ≠ ⊥ := by
    intro e
    rw [e,Ideal.mul_bot] at he
    exact hs' (Ideal.span_singleton_eq_bot.mp he.symm)
  have hJ : J ≠ ⊥ := fun h => hJ2 (by rw [h,sq,Ideal.mul_bot])
  have hm := cls_mul (D0.pair_ne p u v) hJ2
  rw [he, cls_principal, sq, cls_mul hJ hJ] at hm
  exact ⟨-cls J, by rw [two_smul, ← neg_add, ← eq_neg_iff_add_eq_zero.mpr hm.symm]⟩

theorem delta_kernel (hd : p.natDegree = 11) (ho : Odd p.natDegree) (X : Jac p) :
    delta ho X = 0 ↔ ∃ Y : Jac p, X = 2 • Y := by
  constructor
  · intro hx
    obtain ⟨u,v,hu,hc,hv,he⟩ := D0.represent_pair Fact.out hd X
    have hs : delta ho (cls (pairIdeal p u v)) = 0 := by
      rcases he with e|e
      · rwa [← e]
      · rwa [e,map_neg,neg_eq_zero] at hx
    rw [delta_pair ho hu hc hv] at hs
    obtain ⟨Y,hY⟩ := halve_adjusted hd hu hc hv (square_of_sc hs)
    rcases he with e|e
    · exact ⟨Y,e.trans hY⟩
    · exact ⟨-Y,by rw [e,hY,smul_neg]⟩
  · rintro ⟨Y,rfl⟩
    exact delta_double ho Y

theorem deltaC_kernel (X : Jac c3) :
    deltaC X = 0 ↔ ∃ Y : Jac c3, X = 2 • Y :=
  delta_kernel c3_degree c3_odd X

end F711.Descent
end
