import Conjectures.Goldbach.Anon16Fermat7p5.Part10Local

noncomputable section
namespace Fermat75.Jets
open Polynomial Descent

theorem scale_const {u z : R[X]} (hu : sp u ≠ 0) (hz : sp z ≠ 0)
    {d : K} (h : emb z = emb u*C d) : ∃ c : R, loc c ≠ 0 ∧ z = C c*u := by
  obtain ⟨w,hw⟩ := div_integral hu h
  have hw' := emb_deg w
  rw [hw,natDegree_C] at hw'
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hw'.symm
  have he : z = C c*u := embed_inj (by rw [h,map_mul,hc,hw,mul_comm])
  refine ⟨c,fun e => hz ?_,he⟩
  rw [he,map_mul,sp_C,e,map_zero,zero_mul]

theorem Relation.integral (r : Relation []) {u : R[X]} (hu : sp u ≠ 0)
    {l : K} (hl : l ≠ 0) (he : emb u = C l*r.u) :
    ∃ g : B, ∃ c : R, ∃ i : K, i ≠ 0 ∧ loc c ≠ 0 ∧
      g.norm = C c*u^7 ∧ up g = Descent.base d4 (C i)*r.g ∧
      emb g.re = C i*r.g.re ∧ emb g.im = C i*r.g.im := by
  obtain ⟨c,hc,h⟩ := r.seven_norm
  have hn : r.g.re ≠ 0 ∨ r.g.im ≠ 0 := by
    by_contra! hz
    exact mul_ne_zero (mt C_eq_zero.mp hc) (pow_ne_zero _ r.monic.ne_zero)
      (by rw [← h,hz.1,hz.2]; simp)
  obtain ⟨a,b,i,hi,ha,hb,hp⟩ := Jets.primitive _ _ hn
  let g : B := ⟨a,b⟩
  have hg : sp g.norm ≠ 0 := by
    rw [← down_norm]
    apply Cartier.norm_ne
    intro h0
    exact hp.elim (fun hh => hh (congrArg QuadraticAlgebra.re h0))
      (fun hh => hh (congrArg QuadraticAlgebra.im h0))
  have e : emb g.norm = emb (u^7) * C (i^2*c/l^7) := by
    rw [normB,map_sub,map_pow,map_mul,map_pow,emb_P,show g.re = a from rfl,
      show g.im = b from rfl,ha,hb,map_pow,he,mul_pow (C l),
      show (C i*r.g.re)^2 - d4*(C i*r.g.im)^2 = (C i)^2*(r.g.re^2-d4*r.g.im^2) by ring,h]
    rw [show (C l)^7*r.u^7*C (i^2*c/l^7) = (C l)^7*C (i^2*c/l^7)*r.u^7 by ring,
      ← map_pow C l,← map_mul,mul_div_cancel₀ _ (pow_ne_zero _ hl),map_mul,map_pow,mul_assoc]
  obtain ⟨v,hv,hn'⟩ := scale_const (by rw [map_pow]; exact pow_ne_zero _ hu) hg e
  refine ⟨g,v,i,hi,hv,hn',?_,ha,hb⟩
  change (⟨emb a,emb b⟩ : A) = _
  rw [ha,hb]
  apply QuadraticAlgebra.ext <;> simp [Descent.base]

theorem Relation.model (r : Relation []) (hr : r.u.natDegree = 2) : Nonempty Model := by
  have := regular
  obtain ⟨u,l,hl,he,hu⟩ := prim_const r.u
  have hu := hu.resolve_right r.monic.ne_zero
  have hd := emb_deg u
  rw [he,natDegree_C_mul hl,hr] at hd
  obtain ⟨g,c,i,hi,hc,hn,hg,ha,hb⟩ := r.integral hu hl he
  let w := r.v % r.u
  have hw : w.natDegree ≤ 1 := by
    have hh : w.natDegree < r.u.natDegree := natDegree_mod_lt _ (by omega)
    omega
  obtain ⟨v,hv,hvw,h1,h2⟩ := pivotAll u hu w hw
  have hdv : r.u ∣ v-r.v := by
    have h0 : r.u ∣ r.v-w := ⟨r.v/r.u,by
      unfold w; linear_combination -(EuclideanDomain.mod_add_div r.v r.u)⟩
    have hf : r.u ∣ emb u := by rw [he]; exact dvd_mul_left ..
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (hf.trans hvw) h0
  obtain ⟨a,b,hbn,hav,hab⟩ := prim_pair v
  have hb0 : b.val ≠ 0 := fun e => hbn (Subtype.ext e)
  obtain ⟨hA,hB⟩ := r.poles
  have deg1 := emb_deg g.re
  have deg2 := emb_deg g.im
  have deg3 := emb_deg a
  rw [ha,natDegree_C_mul hi] at deg1
  rw [hb,natDegree_C_mul hi] at deg2
  rw [hav,natDegree_C_mul hb0] at deg3
  refine ⟨⟨u,g,c,a,b,hu,hd.symm,hc,hn,by omega,?_,hab,hbn,by omega,?_,?_,?_,?_⟩⟩
  · rcases hB with e|e
    · rw [e,natDegree_zero] at deg2; omega
    · omega
  · apply Subtype.ext
    change (a.coeff _).val = (0:K)
    rw [← emb_coeff,hav,coeff_C_mul,h1,mul_zero]
  · apply Subtype.ext
    change (a.coeff _).val = (0:K)
    rw [← emb_coeff,hav,coeff_C_mul,h2,mul_zero]
  · apply gauss hu
    rw [map_sub,map_pow,map_mul,map_pow,emb_P,emb_C,hav,he,
      ((associated_unit_mul_left r.u _ ((isUnit_iff_ne_zero.mpr hl).map C)).dvd_iff_dvd_left),
      show (C b.val*v)^2-d4*(C b.val)^2 = C b.val^2*((v-r.v)*(v+r.v)-(d4-r.v^2)) by ring]
    exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left hdv _) r.dvd) _
  · have h0 : sp g.norm ≠ 0 := by
      rw [hn,map_mul,map_pow,sp_C]
      exact mul_ne_zero (mt C_eq_zero.mp hc) (pow_ne_zero _ hu)
    apply divB h0
    have hm : up ⟨a,C b⟩ ∈ mum d4 r.u r.v := by
      have hm : Descent.base d4 v + Y d4 ∈ mum d4 r.u r.v := by
        rw [← mum_congr r.u v r.v hdv]
        exact Ideal.subset_span (by simp)
      have e : up ⟨a,C b⟩ = Descent.base d4 (C b.val)*(Descent.base d4 v + Y d4) := by
        change (⟨emb a,emb (C b)⟩ : A) = _
        rw [hav,emb_C]
        apply QuadraticAlgebra.ext <;> simp [Descent.base,Y]
      rw [e]; exact Ideal.mul_mem_left _ _ hm
    rw [map_pow,hg]
    apply ((associated_unit_mul_left _ _ (((isUnit_iff_ne_zero.mpr hi).map C).map (Descent.base d4))).dvd_iff_dvd_left).mpr
    simpa only [one_mul] using r.divides _ hm 1 (by simp [points])

end Fermat75.Jets
end

noncomputable section
namespace Fermat75.Jets.Model
open Polynomial

variable (m : Model)
theorem norm_red : (sp m.g.re)^2 - Cartier.p*(sp m.g.im)^2 =
    C (loc m.c)*(sp m.u)^7 := by
  have e := congrArg sp m.norm
  rw [normB,map_sub,map_pow,map_mul,sp_P,map_pow,map_mul,sp_C,map_pow] at e
  exact e

theorem bound :
    ∃ w : F[X], w.natDegree ≤ 4 ∧
    (sp m.a)^2-Cartier.p*(C (loc m.b))^2 = sp m.u*w := by
  obtain ⟨w,hw⟩ := m.div
  have hd : w.natDegree ≤ 4 := by
    by_cases hw0 : w = 0
    · simp [hw0]
    have hu : m.u ≠ 0 := fun h => m.prim (by rw [h,map_zero])
    have ha : (m.a^2-P*C m.b^2).natDegree ≤ 6 := by
      apply (natDegree_sub_le ..).trans
      apply max_le
      · rw [natDegree_pow]; have := m.adeg; omega
      · apply natDegree_mul_le.trans
        rw [natDegree_pow,natDegree_C,mul_zero,add_zero]; unfold P; compute_degree!
    rw [hw,natDegree_mul hu hw0,m.deg] at ha
    omega
  have e := congrArg sp hw
  rw [map_sub,map_pow,map_mul,sp_P,map_pow,sp_C,map_mul] at e
  exact ⟨_,(sp_deg w).trans hd,e⟩

theorem bad : loc m.b = 0 := by
  by_contra hb
  obtain ⟨w,hw,e⟩ := m.bound
  have hc : IsUnit (C (loc m.b)) := (isUnit_iff_ne_zero.mpr hb).map C
  have hd : (sp m.u).natDegree ≠ 0 := by
    intro h
    have he : (sp m.u*w).natDegree ≤ 4 := natDegree_mul_le.trans (by omega)
    have h5 : (Cartier.p*C (loc m.b)^2).natDegree = 5 := by
      rw [natDegree_mul Cartier.p_ne (hc.pow 2).ne_zero,
        Cartier.degree_p,natDegree_pow,natDegree_C]
    rw [← e] at he
    rcases lt_or_ge ((sp m.a)^2).natDegree 5 with hl|hl
    · rw [natDegree_sub_eq_right_of_natDegree_lt (by omega)] at he; omega
    · have := natDegree_pow (sp m.a) 2
      rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)] at he; omega
  apply Cartier.fiber (g := down m.g) (v := C (loc m.b)⁻¹ * sp m.a)
    ((isUnit_iff_ne_zero.mpr m.cg).map C) m.prim hd
  · rw [down_norm,m.norm,map_mul,sp_C,map_pow]
  · exact (sp_deg m.g.im).trans m.degIm
  · refine ⟨-(C (loc m.b)⁻¹)^2*w,?_⟩
    have he : (C (loc m.b)⁻¹)^2*(C (loc m.b))^2 = 1 := by
      rw [← mul_pow,← map_mul,inv_mul_cancel₀ hb,map_one,one_pow]
    linear_combination -(C (loc m.b)⁻¹)^2*e - Cartier.p*he
  · have hm := map_dvd down m.mult
    rw [map_pow] at hm
    have e : (⟨C (loc m.b)⁻¹ * sp m.a,1⟩ : Cartier.S) =
        Cartier.inc (C (loc m.b)⁻¹)*down ⟨m.a,C m.b⟩ := by
      change _ = Cartier.inc _ * (⟨sp m.a,sp (C m.b)⟩ : Cartier.S)
      rw [sp_C,Cartier.embed]
      apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul,zero_mul,mul_zero,add_zero]
      rw [← map_mul,inv_mul_cancel₀ hb,map_one]
    rw [e,mul_pow]
    exact dvd_mul_of_dvd_right hm _

theorem shape : ((sp m.u).natDegree = 0 ∧ (sp m.a).natDegree = 2) ∨
    ((sp m.u).natDegree = 2 ∧ (sp m.a).natDegree = 1) := by
  obtain ⟨w,hw,e⟩ := m.bound
  rw [m.bad,map_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at e
  have ha := m.ab.resolve_right (not_not.mpr m.bad)
  have hw0 : w ≠ 0 := fun h => (pow_ne_zero 2 ha) (by rw [e,h,mul_zero])
  have hd := congrArg natDegree e
  rw [natDegree_mul m.prim hw0,natDegree_pow] at hd
  have h0 : (sp m.a).natDegree ≠ (sp m.u).natDegree := by
    intro h
    exact (leadingCoeff_ne_zero.mpr ha) (by
      rw [← coeff_natDegree,h,sp_coeff,m.drop,map_zero])
  have h1 : (sp m.a).natDegree ≠ (sp m.u).natDegree+1 := by
    intro h
    exact (leadingCoeff_ne_zero.mpr ha) (by
      rw [← coeff_natDegree,h,sp_coeff,m.drop',map_zero])
  have hu := (sp_deg m.u).trans m.deg.le
  have ha' := (sp_deg m.a).trans m.adeg
  omega

end Fermat75.Jets.Model
end

noncomputable section
namespace Fermat75.Jets.Model
open Polynomial

theorem seven_ne : (7:R) ≠ 0 := fun h =>
  (by norm_num : (7:K) ≠ 0) (by simpa using congrArg R.subtype h)

variable (m : Model)

theorem sixth : ∃ d : R, m.b^6 = 7*d ∧ loc d = 0 := by
  obtain ⟨e,he⟩ := strip m.bad
  have hc : Q^3 = 7*(-(T0-1)^2) := by
    apply Subtype.ext
    change π^3 = (7:K)*(-(t-1)^2)
    exact π_cube
  refine ⟨-(T0-1)^2*Q^3*e^6,?_,by simp [qzero]⟩
  rw [he,mul_pow,show Q^6 = Q^3*Q^3 by ring,hc]
  ring

set_option maxHeartbeats 1200000 in
theorem expansion :
    ∃ U V W : R[X], sp U = (sp m.a)^7 ∧ sp V = (sp m.a)^6 ∧ W.natDegree ≤ 11 ∧
      m.g.im*U - C (7*m.b)*m.g.re*V = m.u^7*W := by
  obtain ⟨d,hd,hd0⟩ := m.sixth
  let Z : B := ⟨m.a,C m.b⟩
  let U := m.a^7 + 21*m.a^5*C m.b^2*P + 35*m.a^3*C m.b^4*P^2 + 7*m.a*C m.b^6*P^3
  let V := m.a^6 + 5*m.a^4*C m.b^2*P + 3*m.a^2*C m.b^4*P^2 + C d*P^3
  have hu : (Z^7).re = U := by
    unfold Z U
    simp only [pow_succ,pow_zero,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,zero_mul,add_zero]
    ring
  have hv : (Z^7).im = C (7*m.b)*V := by
    have hb : C m.b^6 = 7*C d := by rw [← map_pow,hd,map_mul,map_ofNat]
    unfold Z V
    rw [map_mul C,map_ofNat]
    simp only [pow_succ,pow_zero,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,zero_mul,add_zero]
    linear_combination C m.b*P^3*hb
  obtain ⟨H,hH⟩ := m.mult
  change Z^7 = m.g * H at hH
  have he : m.g.im*U - C (7*m.b)*m.g.re*V = m.u^7*(-C m.c*H.im) := by
    have hi := congrArg QuadraticAlgebra.im (congrArg (star m.g * ·) hH)
    rw [← mul_assoc,mul_comm (star m.g) m.g,← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
      m.norm] at hi
    simp only [QuadraticAlgebra.im_mul,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,
      QuadraticAlgebra.algebraMap_im,QuadraticAlgebra.algebraMap_re,zero_mul,add_zero,hu,hv] at hi
    linear_combination -hi
  refine ⟨U,V,_,?_,?_,?_,he⟩
  · unfold U
    simp only [map_add,map_mul,map_pow,sp_C,m.bad,map_zero,zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 6 ≠ 0),mul_zero,zero_mul,add_zero]
  · unfold V
    simp only [map_add,map_mul,map_pow,sp_C,m.bad,hd0,map_zero,zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 4 ≠ 0),mul_zero,zero_mul,add_zero]
  have hl : (m.g.im*U - C (7*m.b)*m.g.re*V).natDegree ≤ 25 := by
    have hA := m.degRe
    have hB := m.degIm
    have h1 := m.adeg
    have hp : P.natDegree ≤ 5 := by unfold P; compute_degree!
    unfold U V
    compute_degree; omega
  by_cases hz : -C m.c*H.im = 0
  · simp [hz]
  have h0 : m.u ≠ 0 := fun h => m.prim (by rw [h,map_zero])
  rw [he,natDegree_mul (pow_ne_zero _ h0) hz,natDegree_pow,m.deg] at hl
  omega

theorem cancel {L : R[X]} {b : R} {U V W : R[X]} (hu : sp U = (sp m.a)^7)
    (hv : sp V = (sp m.a)^6) (hw : W.natDegree ≤ 11) (hL : L.natDegree ≤ 4)
    (he : L*U - C b*m.g.re*V = m.u^7*W) :
    sp L * sp m.a = C (loc b) * sp m.g.re := by
  have e := congrArg sp he
  rw [map_sub,map_mul,map_mul,map_mul,map_mul,sp_C,map_pow,hu,hv,
    show sp L*sp m.a^7 - C (loc b)*sp m.g.re*sp m.a^6 =
      (sp L*sp m.a-C (loc b)*sp m.g.re)*sp m.a^6 by ring] at e
  have hn : sp m.a ≠ 0 := m.ab.resolve_right (not_not.mpr m.bad)
  by_contra h
  have h0 := sub_ne_zero.mpr h
  have hW : sp W ≠ 0 := by
    intro hz
    exact mul_ne_zero h0 (pow_ne_zero 6 hn) (by rw [e,hz,mul_zero])
  have hd := congrArg natDegree e
  rw [natDegree_mul h0 (pow_ne_zero _ hn),natDegree_mul (pow_ne_zero _ m.prim) hW,
    natDegree_pow,natDegree_pow] at hd
  have h1 := (sp_deg W).trans hw
  have h2 := (sp_deg L).trans hL
  have h3 := (sp_deg m.g.re).trans m.degRe
  rcases m.shape with ⟨h4,h5⟩|⟨h4,h5⟩
  · omega
  · have hh : (sp L*sp m.a - C (loc b)*sp m.g.re).natDegree ≤ 7 := by
      apply (natDegree_sub_le ..).trans
      apply max_le
      · apply natDegree_mul_le.trans; omega
      · exact (natDegree_C_mul_le ..).trans h3
    omega
end Fermat75.Jets.Model
end

noncomputable section
namespace Fermat75.Jets.Model
open Polynomial
variable (m : Model)

include m in
theorem impossible : False := by
  obtain ⟨U,V,W,hU,hV,hW,h⟩ := m.expansion
  have ha := m.ab.resolve_right (not_not.mpr m.bad)
  have h0 := m.cancel hU hV hW m.degIm h
  rw [map_mul,m.bad,mul_zero,map_zero,zero_mul] at h0
  have hB := (mul_eq_zero.mp h0).resolve_right ha
  have hn := m.norm_red
  rw [hB,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hn
  have hA : sp m.g.re ≠ 0 := by
    intro e
    exact mul_ne_zero (mt C_eq_zero.mp m.cg) (pow_ne_zero _ m.prim)
      (by rw [← hn,e]; simp)
  have hdeg := congrArg natDegree hn
  rw [natDegree_pow,natDegree_C_mul m.cg,natDegree_pow] at hdeg
  have vanish (L : R[X]) (d : R) (hL : L.natDegree ≤ 4)
      (hd : sp L * sp m.a = C (loc d)*sp m.g.re) : loc d = 0 ∧ sp L = 0 := by
    by_cases he : loc d = 0
    · rw [he,map_zero,zero_mul] at hd
      exact ⟨he,(mul_eq_zero.mp hd).resolve_right ha⟩
    have hl : sp L ≠ 0 := fun h' => mul_ne_zero (mt C_eq_zero.mp he) hA
      (by rw [← hd,h',zero_mul])
    have ed := congrArg natDegree hd
    rw [natDegree_C_mul he,natDegree_mul hl ha] at ed
    have hle := (sp_deg L).trans hL
    rcases m.shape with ⟨e,f⟩|⟨e,f⟩ <;> omega
  have descend (n : ℕ) (d : R) (hd : ¬ Q^n ∣ d) (L W : R[X])
      (hL : L.natDegree ≤ 4) (hW : W.natDegree ≤ 11)
      (he : L*U - C d*m.g.re*V = m.u^7*W) : False := by
    induction n generalizing d L W with
    | zero => exact hd (by simp)
    | succ n ih =>
      obtain ⟨h1,h2⟩ := vanish L d hL (m.cancel hU hV hW hL he)
      have h3 := congrArg sp he
      rw [map_sub,map_mul,map_mul,map_mul,map_mul,map_pow,h2,sp_C,h1,map_zero,zero_mul,
        zero_mul,zero_mul,sub_zero] at h3
      obtain ⟨e,rfl⟩ := strip h1
      obtain ⟨l,rfl⟩ := poly_strip h2
      obtain ⟨w,rfl⟩ := poly_strip ((mul_eq_zero.mp h3.symm).resolve_left
        (pow_ne_zero _ m.prim))
      rw [natDegree_C_mul qne] at hL hW
      refine ih e (fun h => hd (by rw [pow_succ']; exact mul_dvd_mul_left _ h)) l w hL hW ?_
      apply mul_left_cancel₀ (mt C_eq_zero.mp qne)
      rw [map_mul] at he
      linear_combination he
  obtain ⟨n,hn⟩ := Jets.bound (mul_ne_zero seven_ne m.bn)
  exact descend n _ hn _ W m.degIm hW h

end Fermat75.Jets.Model

namespace Fermat75

/-- The residue characteristic seven calculation uses the bound on
the pole orders of a generator and the vanishing of the seventh
iterate of the derivative on the special fiber. -/
theorem d4_no_seven (P : Jac d4) (hp : (7:ℤ) • P = 0) : P = 0 := by
  obtain ⟨r,hr⟩ := Jets.relation [] P (by simp only [List.map_nil,List.sum_nil,zero_add]; exact_mod_cast hp)
  by_contra hn
  have h1 := r.positive (by rw [hr]; exact hn)
  have h2 := r.degree
  have h3 := r.not_linear
  obtain ⟨m⟩ := r.model (by by_contra h; apply h3; omega)
  exact m.impossible

end Fermat75
end
