import Conjectures.Goldbach.Anon16Fermat5p17.ANear
import Conjectures.Goldbach.Anon16Fermat5p17.AOverlap

section
/- Adapted from Anon16Fermat5p11.Part105 by bangbangcow. -/
namespace F517Half.Ideals
open Polynomial
noncomputable def sectionY (f r : ℚ[X]) : Curve f := ⟨-r,1⟩
noncomputable def pairIdeal (f u r : ℚ[X]) : Ideal (Curve f) :=
  Ideal.span {embed f u, sectionY f r}
end F517Half.Ideals

noncomputable section
namespace F517Half.CPole
open Polynomial F517Profile Ideals
open LocalTwo (B up down upP)
open COverlap (Good affine z)
open CLocalTwo (Integral Rational inc)

abbrev model : ℚ[X] := X^17 - C (-(5^17/4))
def v (l : B) := upP (C l * X^9) + C (390625/2:ℚ)
def I (p : B[X]) (l : B) : Ideal Rational := pairIdeal model (upP p) (v l)
def H (l : B) : Integral := ⟨-(C l*X^9),1⟩

theorem model_identity (l : B) : model - (v l)^2 =
    X^17+5^16-390625*C (up l)*X^9-(C (up l))^2*X^18 := by
  let s := C (390625/2:ℚ)
  have h2 : s+s=390625 := by unfold s; rw [←map_add,show (390625/2:ℚ)+390625/2=390625 by norm_num,map_ofNat]
  have hq : -C (-(5^17/4:ℚ)) - s^2 = 5^16 := by
    unfold s
    rw [←map_neg,←map_pow,←map_sub,show - -(5^17/4:ℚ) - (390625/2)^2 = 5^16 by norm_num,
      map_pow,map_ofNat]
  unfold model v
  rw [map_mul,map_pow,show upP X=X from Polynomial.map_X _,
    show upP (C l)=C (up l) from Polynomial.map_C _]
  change X^17-C (-(5^17/4:ℚ)) - (C (up l)*X^9+s)^2 = _
  linear_combination hq-C (up l)*X^9*h2

theorem model_dvd {p : B[X]} {t l c : B} (hc : IsUnit c)
    (he : (1-C t*X)*p = C c * (X^17+5^16-390625*C l*X^9-(C l)^2*X^18)) :
    upP p ∣ model - (v l)^2 := by
  have h := congrArg upP he
  simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,map_one,show upP X=X from Polynomial.map_X _,
    show upP (C l)=C (up l) from Polynomial.map_C _] at h
  rw [model_identity]
  apply ((hc.map C).map upP).dvd_mul_left.mp
  rw [←h]
  exact dvd_mul_left _ _

theorem good {p : B[X]} (hp : p.Monic) (l : B) : Good (I p l) := by
  refine ⟨p,hp,?_⟩
  have he : inc (affine p) = embed model (upP p) := by
    apply QuadraticAlgebra.ext
    · change upP p-CLocalTwo.shift*upP 0=upP p
      rw [map_zero,mul_zero,sub_zero]
    · exact map_zero _
  rw [he]
  exact Ideal.subset_span (by simp)

theorem H_mem (p : B[X]) (l : B) : H l ∈ (I p l).comap inc := by
  have he : inc (H l) = sectionY model (v l) := by
    apply QuadraticAlgebra.ext
    · change upP (-(C l*X^9)) - CLocalTwo.shift * upP 1 = -(v l)
      rw [map_neg,map_one,mul_one,CLocalTwo.shift,v];ring
    · exact map_one _
  rw [Ideal.mem_comap,he]
  exact Ideal.subset_span (by simp)

theorem H_close {l e : B} {k : ℕ} (he : l = 2^k*e) :
    H l = z + 2^k * affine (-(C e*X^9)) := by
  rw [←map_ofNat affine 2,←map_pow,←map_mul]
  apply QuadraticAlgebra.ext
  · change -(C l * X^9) = 0+2^k * -(C e * X^9)
    rw [he,map_mul,map_pow,map_ofNat];ring
  · change (1:B[X]) = 1+0
    rw [add_zero]

theorem base_full : Full down 17 base := by
  have h : base.map down = X^17+1 := by
    rw [base,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_ofNat,
      map_X,←map_ofNat (C : GoodTwo.K →+* GoodTwo.K[X]) 5,show (5:GoodTwo.K)=1 by decide,map_one,
      one_pow]
  unfold Full
  rw [h]
  exact ⟨fun he => by have hd := CLocalTwo.chartSeventeen;rw [he,natDegree_zero] at hd;omega,
    CLocalTwo.chartSeventeen⟩

theorem at_pole {x y : ℚ} (h : ¬∃ a : B, up a=x) (hy : y^2+390625*y=x^17+5^16) :
    ∃ k : ℕ, 0<k ∧ ∃ (p : B[X]) (l e : B), p.Monic ∧ p.natDegree=17 ∧ l=2^k*e ∧
      Perturb down k 17 8 p base ∧ Perturb down k (17*COverlap.exponent) 8 (p^COverlap.exponent) (base^COverlap.exponent) ∧
      Good (I p l) ∧ upP p ∣ model-(v l)^2 ∧
      z + 2^k * affine (-(C e*X^9)) ∈ (I p l).comap inc := by
  obtain ⟨t,l,w,ht,_,_,he,_,hw,htw,k,hk,e,he0,hl⟩ := pole_parameters h hy
  obtain ⟨c,hc,hm,hd,hg⟩ := normal ht hw he0 hl
  refine ⟨k,hk,C c*raw t l w,l,e,hm,hd,hl,hg,
    hg.odd_pow base_full hk (by decide) (r:=COverlap.exponent) COverlap.exponent_odd,good hm _,?_,?_⟩
  · apply model_dvd (t:=t) hc
    rw [mul_left_comm,cover htw he]
  · rw [← H_close hl]
    exact H_mem _ _

end F517Half.CPole
end
end

section
/- Adapted from Anon16Fermat5p11.Part107 by bangbangcow. -/
section
namespace F517Half.COverlap
open Polynomial CLocalTwo F517Profile
open LocalTwo (B upP up down downKer upInj)
noncomputable section

abbrev c17f := CPole.model
def pointP := Ideals.pointIdeal c17f 5 (1953125/2)

theorem inc_affine (p : B[X]) : inc (affine p)=Ideals.embed c17f (upP p) := by
  apply QuadraticAlgebra.ext
  · change upP p-CLocalTwo.shift*upP 0=upP p
    rw [map_zero,mul_zero,sub_zero]
  · exact map_zero _

def finiteI (x z : B) : Ideal Rational :=
  Ideals.pairIdeal c17f (upP (X-C x)) (C (up z+390625/2))

theorem finiteDiv {x z : B} (he : z^2+390625*z=x^17+5^16) :
    upP (X-C x) ∣ c17f - C (up z+390625/2)^2 := by
  have hh := congrArg up he
  rw [map_add,map_add,map_mul,map_pow,map_pow,map_pow,map_ofNat,map_ofNat] at hh
  change (X-C x : B[X]).map up ∣ _
  rw [Polynomial.map_sub,map_X,map_C,dvd_iff_isRoot,IsRoot.def,
    c17f,CPole.model,eval_sub,eval_sub,eval_pow,eval_X,eval_C,eval_pow,eval_C]
  linear_combination -hh

theorem finiteGood (x z : B) : Good (finiteI x z) := by
  refine ⟨X-C x,monic_X_sub_C _,?_⟩
  rw [inc_affine]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem finiteP : finiteI 5 781250 = pointP := by
  have hx : upP (X-C 5) = X-C 5 := by
    change (X-C 5 : B[X]).map up = _
    rw [Polynomial.map_sub,map_X,map_C,map_ofNat]
  have hz : up 781250+390625/2 = 1953125/2 := by rw [map_ofNat];norm_num
  rw [finiteI,hx,hz]
  rfl

theorem finiteVertical {x z : B} (he : z^2+390625*z=x^17+5^16) (hz : down z = 0) :
    x-5 ∣ z-781250 := by
  have hunit : IsUnit (z+1171875) := by
    apply unitLC
    rw [map_add,hz,map_ofNat,zero_add]
    decide
  apply hunit.dvd_mul_right.mp
  rw [show (z-781250)*(z+1171875) = x^17-5^17 by linear_combination he]
  exact sub_dvd_pow_sub_pow _ _ _

theorem finiteX (x z : B) : affine (X-C x) ∈ (finiteI x z).comap inc := by
  rw [Ideal.mem_comap,inc_affine]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem finiteZ (x z : B) : (⟨-C z,1⟩ : Integral) ∈ (finiteI x z).comap inc := by
  have he : inc (⟨-C z,1⟩ : Integral) = Ideals.sectionY c17f (C (up z+390625/2)) := by
    apply QuadraticAlgebra.ext
    · change upP (-C z)-CLocalTwo.shift*upP 1= -C (up z+390625/2)
      rw [map_one,mul_one,map_neg,CLocalTwo.shift,map_add,show upP (C z) = C (up z) from map_C _]
      ring
    · exact map_one _
  rw [Ideal.mem_comap,he]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))


theorem dyadic_finite {x z : B} (he : z^2+390625*z=x^17+5^16) (hn : x ≠ 5) :
    ∃ (k : ℕ) (u : B), 0 < k ∧ x = 5 + 2^k*u ∧ down u ≠ 0 := by
  have hh := congrArg down he
  rw [map_add,map_add,map_mul,map_pow,map_pow,map_pow,map_ofNat,map_ofNat] at hh
  have hf : ∀ a b : ZMod 2, b^2+390625*b=a^17+5^16 → a-5=0 := by decide
  have hdiv : 2 ∣ x-5 := downKer.mp (by rw [map_sub,map_ofNat]; exact hf _ _ hh)
  have hd : FiniteMultiplicity 2 (x-5) := by
    by_contra h
    unfold FiniteMultiplicity at h
    push Not at h
    have hm : x-5 ∈ ⨅ k : ℕ, Ideal.span {(2:B)}^k := by
      rw [Submodule.mem_iInf]
      intro k
      rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      cases k with
      | zero => simp
      | succ k => exact h k
    have hne : Ideal.span {(2:B)} ≠ ⊤ := by
      have hker : Ideal.span {(2:B)} = RingHom.ker down := by
        ext v
        rw [Ideal.mem_span_singleton,RingHom.mem_ker,downKer]
      rw [hker]
      exact RingHom.ker_ne_top down
    rw [Ideal.iInf_pow_eq_bot_of_isDomain _ hne,Submodule.mem_bot] at hm
    exact hn (sub_eq_zero.mp hm)
  obtain ⟨u,hu,ho⟩ := hd.exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity 2 (x-5),u,?_,by linear_combination hu,mt downKer.mp ho⟩
  apply Nat.pos_of_ne_zero
  intro e
  rw [e,pow_zero,one_mul] at hu
  exact ho (hu ▸ hdiv)

private theorem evalUp (p : B[X]) : (upP p).eval 5 = up (p.eval 5) := by
  have hh := eval_map_apply (p:=p) up (5:B)
  rw [map_ofNat] at hh
  exact hh

private theorem vanishP {t : Integral} (ht : t ∈ pointP.comap inc) :
    X-C 5 ∣ t.re+C 781250*t.im := by
  change inc t ∈ Ideal.span { (⟨(X-C 5),0⟩ : Rational),
    (⟨-(C (1953125/2)),1⟩ : Rational)} at ht
  obtain ⟨a,b,ha⟩ := Ideal.mem_span_pair.mp ht
  have hp := congrArg (fun w : Rational => w.re.eval 5+(1953125/2)*w.im.eval 5) ha
  change (_:ℚ) = (upP t.re-CLocalTwo.shift*upP t.im).eval 5+(1953125/2)*(upP t.im).eval 5 at hp
  simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul,CLocalTwo.shift,eval_add,eval_mul,eval_pow,eval_neg,
    eval_sub,eval_X,eval_zero,eval_one,eval_C,evalUp] at hp
  rw [dvd_iff_isRoot,IsRoot.def,eval_add,eval_mul,eval_C]
  apply upInj
  rw [map_add,map_mul,map_ofNat,map_zero]
  linear_combination -hp

private theorem contractionP : pointP.comap inc ≤
    Ideal.span {affine (X-C 5), (⟨-C 781250,1⟩ : Integral)} := by
  intro t ht
  obtain ⟨q,hq⟩ := vanishP ht
  refine Ideal.mem_span_pair.mpr ⟨affine q,affine t.im,?_⟩
  rw [mul_comm (affine q),←map_mul,←hq]
  apply QuadraticAlgebra.ext <;> simp [affine]; ring


theorem finite_lift {x z u : B} {k : ℕ} (he : z^2+390625*z=x^17+5^16) (hz : down z=0)
    (hx : x = 5 + 2^k*u) :
    pointP.comap inc ≤ (finiteI x z).comap inc ⊔ Ideal.span {(2:Integral)^k} := by
  have hu : x-5 = 2^k*u := by rw [hx,add_sub_cancel_left]
  obtain ⟨v,hv⟩ := finiteVertical he hz
  rw [hu,mul_assoc] at hv
  have hmem {a b c : B} (h : a-b = 2^k*c) :
      affine (C (a-b)) ∈ Ideal.span {(2:Integral)^k} := by
    rw [h,map_mul,map_pow,map_ofNat,map_mul,map_pow,map_ofNat]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  refine contractionP.trans (Ideal.span_le.mpr ?_)
  rintro t (rfl|ht)
  · refine Submodule.mem_sup.mpr ⟨_,finiteX x z,_,hmem hu,?_⟩
    rw [←map_add,map_sub]
    congr 1
    ring
  · rw [Set.mem_singleton_iff] at ht
    subst t
    refine Submodule.mem_sup.mpr ⟨_,finiteZ x z,_,hmem hv,?_⟩
    apply QuadraticAlgebra.ext <;> simp [affine]; ring

end
end F517Half.COverlap

end

section
namespace F517Half.Ideals
open Polynomial
noncomputable section

theorem pair_conj_le {f p v : ℚ[X]} (h : p ∣ f-v^2) :
    pairIdeal f p v * Ideal.map (conjugate f) (pairIdeal f p v) ≤ Ideal.span {embed f p} := by
  have h1 : conjugate f (embed f p) = embed f p := (conjugate f).commutes _
  have hn : QuadraticAlgebra.norm (sectionY f v) = v^2-f := by
    rw [QuadraticAlgebra.norm_def]
    change (-v)*(-v)+0*(-v)*1-f*1*1=_
    ring
  unfold pairIdeal
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,h1,Ideal.span_pair_mul_span_pair,
      Ideal.span_le]
  intro x hx
  rw [SetLike.mem_coe,Ideal.mem_span_singleton]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact dvd_mul_right _ _
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _
  · change embed f p ∣ sectionY f v * star (sectionY f v)
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,hn]
    exact map_dvd (embed f) (dvd_sub_comm.mp h)

theorem separableTriple {f u g v : ℚ[X]} (hsep : IsCoprime f (derivative f))
    (hf : f=v^2+u*g) : ∃ a b c : ℚ[X], a*u+b*g+c*v=1 := by
  obtain ⟨p,q,h⟩ := hsep
  rw [hf] at h
  simp only [map_add,derivative_mul,derivative_pow,Nat.cast_ofNat,map_ofNat] at h
  exact ⟨p*g+q*derivative g, q*derivative u,p*v+2*q*derivative v,by linear_combination h⟩

theorem pair_conj {f p v : ℚ[X]} (hs : IsCoprime f (derivative f)) (h : p ∣ f-v^2) :
    pairIdeal f p v * Ideal.map (conjugate f) (pairIdeal f p v) = Ideal.span {embed f p} := by
  refine le_antisymm (pair_conj_le h) ?_
  obtain ⟨g,hg⟩ := h
  obtain ⟨a,b,c,he⟩ := separableTriple hs (show f=v^2+p*g by linear_combination hg)
  let φ := embed f
  let r := sectionY f v
  let s := conjugate f r
  let J := pairIdeal f p v
  let K := J.map (conjugate f)
  let P := J*K
  have h1 : conjugate f (φ p) = φ p := (conjugate f).commutes _
  have h2 : r*s = φ (-(p*g)) := by
    change sectionY f v * star (sectionY f v) = _
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    change φ (QuadraticAlgebra.norm (sectionY f v)) = _
    rw [QuadraticAlgebra.norm_def]
    congr 1
    change (-v)*(-v)+0*(-v)*1-f*1*1=_
    linear_combination -hg
  have h3 : r+s=φ (-(2*v)) := by
    change (⟨-v,1⟩ : Curve f)+star (⟨-v,1⟩ : Curve f) = (⟨-(2*v),0⟩ : Curve f)
    rw [QuadraticAlgebra.star_mk]
    apply QuadraticAlgebra.ext <;> simp; ring
  have hp : φ p ∈ J := Ideal.subset_span (by simp [φ])
  have hr : r ∈ J := Ideal.subset_span (by simp [r])
  have hq : φ p ∈ K := h1 ▸ Ideal.mem_map_of_mem (conjugate f) hp
  have hs' : s ∈ K := Ideal.mem_map_of_mem (conjugate f) hr
  have hpp : φ p*φ p ∈ P := Ideal.mul_mem_mul hp hq
  have hpg : φ p*φ g ∈ P := by
    have h' : r*s ∈ P := Ideal.mul_mem_mul hr hs'
    rwa [h2,map_neg,map_mul,neg_mem_iff] at h'
  have hv : φ p*φ (2*v) ∈ P := by
    have h' : φ p*(r+s) ∈ P := by
      rw [mul_add,mul_comm (φ p) r]
      exact P.add_mem (Ideal.mul_mem_mul hr hq) (Ideal.mul_mem_mul hp hs')
    rwa [h3,map_neg,mul_neg,neg_mem_iff] at h'
  have h2u : IsUnit (2:ℚ[X]) := by
    convert (isUnit_iff_ne_zero.mpr (show (2:ℚ) ≠ 0 by norm_num)).map (C : ℚ →+* ℚ[X]) using 1
    rw [map_ofNat]
  obtain ⟨d,hd⟩ := (h2u.map φ).exists_left_inv
  have he' := congrArg φ he
  simp only [map_add,map_mul,map_one] at he'
  rw [Ideal.span_singleton_le_iff_mem]
  change φ p ∈ P
  rw [show φ p = φ a*(φ p*φ p)+φ b*(φ p*φ g)+(φ c*d)*(φ p*φ (2*v)) by
    rw [map_mul]
    linear_combination -φ p*he' - φ c*φ p*φ v*hd]
  exact P.add_mem (P.add_mem (P.mul_mem_left _ hpp) (P.mul_mem_left _ hpg))
    (P.mul_mem_left _ hv)
end
end F517Half.Ideals

namespace F517Half.COverlap
open Polynomial Ideals CLocalTwo
open LocalTwo (B upP up down downKer upInj)
noncomputable section

theorem sep11 : IsCoprime c17f (derivative c17f) := by
  let a := C (4/5^17:ℚ)
  have ha : a * C (-(5^17/4:ℚ)) = -1 := by
    unfold a
    rw [←map_mul,show (4/5^17:ℚ)* -(5^17/4)= -1 by norm_num,map_neg,map_one]
  have hb : C (1/17:ℚ)*17=1 := by
    rw [←map_ofNat (C : ℚ →+* ℚ[X]) 17,←map_mul,show (1/17:ℚ)*17=1 by norm_num,map_one]
  refine ⟨a,-a*X*C (1/17:ℚ),?_⟩
  simp only [c17f,CPole.model,map_sub,derivative_C,sub_zero,derivative_X_pow,Nat.cast_ofNat,map_ofNat]
  linear_combination -ha - a*X^17*hb

def Pinned (I : Ideal Rational) (p : B[X]) :=
  I * I.map (conjugate c17f) = Ideal.span {inc (affine p)}

theorem pin_pair {p : B[X]} {v : ℚ[X]} (h : upP p ∣ c17f-v^2) :
    Pinned (pairIdeal c17f (upP p) v) p := by
  rw [Pinned,inc_affine]; exact pair_conj sep11 h

theorem Pinned.mul {I J : Ideal Rational} {p q : B[X]} (hi : Pinned I p) (hj : Pinned J q) :
    Pinned (I*J) (p*q) := by
  rw [Pinned,Ideal.map_mul,mul_mul_mul_comm,hi,hj,Ideal.span_singleton_mul_span_singleton,
    map_mul,map_mul]

theorem doubleBar (I : Ideal Rational) : (I.map (conjugate c17f)).map (conjugate c17f)=I := by
  let c := (conjugate c17f).toRingEquiv.toRingHom
  change (I.map c).map c = I
  rw [Ideal.map_map]
  have he : (conjugate c17f).toRingEquiv.toRingHom.comp
      (conjugate c17f).toRingEquiv.toRingHom = RingHom.id Rational := by
    apply RingHom.ext; intro t
    exact star_star t
  change c.comp c = RingHom.id Rational at he
  rw [he,Ideal.map_id]

theorem Pinned.conj {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) :
    Pinned (I.map (conjugate c17f)) p := by
  rw [Pinned,doubleBar,mul_comm];exact hi

theorem Pinned.good {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) (hp : p.Monic) :
    Good I := by
  refine ⟨p,hp,?_⟩
  have h : inc (affine p) ∈ I*I.map (conjugate c17f) := by
    rw [hi];exact Ideal.subset_span (by simp)
  exact Ideal.mul_le_left h

end
end F517Half.COverlap

end
end
