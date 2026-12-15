import Conjectures.Goldbach.Anon16Fermat5p47.Part4Charts
import Conjectures.Goldbach.Anon16Fermat5p47.Part5RamifiedCharts

/- Degree 47 adaptation of quietsmile’s Anon16Fermat5p29 and bangbangcow’s Anon16Fermat5p11. -/

/- Adapted from Part105. -/
namespace F547Half.Ideals
open F511Half.Ideals
open Polynomial
noncomputable def sectionY (f r : ℚ[X]) : Curve f := ⟨-r,1⟩
noncomputable def pairIdeal (f u r : ℚ[X]) : Ideal (Curve f) :=
  Ideal.span {embed f u, sectionY f r}
end F547Half.Ideals

noncomputable section
namespace F547Half.CPole
open Polynomial F547Profile Ideals
open F511Half.Ideals
open LocalTwo (B up down upP)
open COverlap (Good affine z)
open CLocalTwo (Integral Rational inc)

abbrev model : ℚ[X] := X^47 - C (-(5^47/4))
def v (l : B) := upP (C l * X^24) + C (11920928955078125/2:ℚ)
def I (p : B[X]) (l : B) : Ideal Rational := pairIdeal model (upP p) (v l)
def H (l : B) : Integral := ⟨-(C l*X^24),1⟩

theorem model_identity (l : B) : model - (v l)^2 =
    X^47+5^46-11920928955078125*C (up l)*X^24-(C (up l))^2*X^48 := by
  let s := C (11920928955078125/2:ℚ)
  have h2 : s+s=11920928955078125 := by unfold s; rw [←map_add,show (11920928955078125/2:ℚ)+11920928955078125/2=11920928955078125 by norm_num,map_ofNat]
  have hq : -C (-(5^47/4:ℚ)) - s^2 = 5^46 := by
    unfold s
    rw [←map_neg,←map_pow,←map_sub,show - -(5^47/4:ℚ) - (11920928955078125/2)^2 = 5^46 by norm_num,
      map_pow,map_ofNat]
  unfold model v
  rw [map_mul,map_pow,show upP X=X from Polynomial.map_X _,
    show upP (C l)=C (up l) from Polynomial.map_C _]
  change X^47-C (-(5^47/4:ℚ)) - (C (up l)*X^24+s)^2 = _
  linear_combination hq-C (up l)*X^24*h2

theorem model_dvd {p : B[X]} {t l c : B} (hc : IsUnit c)
    (he : (1-C t*X)*p = C c * (X^47+5^46-11920928955078125*C l*X^24-(C l)^2*X^48)) :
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
    · change upP (-(C l*X^24)) - CLocalTwo.shift * upP 1 = -(v l)
      rw [map_neg,map_one,mul_one,CLocalTwo.shift,v];ring
    · exact map_one _
  rw [Ideal.mem_comap,he]
  exact Ideal.subset_span (by simp)

theorem H_close {l e : B} {k : ℕ} (he : l = 2^k*e) :
    H l = z + 2^k * affine (-(C e*X^24)) := by
  rw [←map_ofNat affine 2,←map_pow,←map_mul]
  apply QuadraticAlgebra.ext
  · change -(C l * X^24) = 0+2^k * -(C e * X^24)
    rw [he,map_mul,map_pow,map_ofNat];ring
  · change (1:B[X]) = 1+0
    rw [add_zero]

theorem base_full : Full down 47 base := by
  have h : base.map down = X^47+1 := by
    rw [base,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_ofNat,
      map_X,←map_ofNat (C : GoodTwo.K →+* GoodTwo.K[X]) 5,show (5:GoodTwo.K)=1 by decide,map_one,
      one_pow]
  unfold Full
  rw [h]
  exact ⟨fun he => by have hd := CLocalTwo.chartTwentyThree;rw [he,natDegree_zero] at hd;omega,
    CLocalTwo.chartTwentyThree⟩

theorem at_pole {x y : ℚ} (h : ¬∃ a : B, up a=x) (hy : y^2+11920928955078125*y=x^47+5^46) :
    ∃ k : ℕ, 0<k ∧ ∃ (p : B[X]) (l e : B), p.Monic ∧ p.natDegree=47 ∧ l=2^k*e ∧
      Perturb down k 47 23 p base ∧ Perturb down k (47*COverlap.exponent) 23 (p^COverlap.exponent) (base^COverlap.exponent) ∧
      Good (I p l) ∧ upP p ∣ model-(v l)^2 ∧
      z + 2^k * affine (-(C e*X^24)) ∈ (I p l).comap inc := by
  obtain ⟨t,l,w,ht,_,_,he,_,hw,htw,k,hk,e,he0,hl⟩ := pole_parameters h hy
  obtain ⟨c,hc,hm,hd,hg⟩ := normal ht hw he0 hl
  refine ⟨k,hk,C c*raw t l w,l,e,hm,hd,hl,hg,
    hg.odd_pow base_full hk (by decide) (r:=COverlap.exponent) COverlap.exponent_odd,good hm _,?_,?_⟩
  · apply model_dvd (t:=t) hc
    rw [mul_left_comm,cover htw he]
  · rw [← H_close hl]
    exact H_mem _ _

end F547Half.CPole
end

/- Adapted from Part107. -/
section
namespace F547Half.COverlap
open Polynomial CLocalTwo F547Profile
open LocalTwo (B upP up down downKer upInj)
noncomputable section

abbrev c47f := CPole.model
def pointP := F511Half.Ideals.pointIdeal c47f 5 (59604644775390625/2)

theorem inc_affine (p : B[X]) : inc (affine p)=F511Half.Ideals.embed c47f (upP p) := by
  apply QuadraticAlgebra.ext
  · change upP p-CLocalTwo.shift*upP 0=upP p
    rw [map_zero,mul_zero,sub_zero]
  · exact map_zero _

def finiteI (x z : B) : Ideal Rational :=
  Ideals.pairIdeal c47f (upP (X-C x)) (C (up z+11920928955078125/2))

theorem finiteDiv {x z : B} (he : z^2+11920928955078125*z=x^47+5^46) :
    upP (X-C x) ∣ c47f - C (up z+11920928955078125/2)^2 := by
  have hh := congrArg up he
  rw [map_add,map_add,map_mul,map_pow,map_pow,map_pow,map_ofNat,map_ofNat] at hh
  change (X-C x : B[X]).map up ∣ _
  rw [Polynomial.map_sub,map_X,map_C,dvd_iff_isRoot,IsRoot.def,
    c47f,CPole.model,eval_sub,eval_sub,eval_pow,eval_X,eval_C,eval_pow,eval_C]
  linear_combination -hh

theorem finiteGood (x z : B) : Good (finiteI x z) := by
  refine ⟨X-C x,monic_X_sub_C _,?_⟩
  rw [inc_affine]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem finiteP : finiteI 5 23841857910156250 = pointP := by
  have hx : upP (X-C 5) = X-C 5 := by
    change (X-C 5 : B[X]).map up = _
    rw [Polynomial.map_sub,map_X,map_C,map_ofNat]
  have hz : up 23841857910156250+11920928955078125/2 = 59604644775390625/2 := by rw [map_ofNat];norm_num
  rw [finiteI,hx,hz]
  rfl

theorem finiteVertical {x z : B} (he : z^2+11920928955078125*z=x^47+5^46) (hz : down z = 0) :
    x-5 ∣ z-23841857910156250 := by
  have hunit : IsUnit (z+35762786865234375) := by
    apply unitLC
    rw [map_add,hz,map_ofNat,zero_add]
    decide
  apply hunit.dvd_mul_right.mp
  rw [show (z-23841857910156250)*(z+35762786865234375) = x^47-5^47 by linear_combination he]
  exact sub_dvd_pow_sub_pow _ _ _

theorem finiteX (x z : B) : affine (X-C x) ∈ (finiteI x z).comap inc := by
  rw [Ideal.mem_comap,inc_affine]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem finiteZ (x z : B) : (⟨-C z,1⟩ : Integral) ∈ (finiteI x z).comap inc := by
  have he : inc (⟨-C z,1⟩ : Integral) = Ideals.sectionY c47f (C (up z+11920928955078125/2)) := by
    apply QuadraticAlgebra.ext
    · change upP (-C z)-CLocalTwo.shift*upP 1= -C (up z+11920928955078125/2)
      rw [map_one,mul_one,map_neg,CLocalTwo.shift,map_add,show upP (C z) = C (up z) from map_C _]
      ring
    · exact map_one _
  rw [Ideal.mem_comap,he]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))


theorem dyadic_finite {x z : B} (he : z^2+11920928955078125*z=x^47+5^46) (hn : x ≠ 5) :
    ∃ (k : ℕ) (u : B), 0 < k ∧ x = 5 + 2^k*u ∧ down u ≠ 0 := by
  have hh := congrArg down he
  rw [map_add,map_add,map_mul,map_pow,map_pow,map_pow,map_ofNat,map_ofNat] at hh
  have hf : ∀ a b : ZMod 2, b^2+11920928955078125*b=a^47+5^46 → a-5=0 := by decide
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
    X-C 5 ∣ t.re+C 23841857910156250*t.im := by
  change inc t ∈ Ideal.span { (⟨(X-C 5),0⟩ : Rational),
    (⟨-(C (59604644775390625/2)),1⟩ : Rational)} at ht
  obtain ⟨a,b,ha⟩ := Ideal.mem_span_pair.mp ht
  have hp := congrArg (fun w : Rational => w.re.eval 5+(59604644775390625/2)*w.im.eval 5) ha
  change (_:ℚ) = (upP t.re-CLocalTwo.shift*upP t.im).eval 5+(59604644775390625/2)*(upP t.im).eval 5 at hp
  simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul,CLocalTwo.shift,eval_add,eval_mul,eval_pow,eval_neg,
    eval_sub,eval_X,eval_zero,eval_one,eval_C,evalUp] at hp
  rw [dvd_iff_isRoot,IsRoot.def,eval_add,eval_mul,eval_C]
  apply upInj
  rw [map_add,map_mul,map_ofNat,map_zero]
  linear_combination -hp

private theorem contractionP : pointP.comap inc ≤
    Ideal.span {affine (X-C 5), (⟨-C 23841857910156250,1⟩ : Integral)} := by
  intro t ht
  obtain ⟨q,hq⟩ := vanishP ht
  refine Ideal.mem_span_pair.mpr ⟨affine q,affine t.im,?_⟩
  rw [mul_comm (affine q),←map_mul,←hq]
  apply QuadraticAlgebra.ext <;> simp [affine]; ring


theorem finite_lift {x z u : B} {k : ℕ} (he : z^2+11920928955078125*z=x^47+5^46) (hz : down z=0)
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
end F547Half.COverlap

end

section
namespace F547Half.Ideals
open F511Half.Ideals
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
end F547Half.Ideals

namespace F547Half.COverlap
open Polynomial Ideals CLocalTwo
open F511Half.Ideals
open LocalTwo (B upP up down downKer upInj)
noncomputable section

theorem sep47 : IsCoprime c47f (derivative c47f) := by
  let a := C (4/5^47:ℚ)
  have ha : a * C (-(5^47/4:ℚ)) = -1 := by
    unfold a
    rw [←map_mul,show (4/5^47:ℚ)* -(5^47/4)= -1 by norm_num,map_neg,map_one]
  have hb : C (1/47:ℚ)*47=1 := by
    rw [←map_ofNat (C : ℚ →+* ℚ[X]) 47,←map_mul,show (1/47:ℚ)*47=1 by norm_num,map_one]
  refine ⟨a,-a*X*C (1/47:ℚ),?_⟩
  simp only [c47f,CPole.model,map_sub,derivative_C,sub_zero,derivative_X_pow,Nat.cast_ofNat,map_ofNat]
  linear_combination -ha - a*X^47*hb

def Pinned (I : Ideal Rational) (p : B[X]) :=
  I * I.map (conjugate c47f) = Ideal.span {inc (affine p)}

theorem pin_pair {p : B[X]} {v : ℚ[X]} (h : upP p ∣ c47f-v^2) :
    Pinned (pairIdeal c47f (upP p) v) p := by
  rw [Pinned,inc_affine]; exact pair_conj sep47 h

theorem Pinned.mul {I J : Ideal Rational} {p q : B[X]} (hi : Pinned I p) (hj : Pinned J q) :
    Pinned (I*J) (p*q) := by
  rw [Pinned,Ideal.map_mul,mul_mul_mul_comm,hi,hj,Ideal.span_singleton_mul_span_singleton,
    map_mul,map_mul]

theorem doubleBar (I : Ideal Rational) : (I.map (conjugate c47f)).map (conjugate c47f)=I := by
  let c := (conjugate c47f).toRingEquiv.toRingHom
  change (I.map c).map c = I
  rw [Ideal.map_map]
  have he : (conjugate c47f).toRingEquiv.toRingHom.comp
      (conjugate c47f).toRingEquiv.toRingHom = RingHom.id Rational := by
    apply RingHom.ext; intro t
    exact star_star t
  change c.comp c = RingHom.id Rational at he
  rw [he,Ideal.map_id]

theorem Pinned.conj {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) :
    Pinned (I.map (conjugate c47f)) p := by
  rw [Pinned,doubleBar,mul_comm];exact hi

theorem Pinned.good {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) (hp : p.Monic) :
    Good I := by
  refine ⟨p,hp,?_⟩
  have h : inc (affine p) ∈ I*I.map (conjugate c47f) := by
    rw [hi];exact Ideal.subset_span (by simp)
  exact Ideal.mul_le_left h

end
end F547Half.COverlap

end

/- Adapted from Part110. -/
namespace F547Half.COverlap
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
    (((I.map (F511Half.Ideals.conjugate c47f)).comap inc).map red) =
      ((I.comap inc).map red).map barFiber := by
  apply Ideal.ext
  intro y
  rw [Ideal.mem_map_iff_of_surjective _ redSurj,
    Ideal.mem_map_iff_of_surjective _ barFiber.surjective]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [Ideal.mem_comap,Ideal.mem_map_iff_of_surjective _
      (F511Half.Ideals.conjugate c47f).surjective] at hx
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
    exact Ideal.mem_map_of_mem (F511Half.Ideals.conjugate c47f) (show inc x ∈ I from hx)

theorem affineRed (p : B[X]) :
    red (affine p) = algebraMap K[X] Fiber (p.map down) := by
  apply QuadraticAlgebra.ext
  · change downP p - 0*downP 0 = downP p
    rw [zero_mul,sub_zero]
  · exact map_zero downP

theorem pin_fiber {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) (hp : p.Monic)
    {g : Fiber} (hg : ((I.comap inc).map CLocalTwo.red)^exponent=Ideal.span {g}) :
    g.norm=(p.map down)^exponent := by
  let _ := ASDomain chartTwentyThree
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
end F547Half.COverlap

/- Adapted from Part111. -/
namespace F547Half.COverlap
open Polynomial Ideals CLocalTwo F547Profile
open F511Half.Ideals
open LocalTwo (B upP up down downKer upInj)
noncomputable section

def Origin (I : Ideal Rational) (p : B[X]) (H : Integral) (k d i : ℕ) :=
  0<k ∧ (i=1 ∨ i=23) ∧ p.Monic ∧ p.natDegree=d ∧ Pinned I p ∧
    Near (I.comap inc) k H ∧ H.norm.natDegree=d ∧ IsUnit (H.norm.coeff d) ∧
    Perturb down k d i (C (H.norm.coeff d)*p) H.norm ∧
    (i = 1 → d = 2 ∧ H.norm = (X-C 5)*(X-C 5) ∧ p.eval 5 = 0)

theorem pinP : Pinned pointP (X-C 5) := by
  rw [←finiteP]
  exact pin_pair (finiteDiv (by norm_num))

theorem finite_near {x y u : B} {k : ℕ} (he : y^2+11920928955078125*y=x^47+5^46) (hz : down y=0)
    (hx : x = 5 + 2^k*u) :
    Near ((finiteI x y * pointP.map (conjugate c47f)).comap inc) k (affine (X-C 5)) := by
  have hx' := finite_lift he hz hx
  let J := pointP.map (conjugate c47f)
  have hh : (pointP*J).comap inc ≤ (finiteI x y * J).comap inc ⊔ Ideal.span {(2:Integral)^k} := by
    rw [contractMul,contractMul]
    refine le_trans (Ideal.mul_mono hx' le_rfl) ?_
    rw [Ideal.sup_mul]
    exact sup_le le_sup_left (Ideal.mul_le_left.trans le_sup_right)
  have hf : affine (X-C 5) ∈ (pointP*J).comap inc := by
    rw [Ideal.mem_comap,show pointP*J = _ from pinP]
    exact Ideal.subset_span (by simp)
  obtain ⟨t,ht,r,hr,he'⟩ := Submodule.mem_sup.mp (hh hf)
  obtain ⟨e,hd⟩ := Ideal.mem_span_singleton.mp hr
  exact ⟨t,ht,e,by rw [←he',hd]⟩

theorem finite_origin {x y : B} (he : y^2+11920928955078125*y=x^47+5^46)
    (hz : down y=0) (hn : x ≠ 5) :
    ∃ k, Origin (finiteI x y * pointP.map (conjugate c47f))
      ((X-C x)*(X-C 5)) (affine (X-C 5)) k 2 1 := by
  obtain ⟨k,u,hk,hx,hu⟩ := dyadic_finite he hn
  have hp : Pinned (finiteI x y) (X-C x) := pin_pair (finiteDiv he)
  have hct : ∀ a : B, ((X-C a)*(X-C (5:B))).natDegree=2 := by
    intro a
    rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
      natDegree_X_sub_C,natDegree_X_sub_C]
  have hnorm : (affine (X-C 5)).norm = (X-C 5)*(X-C 5) := by
    rw [QuadraticAlgebra.norm_def]
    change (X-C 5)*(X-C 5)+(-11920928955078125)*(X-C 5)*0-(X^47+5^46)*0*0 = (_:B[X])
    ring
  have hm : (affine (X-C 5)).norm.coeff 2=1 := by
    rw [hnorm,←hct 5,coeff_natDegree]
    exact ((monic_X_sub_C _).mul (monic_X_sub_C _)).leadingCoeff
  refine ⟨k,hk,Or.inl rfl,(monic_X_sub_C _).mul (monic_X_sub_C _),hct _,hp.mul pinP.conj,
    finite_near he hz hx,by rw [hnorm,hct],by rw [hm];exact isUnit_one,?_,fun _ => ⟨rfl,hnorm,by simp⟩⟩
  rw [hm,map_one,one_mul,hnorm]
  have hq : Perturb down k 1 1 (X-C x) (X-C 5) := by
    refine ⟨C (-u),?_,?_,?_⟩
    · rw [hx,map_add,map_mul,map_pow,map_ofNat (C : B →+* B[X]) 2,map_neg];ring
    · rw [map_C,map_neg];exact C_ne_zero.mpr (neg_ne_zero.mpr hu)
    · rw [map_C,natDegree_C]
  exact hq.mul_right (m:=1) (by
    unfold Full
    rw [Polynomial.map_sub,map_X,map_C]
    exact ⟨(monic_X_sub_C _).ne_zero,natDegree_X_sub_C _⟩)

theorem pole_origin {x y : ℚ} (h : ¬∃ a : B, up a=x) (hy : y^2+11920928955078125*y=x^47+5^46) :
    ∃ (I : Ideal Rational) (p : B[X]) (k : ℕ), Origin I p z k 47 23 := by
  obtain ⟨k,hk,p,l,e,hm,hd,_,hg,_,_,hv,hnear⟩ := CPole.at_pole h hy
  have hn : z.norm = -CPole.base := by
    rw [QuadraticAlgebra.norm_def]
    change 0*0+(-11920928955078125)*0*1-(X^47+5^46)*1*1 = -(X^47+5^46:B[X])
    ring
  have hc : z.norm.coeff 47 = -1 := by rw [hn,coeff_neg,CPole.base_coeff]
  refine ⟨CPole.I p l,p,k,hk,Or.inr rfl,hm,hd,pin_pair hv,
    ⟨_,hnear,-affine (-(C e*X^24)),by ring⟩,?_,?_,?_,by intro hbad;omega⟩
  · rw [hn,natDegree_neg,CPole.base,←map_ofNat (C : B →+* B[X]) 5,←map_pow,
      natDegree_X_pow_add_C]
  · rw [hc];exact isUnit_one.neg
  · have ne : C (-1:B)*p = -p := by rw [map_neg,map_one];ring
    rw [hc,ne,hn]
    obtain ⟨E,he,hE,hD⟩ := hg
    refine ⟨-E,by rw [he];ring,?_,?_⟩
    · rw [Polynomial.map_neg];exact neg_ne_zero.mpr hE
    · rw [Polynomial.map_neg,natDegree_neg,hD]

theorem integral_y {x : B} {y : ℚ} (hy : y^2+11920928955078125*y=(up x)^47+5^46) :
    ∃ l : B, up l=y ∧ l^2+11920928955078125*l=x^47+5^46 := by
  rcases CPole.unit_or_den y with ⟨l,hl⟩|⟨n,hn,a,ha,heq⟩
  · refine ⟨l,hl,upInj ?_⟩
    simpa only [map_add,map_pow,map_mul,map_ofNat,hl] using hy
  · have hu : a^2+11920928955078125*a*2^n=(x^47+5^46)*(2^n)^2 := by
      apply upInj
      simp only [map_add,map_mul,map_pow,map_ofNat,←heq]
      linear_combination (2^n)^2*hy
    have hd := congrArg down hu
    simp only [map_pow,map_mul,map_add,map_ofNat,show (2:GoodTwo.K)=0 by decide,zero_pow hn.ne',
      zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hd
    exact False.elim (pow_ne_zero 2 ha hd)

theorem origin_model {x y : ℚ} (hy : y^2+11920928955078125*y=x^47+5^46) (hn : x ≠ 5) :
    ∃ I p H k d i, Origin I p H k d i := by
  by_cases hx : ∃ a : B, up a=x
  · obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,_,he⟩ := integral_y hy
    have ha : a ≠ 5 := by rintro rfl;exact hn (map_ofNat up _)
    have hc : ∃ t : B, t^2+11920928955078125*t=a^47+5^46 ∧ down t=0 := by
      by_cases hb : down b=0
      · exact ⟨b,he,hb⟩
      · refine ⟨-11920928955078125-b,by linear_combination he,?_⟩
        rw [map_sub,map_neg,map_ofNat]
        exact (by decide : ∀ t : GoodTwo.K, t ≠ 0 → -11920928955078125-t=0) _ hb
    obtain ⟨t,ht,h0⟩ := hc
    obtain ⟨k,hk⟩ := finite_origin ht h0 ha
    exact ⟨_,_,_,k,2,1,hk⟩
  · obtain ⟨I,p,k,hk⟩ := pole_origin hx hy
    exact ⟨I,p,z,k,47,23,hk⟩

theorem origin_of_C47 {x y : ℚ} (hy : 5*y^2=4*x^47+1) (hn : x ≠ 1) :
    ∃ I p H k d i, Origin I p H k d i := by
  apply origin_model (x:=5*x) (y:=(5^24*y-5^23)/2)
  · linear_combination (5^47/4)*hy
  · intro he;apply hn;linarith

end
end F547Half.COverlap

/- Adapted from Part112. -/
section
namespace F547Half.COverlap
open Polynomial GoodTwo CLocalTwo F547BoundedPole F547Profile
open LocalTwo (B down downP downSurj up upP upInj translate)
noncomputable section
local instance : CharZero B := baseZero
local instance : Algebra Integral Rational := chartAlgebra

theorem polyDiv {d : B[X]} (hd : d.Monic) (t e : B[X]) (m : ℕ) :
    (d*t+2^m*e) /ₘ d=t+2^m*(e /ₘ d) := by
  rw [add_divByMonic,mul_divByMonic_cancel_left t hd,
    ←map_ofNat (C : B →+* B[X]) 2,←map_pow, C_mul',C_mul',smul_divByMonic]


theorem qaDiv {d : B[X]} (hd : d.Monic) (t e : Integral) (m : ℕ) :
    let w := affine d*t+2^m*e
    ∃ r : Integral,
      (t+2^m*r).re=w.re /ₘ d ∧ (t+2^m*r).im=w.im /ₘ d := by
  refine ⟨⟨e.re /ₘ d,e.im /ₘ d⟩,?_,?_⟩
  · rw [←map_ofNat affine 2,←map_pow]
    change t.re + (2^m * (e.re /ₘ d)+(X^47+5^46)*0*(e.im /ₘ d))=
      ((d*t.re+(X^47+5^46)*0*t.im)+(2^m*e.re+(X^47+5^46)*0*e.im)) /ₘ d
    simp only [mul_zero,zero_mul,add_zero]
    exact (polyDiv hd t.re e.re m).symm
  · rw [←map_ofNat affine 2,←map_pow]
    change t.im + (2^m*(e.im /ₘ d)+0*(e.re /ₘ d)+(-11920928955078125)*0*(e.im /ₘ d))=
      ((d*t.im+0*t.re+(-11920928955078125)*0*t.im)+(2^m*e.im+0*e.re+(-11920928955078125)*0*e.im)) /ₘ d
    simp only [mul_zero,zero_mul,add_zero]
    exact (polyDiv hd t.im e.im m).symm

theorem exactDivision {u w t e : Integral} {m M : ℕ} (hm : 0 < m) (hw : CLocalTwo.red w ≠ 0)
    (hu : IsUnit u.norm.leadingCoeff) (he : w=u*t+2^m*e)
    (hN : w.norm.natDegree ≤ M+u.norm.natDegree) :
    ∃ k : Integral, CLocalTwo.red k ≠ 0 ∧ k.norm.natDegree ≤ M ∧ ∃ d, k=t+2^m*d := by
  obtain ⟨c,hc⟩ := hu.exists_right_inv
  let D := u.norm * C c
  have hD : D.Monic := by rw [Monic.def,leadingCoeff_mul,leadingCoeff_C,hc]
  have hc' : C c ≠ 0 := fun h => hD.ne_zero (by unfold D; rw [h,mul_zero])
  have hn' : u.norm ≠ 0 := fun h => hD.ne_zero (by unfold D; rw [h,zero_mul])
  have hdeg : D.natDegree = u.norm.natDegree := by rw [natDegree_mul hn' hc',natDegree_C,add_zero]
  let v := star u*affine (C c)
  have hdeg' : v.norm.natDegree ≤ u.norm.natDegree := by
    unfold v affine
    rw [map_mul,QuadraticAlgebra.norm_star,QuadraticAlgebra.norm_algebraMap]
    have hb := natDegree_mul_le (p:=u.norm) (q:=(C c)^2)
    rw [natDegree_pow,natDegree_C] at hb
    omega
  have hv : w*v=affine D*t+2^m*(e*v) := by
    have hstar : u*star u=affine u.norm := (QuadraticAlgebra.algebraMap_norm_eq_mul_star u).symm
    rw [he]
    unfold D v
    rw [map_mul,←hstar];ring
  have hwv : Bounded (M+2*D.natDegree) (w*v).re (w*v).im := by
    rw [←integralBounds,map_mul]
    have hb := natDegree_mul_le (p:=w.norm) (q:=v.norm)
    omega
  obtain ⟨r,hr,hr'⟩ := qaDiv hD t (e*v) m
  refine ⟨t+2^m*r,?_,?_,r,rfl⟩
  · rw [map_add, redPow hm,add_zero]
    intro ht
    apply hw
    rw [he,map_add,map_mul,ht,mul_zero,redPow hm,zero_add]
  · rw [integralBounds,hr,hr']
    rw [hv] at hwv
    exact ⟨by simpa only [Nat.add_sub_cancel] using monic_div_bound hD hwv.1,
      by simpa only [Nat.add_sub_cancel] using monic_div_bound hD hwv.2⟩


theorem big_degree (I L : Ideal Integral) (u : Integral) (g l : Fiber)
    (hu : IsUnit u.norm.leadingCoeff) (hu0 : CLocalTwo.red u ≠ 0)
    (n : ℕ) (h : L^n=Ideal.span {u}*I)
    (hg : g ≠ 0) (he : (I.map CLocalTwo.red)^exponent=Ideal.span {g})
    (hl : l ≠ 0) (hf : (L.map CLocalTwo.red)^exponent=Ideal.span {l}) :
    n*l.norm.natDegree=g.norm.natDegree+exponent*u.norm.natDegree := by
  let _ := ASDomain chartTwentyThree
  have hh : (L.map CLocalTwo.red)^n=Ideal.span {CLocalTwo.red u}*(I.map CLocalTwo.red) := by
    rw [←Ideal.map_pow,h,Ideal.map_mul,Ideal.map_span,Set.image_singleton]
  have hpr : Ideal.span {l^n}=Ideal.span {g*(CLocalTwo.red u)^exponent} := by
    rw [←Ideal.span_singleton_pow,←hf,←pow_mul,mul_comm exponent n,pow_mul,hh,mul_pow,
       he,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,mul_comm g]
  have hd := fiber_degree (pow_ne_zero n hl) (mul_ne_zero hg (pow_ne_zero exponent hu0)) hpr
  rw [map_pow,map_mul,map_pow,natDegree_pow,natDegree_mul (ASNormNe chartTwentyThree hg)
    (pow_ne_zero _ (ASNormNe chartTwentyThree hu0)),natDegree_pow,redNormDegree hu] at hd
  exact hd

theorem approxAt (I L : Ideal Rational) (hi : Good I) (hl : Good L)
    (n : ℕ) (u : Integral) (hu : CLocalTwo.red u ≠ 0)
    (hu' : ∃ p : B[X], p.Monic ∧ u ∣ affine p)
    (h : (L.comap inc)^(2^n)=Ideal.span {u}*(I.comap inc)) :
    ∃ g : Fiber, g ≠ 0 ∧ ((I.comap inc).map CLocalTwo.red)^exponent=Ideal.span {g} ∧
      Approx (I.comap inc) g.norm.natDegree (n+1) := by
  let _ := ASDomain chartTwentyThree
  obtain ⟨g,hg,he⟩ := residuePrincipal I hi
  obtain ⟨l,hl,hf⟩ := residuePrincipal L hl
  obtain ⟨p,hp,hd⟩ := hu'
  have hun := normUnit hp hd
  obtain ⟨w,hw,hN,t,ht,e,he'⟩ := first _ _ hl hf
  rw [pow_one] at he'
  obtain ⟨q,hq,c,hc⟩ := powerApprox _ ht he' n
  rw [←pow_mul,mul_comm exponent (2^n),pow_mul,h,mul_pow,Ideal.span_singleton_pow] at hq
  obtain ⟨b,hb,rfl⟩ := Ideal.mem_span_singleton_mul.mp hq
  have hN' : (w^(2^n)).norm.natDegree ≤ g.norm.natDegree+(u^exponent).norm.natDegree := by
    rw [map_pow,map_pow,natDegree_pow,natDegree_pow]
    rw [←big_degree _ _ u g l hun hu (2^n) h hg he hl hf]
    exact Nat.mul_le_mul_left _ hN
  have hw' : CLocalTwo.red (w^(2^n)) ≠ 0 := by rw [map_pow];exact pow_ne_zero _ hw
  have hu' : IsUnit (u^exponent).norm.leadingCoeff := by rw [map_pow,leadingCoeff_pow];exact hun.pow _
  obtain ⟨k,hk,hk',d,hd⟩ := exactDivision (Nat.succ_pos n) hw' hu' hc hN'
  exact ⟨g,hg,he,k,hk,hk',b,hb,d,hd⟩

theorem cancelTwo (J : Ideal Rational) :
    ∀ t : Integral, 2*t ∈ (J.comap inc)^exponent → t ∈ (J.comap inc)^exponent := by
  intro t ht
  rw [←contractPow,Ideal.mem_comap,map_mul] at ht
  rw [←contractPow,Ideal.mem_comap]
  have h : IsUnit (inc 2) := by
    let _ := awayChart
    exact IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
  exact ((J^exponent).unit_mul_mem_iff_mem h).mp ht

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem closeTop {n k : ℕ} (J : Ideal Rational) {g : Fiber}
    (he : ((J.comap inc).map CLocalTwo.red)^exponent=Ideal.span {g})
    (ha : Approx (J.comap inc) g.norm.natDegree (n+1))
    (q : B[X]) (H : Integral) (ε : B) (hq : q.Monic)
    (hd : ∀ t ∈ (J.comap inc)^exponent, q ∣ t.norm) (hk : 0 < k) (hn : k ≤ n)
    (hH : CLocalTwo.red H ≠ 0) (hb : H.norm.natDegree ≤ q.natDegree)
    (hε : H.norm.coeff q.natDegree=ε)
    (haH : Near ((J.comap inc)^exponent) k H) :
    TopAgree k q.natDegree H.norm (C ε*q) := by
  obtain ⟨Y,hy,hy',haY⟩ := ha
  change Near ((J.comap inc)^exponent) (n+1) Y at haY
  rw [← Ideal.map_pow] at he
  have hdeg := match_degree hq he hd haY hy' hy haH hk hH hb
  obtain ⟨G,⟨t,ht,e,hGe⟩,hGn,E,hE⟩ := extend_one he (cancelTwo J)
    (haY.weaken (Nat.succ_le_succ hn)) hy' hy haH (by rwa [hdeg])
  rw [hdeg] at hGn
  apply normCoeff G H t e q ε k hq hGn (hd _ ht) hGe _ hε
  have hH' := (integralBounds _ _).mp hb
  have hG' := (integralBounds _ _).mp hGn
  obtain ⟨h1,h2⟩ := decompose hE
  have hev := bounded_diff hH' hG' h1 h2
  have heq (z : Integral) : z.norm=normPoly (X^47+5^46) 11920928955078125 z.re z.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  rw [heq,heq G,h1,h2]
  exact (norm_linear_top H.re H.im E.re E.im _ hH' hev hk).symm


theorem norm_translate {D E : Type*} [CommRing D] [CommRing E] (φ : D →+* E)
    {A B : D} {F G : E} (c : E)
    (ha : φ A = F+G*c-c^2) (hb : φ B = G-2*c) (k : QuadraticAlgebra D A B) :
    QuadraticAlgebra.norm (translate φ c ha hb k) = φ (QuadraticAlgebra.norm k) := by
  rw [QuadraticAlgebra.norm_def,QuadraticAlgebra.norm_def]
  change (φ k.re - c*φ k.im)*(φ k.re-c*φ k.im) + G*(φ k.re-c*φ k.im)*φ k.im -
    F*φ k.im*φ k.im = _
  simp only [map_sub,map_mul,map_add,ha,hb]
  ring


theorem norm_inc (k : Integral) :
    (inc k).norm = k.norm.map up := by
  unfold inc
  exact norm_translate _ _ _ _ _



theorem Pinned.norm_dvd {I : Ideal Rational} {p : B[X]} (hi : Pinned I p)
    (hp : p.Monic) (n : ℕ) (t : Integral) (ht : t ∈ (I.comap inc)^n) :
    p^n ∣ t.norm := by
  have h' : I^n*(I^n).map (F511Half.Ideals.conjugate c47f) = Ideal.span {F511Half.Ideals.embed c47f (upP (p^n))} := by
    rw [Ideal.map_pow,←mul_pow,hi,Ideal.span_singleton_pow,inc_affine,map_pow,map_pow]
  rw [←contractPow,Ideal.mem_comap] at ht
  apply (Polynomial.map_dvd_map up upInj (hp.pow n)).mp
  rw [←norm_inc]
  apply F511Half.Ideals.reflectDvd c47f
  change F511Half.Ideals.embed c47f (upP (p^n)) ∣ algebraMap ℚ[X] Rational (inc t).norm
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,←Ideal.mem_span_singleton,←h']
  exact Ideal.mul_mem_mul ht (Ideal.mem_map_of_mem (F511Half.Ideals.conjugate c47f) ht)

theorem Near.pow {I : Ideal Integral} {H : Integral} {k : ℕ} (h : Near I k H) (e : ℕ) :
    Near (I^e) k (H^e) := by
  obtain ⟨t,ht,c,hc⟩ := h
  have hh : (2:Integral)^k ∣ H-t := ⟨c,by rw [hc,add_sub_cancel_left]⟩
  obtain ⟨b,hb⟩ := dvd_trans hh (sub_dvd_pow_sub_pow H t e)
  exact ⟨t^e,Ideal.pow_mem_pow ht e,b,by linear_combination hb⟩

end
end F547Half.COverlap

end

section
namespace F547Half.COverlap
open Polynomial GoodTwo CLocalTwo F547Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

variable {I L : Ideal Rational} {p : B[X]} {H u : Integral} {k n d i : ℕ}

theorem full_unit {q : B[X]} (hd : q.natDegree=d) (hu : IsUnit (q.coeff d)) :
    Full down d q := by
  subst d
  change IsUnit q.leadingCoeff at hu
  exact ⟨fun h => (hu.map down).ne_zero (by
    change down (q.coeff q.natDegree)=0
    rw [←coeff_map,h,coeff_zero]),natDegree_map_eq_of_isUnit_leadingCoeff down hu⟩

theorem Origin.power (ho : Origin I p H k d i) :
    Perturb down k (d*exponent) i (C (H.norm.coeff d ^ exponent) * p^exponent) (H^exponent).norm := by
  obtain ⟨hk,_,_,_,_,_,hd,hu,hg,_⟩ := ho
  have h := hg.odd_pow (full_unit hd hu) hk (by decide) exponent_odd
  rw [mul_pow,←map_pow] at h
  rw [map_pow QuadraticAlgebra.norm]
  exact h

theorem Origin.not_deep (ho : Origin I p H k d i)
    (hL : Good L) (hu : CLocalTwo.red u ≠ 0)
    (hu' : ∃ p : B[X], p.Monic ∧ u ∣ affine p)
    (hh : (L.comap inc)^(2^k)=Ideal.span {u}*(I.comap inc)) : False := by
  have hpw := ho.power
  obtain ⟨hk,hi,hp,hpd,hpin,hnear,hd,hlc,_⟩ := ho
  obtain ⟨g,_,he,ha⟩ := approxAt I L (hpin.good hp) hL k u hu hu' hh
  have hr : CLocalTwo.red H ≠ 0 := by
    intro h
    apply (full_unit hd hlc).1
    change LocalTwo.downP H.norm=0
    rw [←redNorm,h];simp [QuadraticAlgebra.norm_def]
  have hrr : CLocalTwo.red (H^exponent) ≠ 0 := by
    let _ := ASDomain chartTwentyThree
    rw [map_pow];exact pow_ne_zero _ hr
  have hdeg : (H^exponent).norm.natDegree=(p^exponent).natDegree := by
    rw [map_pow,natDegree_pow,natDegree_pow,hpd,hd]
  have hcoeff : (H^exponent).norm.coeff (p^exponent).natDegree=H.norm.coeff d ^ exponent := by
    rw [←hdeg,coeff_natDegree,map_pow,leadingCoeff_pow,←hd,coeff_natDegree]
  have hc := closeTop I he ha (p^exponent) (H^exponent) _ (hp.pow _) (hpin.norm_dvd hp _)
    hk le_rfl hrr hdeg.le hcoeff (hnear.pow _)
  rw [natDegree_pow,hpd,mul_comm exponent d] at hc
  exact hpw.no_top (by omega) (by decide) hc.symm

theorem Origin.stop (ho : Origin I p H k d i) :
    ∃ (n : ℕ) (L : Ideal Rational) (u : Integral), n < k ∧ ¬HasHalf L ∧
      Good L ∧ CLocalTwo.red u ≠ 0 ∧ (∃ q : B[X], q.Monic ∧ u ∣ affine q) ∧
      (L.comap inc)^(2^n)=Ideal.span {u}*(I.comap inc) := by
  have hpin := ho.2.2.2.2.1
  obtain ⟨n,L,u,hn,hstop,hL,hu,hup,he⟩ := maximal k I (hpin.good ho.2.2.1)
  have hne : n ≠ k := by intro e;subst n;exact ho.not_deep hL hu hup he
  exact ⟨n,L,u,lt_of_le_of_ne hn hne,hstop.resolve_left hne,hL,hu,hup,he⟩

theorem maximal_obstruction {x y : ℚ} (hy : 5*y^2=4*x^47+1) (hn : x ≠ 1) :
    ∃ I p H k d i, Origin I p H k d i ∧
      ∃ (n : ℕ) (L : Ideal Rational) (u : Integral), n < k ∧ ¬HasHalf L ∧
        Good L ∧ CLocalTwo.red u ≠ 0 ∧ (∃ q : B[X], q.Monic ∧ u ∣ affine q) ∧
        (L.comap inc)^(2^n)=Ideal.span {u}*(I.comap inc) := by
  obtain ⟨I,p,H,k,d,i,ho⟩ := origin_of_C47 hy hn
  exact ⟨I,p,H,k,d,i,ho,ho.stop⟩
end
end F547Half.COverlap

end

/- Adapted from Part113. -/
section
namespace F547Half.COverlap
open Polynomial GoodTwo CLocalTwo F547Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero
abbrev barIntegral : Integral ≃ₐ[B[X]] Integral := QuadraticAlgebra.starAlgEquiv

variable {I L : Ideal Rational} {p q : B[X]} {H u : Integral} {k n d i : ℕ}

theorem Pinned.integral (hi : Pinned I p) (hp : p.Monic) :
    I.comap inc * (I.comap inc).map barIntegral = Ideal.span {affine p} := by
  have hf : (I.comap inc).map barIntegral = (I.map (F511Half.Ideals.conjugate c47f)).comap inc := by
    apply Ideal.ext
    intro a
    rw [Ideal.mem_map_iff_of_surjective _ barIntegral.surjective,Ideal.mem_comap,
      Ideal.mem_map_iff_of_surjective _ (F511Half.Ideals.conjugate c47f).surjective]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨inc t,ht,(incStar t).symm⟩
    · rintro ⟨t,ht,he⟩
      change star t=inc a at he
      refine ⟨star a,?_,star_star a⟩
      rw [Ideal.mem_comap,incStar,←he,star_star]
      exact ht
  have hn : red (affine p) ≠ 0 := by
    rw [affineRed]
    exact (map_ne_zero_iff _ QuadraticAlgebra.algebraMap_injective).mpr (hp.map down).ne_zero
  rw [hf,←contractMul,hi,contractPrimitive hn]

theorem affine_dvd (h : affine p ∣ affine q) : p ∣ q := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z.re,?_⟩
  have hh := congrArg QuadraticAlgebra.re hz
  change q = p*z.re+(X^47+5^46)*0*z.im at hh
  simpa using hh

theorem norm_link (hi : Pinned I p) (hp : p.Monic) (hl : Pinned L q) (hq : q.Monic)
    (hh : (L.comap inc)^n=Ideal.span {u}*(I.comap inc)) :
    u.norm*p = C u.norm.leadingCoeff*q^n := by
  have he : Ideal.span {affine (q^n)} = Ideal.span {affine (u.norm*p)} := by
    rw [map_pow,←Ideal.span_singleton_pow,←hl.integral hq,mul_pow,←Ideal.map_pow,hh,
      Ideal.map_mul,mul_mul_mul_comm,hi.integral hp,Ideal.map_span,Set.image_singleton,
      Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,map_mul]
    have hstar : u * barIntegral u=affine u.norm :=
      (QuadraticAlgebra.algebraMap_norm_eq_mul_star u).symm
    rw [hstar]
  have h1 := affine_dvd (Ideal.span_singleton_le_span_singleton.mp he.le)
  have h2 := affine_dvd (Ideal.span_singleton_le_span_singleton.mp he.ge)
  have h := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (hq.pow n) h2
    (natDegree_le_of_dvd h1 (hq.pow n).ne_zero)
  rw [leadingCoeff_mul,hp.leadingCoeff,mul_one] at h
  exact h

theorem Near.scale {J : Ideal Integral} (h : Near J k H) (u : Integral) :
    Near (Ideal.span {u}*J) k (u*H) := by
  obtain ⟨t,ht,c,hc⟩ := h
  exact ⟨u*t,Ideal.mul_mem_mul (Ideal.subset_span (by simp)) ht,u*c,by rw [hc];ring⟩

theorem Near.rise {J : Ideal Integral} (h : Near J 1 H) (n : ℕ) :
    Near (J^(2^n)) (n+1) (H^(2^n)) := by
  obtain ⟨t,ht,c,hc⟩ := h
  rw [pow_one] at hc
  exact powerApprox _ ht hc n

theorem PerturbFlip {a b : B[X]} (h : Perturb down k d i a b) :
    Perturb down k d i b a := by
  obtain ⟨E,he,hE,hd⟩ := h
  exact ⟨-E,by rw [he];ring,by rw [Polynomial.map_neg];exact neg_ne_zero.mpr hE,
    by rw [Polynomial.map_neg,natDegree_neg,hd]⟩

end
end F547Half.COverlap

end

section
namespace F547Half.COverlap
open Polynomial GoodTwo CLocalTwo F547Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

structure Signal (I : Ideal Integral) (p : B[X]) (H : Integral) (k i : ℕ) : Prop where
  depth : 0 < k
  gap : 0 < i ∧ i ≤ 23
  near : Near I k H
  degree : H.norm.natDegree = p.natDegree
  unit : IsUnit H.norm.leadingCoeff
  error : Perturb down k p.natDegree i (C H.norm.leadingCoeff * p) H.norm

variable {I L : Ideal Rational} {J : Ideal Integral} {p q : B[X]} {H G u : Integral} {k n d i j : ℕ}

theorem Origin.signal (ho : Origin I p H k d i) : Signal (I.comap inc) p H k i := by
  obtain ⟨hk,hi,_,hd,_,hn,hD,hu,he,_⟩ := ho
  subst d
  rw [← hD,coeff_natDegree] at hu
  rw [← hD,coeff_natDegree,hD] at he
  exact ⟨hk,by omega,hn,hD,hu,he⟩

theorem Signal.full (a : Signal J p H k i) : Full down p.natDegree H.norm := by
  apply full_unit a.degree
  rw [←a.degree,coeff_natDegree]
  exact a.unit

theorem Signal.odd (a : Signal J p H k i) :
    Signal (J^exponent) (p^exponent) (H^exponent) k i := by
  refine ⟨a.depth,a.gap,a.near.pow _,?_,?_,?_⟩
  · rw [map_pow,natDegree_pow,natDegree_pow,a.degree]
  · rw [map_pow,leadingCoeff_pow];exact a.unit.pow _
  · have h := a.error.odd_pow a.full a.depth (by decide) exponent_odd
    rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm exponent]
    rw [mul_pow] at h;exact h

theorem Signal.rise (a : Signal J p H 1 i) (n : ℕ) :
    Signal (J^(2^n)) (p^(2^n)) (H^(2^n)) (n+1) i := by
  refine ⟨Nat.succ_pos n,a.gap,a.near.rise n,?_,?_,?_⟩
  · rw [map_pow,natDegree_pow,natDegree_pow,a.degree]
  · rw [map_pow,leadingCoeff_pow];exact a.unit.pow _
  · have h := a.error.pow_two a.full a.depth a.gap.1 n
    rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm (2^n:ℕ)]
    rw [mul_pow,add_comm 1 n] at h;exact h

theorem Signal.scale (a : Signal J p H k i) (hu : IsUnit u.norm.leadingCoeff)
    (he : u.norm*p=C u.norm.leadingCoeff*q) (hp : p.Monic) :
    Signal (Ideal.span {u}*J) q (u*H) k i := by
  have hun : u.norm ≠ 0 := leadingCoeff_ne_zero.mp hu.ne_zero
  have hn : H.norm ≠ 0 := leadingCoeff_ne_zero.mp a.unit.ne_zero
  have hd : u.norm.natDegree+p.natDegree=q.natDegree := by
    rw [←natDegree_mul hun hp.ne_zero,he,natDegree_C_mul hu.ne_zero]
  refine ⟨a.depth,a.gap,a.near.scale _,?_,?_,?_⟩
  · rw [map_mul,natDegree_mul hun hn,a.degree,hd]
  · rw [map_mul,leadingCoeff_mul];exact hu.mul a.unit
  · have h := a.error.mul_left (full_unit (q:=u.norm) rfl (by rw [coeff_natDegree];exact hu))
    rw [map_mul QuadraticAlgebra.norm,leadingCoeff_mul,map_mul,←hd]
    rw [show C u.norm.leadingCoeff*C H.norm.leadingCoeff*q =
        u.norm*(C H.norm.leadingCoeff*p) by rw [mul_left_comm u.norm, he];ring]
    exact h

theorem Signal.red_ne (a : Signal J p H k i) : red H ≠ 0 := by
  intro h
  apply a.full.1
  change LocalTwo.downP H.norm=0
  rw [←redNorm,h];simp [QuadraticAlgebra.norm_def]

theorem Signal.clash (a : Signal J p H k i) (b : Signal J p G n j) (hne : i ≠ j)
    {g : Fiber} (he : J.map red = Ideal.span {g}) (hd : g.norm.natDegree=p.natDegree)
    (hs : ∀ t : Integral, 2*t ∈ J → t ∈ J) : False := by
  have htop := compare he hs (b.near.weaken (min_le_right k n))
    (b.degree.trans hd.symm).le b.red_ne (a.near.weaken (min_le_left k n))
    (a.degree.trans hd.symm).le (lt_min a.depth b.depth)
  dsimp at htop
  rw [hd,←a.degree,coeff_natDegree,a.degree,←b.degree,coeff_natDegree,b.degree] at htop
  have hA := (PerturbFlip a.error).mul_left
    (full_unit (q:=C G.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact b.unit))
  have hB := (PerturbFlip b.error).mul_left
    (full_unit (q:=C H.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact a.unit))
  rw [zero_add,mul_left_comm (C G.norm.leadingCoeff) (C H.norm.leadingCoeff)] at hA
  rw [zero_add] at hB
  exact hA.separate_min hB a.gap.2 b.gap.2 hne (by decide) htop

end
end F547Half.COverlap

end

section
namespace F547Half.COverlap
open Polynomial GoodTwo CLocalTwo F547Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

def Frontier (L : Ideal Rational) : Prop :=
  ∃ (q : B[X]) (G : Integral) (j : ℕ), q.Monic ∧ Pinned L q ∧ (1 < j ∧ j < 23) ∧
    Signal ((L.comap inc)^exponent) (q^exponent) G 1 j

theorem exact_escape {x y : ℚ} (hy : 5*y^2=4*x^47+1) (hn : x ≠ 1) :
    ∃ L : Ideal Rational, Good L ∧ ¬HasHalf L ∧ ¬Frontier L := by
  obtain ⟨I,p,H,k,d,i,ho,n,L,u,_,hstop,hL,hu,⟨r,hr,hru⟩,he⟩ := maximal_obstruction hy hn
  refine ⟨L,hL,hstop,?_⟩
  rintro ⟨q,G,j,hq,hpin,hj,hG⟩
  have hp := ho.2.2.1
  have hi := ho.2.1
  have hlink := norm_link ho.2.2.2.2.1 hp hpin hq he
  have hA := (ho.signal.scale (normUnit hr hru) hlink hp).odd
  rw [←he,←pow_mul,←pow_mul q,mul_comm (2^n:ℕ) exponent,pow_mul,pow_mul q] at hA
  have hB := hG.rise n
  obtain ⟨g,_,hg⟩ := residuePrincipal L hL
  have hg' : (((L.comap inc)^exponent)^(2^n)).map red = Ideal.span {g^(2^n)} := by
    rw [Ideal.map_pow,Ideal.map_pow,hg,Ideal.span_singleton_pow]
  have hd : (g^(2^n)).norm.natDegree=((q^exponent)^(2^n)).natDegree := by
    rw [map_pow,pin_fiber hpin hq hg,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
      hq.natDegree_map]
  have hs : ∀ t : Integral, 2*t ∈ ((L.comap inc)^exponent)^(2^n) →
      t ∈ ((L.comap inc)^exponent)^(2^n) := by
    rw [←pow_mul,mul_comm exponent,pow_mul,←contractPow]
    exact cancelTwo _
  exact hA.clash hB (by omega) hg' hd hs

theorem c47_of_frontier (h : ∀ L : Ideal Rational, Good L → ¬HasHalf L → Frontier L)
    {x y : ℚ} (hy : 5*y^2=4*x^47+1) : x=1 := by
  by_contra hn
  obtain ⟨L,hL,hl,hf⟩ := exact_escape hy hn
  exact hf (h L hL hl)

end
end F547Half.COverlap

end

/- Adapted from Part114. -/
section
namespace F547Half.Ideals
open F511Half.Ideals
open Polynomial Submodule.IsPrincipal

def imIdeal {f : ℚ[X]} (I : Ideal (Curve f)) : Ideal ℚ[X] := by
  refine { carrier := {b | ∃ z ∈ I, z.im = b}, zero_mem' := ⟨0,I.zero_mem,rfl⟩, add_mem' := ?_, smul_mem' := ?_ }
  · rintro x y ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨z+w,I.add_mem hz hw,rfl⟩
  · rintro a b ⟨z,hz,rfl⟩
    refine ⟨embed f a*z,I.mul_mem_left _ hz,?_⟩
    change a*z.im+0*z.re+0*0*z.im=a*z.im
    ring

theorem spanPairHNF {f : ℚ[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ (a b : ℚ[X]) (z : Curve f), b ≠ 0 ∧ z.im = b ∧ b ∣ a ∧ b ∣ z.re ∧
      (∀ t, embed f t ∈ I ↔ a ∣ t) ∧ I = Ideal.span {embed f a,z} := by
  let a := generator (I.comap (embed f))
  let b := generator (imIdeal I)
  have ha : ∀ t, embed f t ∈ I ↔ a ∣ t :=
    fun _ => mem_iff_generator_dvd (I.comap (embed f))
  have hb : ∀ z ∈ I, b ∣ z.im :=
    fun z hz => (mem_iff_generator_dvd (imIdeal I)).mp ⟨z,hz,rfl⟩
  have hb' : ∀ z ∈ I, b ∣ z.re := by
    intro z hz
    have hh := hb _ (I.mul_mem_left (⟨0,1⟩ : Curve f) hz)
    change b ∣ 0*z.im+1*z.re+0*1*z.im at hh
    simpa using hh
  have h0 : b ≠ 0 := by
    intro e
    apply hi
    apply le_antisymm _ bot_le
    intro z hz
    rw [Submodule.mem_bot]
    apply QuadraticAlgebra.ext
    · exact zero_dvd_iff.mp ((congrArg (fun q : ℚ[X] => q ∣ z.re) e).mp (hb' z hz))
    · exact zero_dvd_iff.mp ((congrArg (fun q : ℚ[X] => q ∣ z.im) e).mp (hb z hz))
  obtain ⟨z,hz,hz'⟩ := (show ∃ z ∈ I, z.im = b from generator_mem (imIdeal I))
  have ha' := (ha a).mpr (dvd_refl _)
  refine ⟨a,b,z,h0,hz',hb' _ ha',hb' z hz,ha,?_⟩
  apply le_antisymm
  · intro t ht
    obtain ⟨c,hc⟩ := hb t ht
    let w := t - embed f c * z
    have hw : w ∈ I := I.sub_mem ht (I.mul_mem_left _ hz)
    have he : embed f w.re = w := by
      apply QuadraticAlgebra.ext
      · rfl
      · change 0=t.im-(c*z.im+0*z.re+0*0*z.im)
        rw [hc,hz'];ring
    have hw' := (ha w.re).mp (he.symm ▸ hw)
    obtain ⟨d,hd⟩ := hw'
    rw [hd,map_mul] at he
    exact Ideal.mem_span_pair.mpr ⟨embed f d,embed f c,by rw [mul_comm,he];unfold w;ring⟩
  · rw [Ideal.span_le]
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact ha'
    · exact hz

theorem normalPair {f : ℚ[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ b u v : ℚ[X], b ≠ 0 ∧ u ∣ f-v^2 ∧
      I = Ideal.span {embed f b} * pairIdeal f u v := by
  obtain ⟨a,b,z,hb,hz,⟨u,hu⟩,⟨w,hw⟩,ha,hI⟩ := spanPairHNF I hi
  let v := -w
  have he : z = embed f b * sectionY f v := by
    apply QuadraticAlgebra.ext
    · change z.re=b*(-v)+f*0*1
      rw [hw];unfold v;ring
    · change z.im=b*1+0*(-v)+0*0*1
      rw [hz];ring
  refine ⟨b,u,v,hb,?_,?_⟩
  · have hl : (sectionY f v)*star (sectionY f v)=embed f (v^2-f) := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      apply congrArg (embed f)
      rw [QuadraticAlgebra.norm_def]
      change (-v)*(-v)+0*(-v)*1-f*1*1=v^2-f
      ring
    have hz' : z ∈ I := by rw [hI]; exact Ideal.subset_span (by simp)
    have hh := I.mul_mem_right (star (sectionY f v)) hz'
    rw [he,mul_assoc,hl,← map_mul] at hh
    have hd := (ha _).mp hh
    rw [hu] at hd
    exact dvd_sub_comm.mp ((mul_dvd_mul_iff_left hb).mp hd)
  · rw [hI,he,hu,map_mul]
    unfold pairIdeal
    rw [Ideal.span_insert,Ideal.span_insert (embed f u),Ideal.mul_sup,
      Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton]


theorem notFSquare {f : ℚ[X]} (hd : f.natDegree=47) (v : ℚ[X]) : f-v^2 ≠ 0 := by
  intro e
  have hh := congrArg natDegree (sub_eq_zero.mp e)
  rw [hd,natDegree_pow] at hh
  omega

theorem curveNormNe {f : ℚ[X]} (hd : f.natDegree=47) {z : Curve f} (hz : z ≠ 0) :
    QuadraticAlgebra.norm z ≠ 0 := by
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have hh : z.re^2=f*z.im^2 := by linear_combination h
  by_cases he : z.im=0
  · have he' : z.re = 0 := by
      by_contra h'
      exact pow_ne_zero 2 h' (by rw [hh,he];ring)
    exact hz (QuadraticAlgebra.ext he' he)
  have hf : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hd;omega
  have hh' := congrArg natDegree hh
  rw [natDegree_pow,natDegree_mul hf (pow_ne_zero 2 he),hd,natDegree_pow] at hh'
  omega

theorem curveMulNe {f : ℚ[X]} (hd : f.natDegree=47) {z w : Curve f} (hz : z ≠ 0) (hw : w ≠ 0) :
    z*w ≠ 0 := by
  intro h
  have hh := congrArg QuadraticAlgebra.norm h
  rw [map_mul,QuadraticAlgebra.norm_zero] at hh
  exact mul_ne_zero (curveNormNe hd hz) (curveNormNe hd hw) hh

theorem pairNormalize (f u v : ℚ[X]) : pairIdeal f u v = pairIdeal f (normalize u) v := by
  have he : Ideal.span {embed f u} = Ideal.span {embed f (normalize u)} := by
    apply le_antisymm
    · exact Ideal.span_singleton_le_span_singleton.mpr (map_dvd (embed f) (normalize_dvd_iff.mpr dvd_rfl))
    · exact Ideal.span_singleton_le_span_singleton.mpr (map_dvd (embed f) (dvd_normalize_iff.mpr dvd_rfl))
  unfold pairIdeal
  rw [Ideal.span_insert,Ideal.span_insert (embed f (normalize u)),he]


end F547Half.Ideals
end

namespace F547Half.COverlap
open Polynomial CLocalTwo Ideals
open F511Half.Ideals
open LocalTwo (B down up upP upInj)
noncomputable section
local instance : CharZero B := baseZero

theorem lift_monic {p : B[X]} {q : ℚ[X]} (hp : p.Monic) (hq : q.Monic)
    (h : q ∣ upP p) : ∃ s : B[X], s.Monic ∧ upP s=q := by
  let _ : Algebra B ℚ := up.toAlgebra
  let _ : FaithfulSMul B ℚ := (faithfulSMul_iff_algebraMap_injective B ℚ).mpr upInj
  let _ : IsFractionRing B ℚ := IsFractionRing.of_field B ℚ (by
    intro z
    obtain ⟨n,b,hb⟩ := LocalTwo.clearQ z
    refine ⟨b,2^n,?_⟩
    change z=up b/up (2^n)
    rw [map_pow,map_ofNat,eq_div_iff (by positivity : (2:ℚ)^n ≠ 0),hb])
  obtain ⟨s,hs⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hp h
  rw [hq.leadingCoeff,map_one,mul_one] at hs
  refine ⟨s,?_,hs⟩
  apply upInj
  rw [map_one,← hq.leadingCoeff,←hs]
  exact (leadingCoeff_map_of_injective upInj _).symm

theorem pin_rational {I : Ideal Rational} {b u v : ℚ[X]} (hu : u ∣ c47f-v^2)
    (hI : I = Ideal.span {embed c47f b} * pairIdeal c47f u v) :
    I*I.map (conjugate c47f)= Ideal.span {embed c47f ((normalize b)^2 * normalize u)} := by
  have HB : Ideal.span {embed c47f b} = Ideal.span {embed c47f (normalize b)} := by
    apply le_antisymm
    · exact Ideal.span_singleton_le_span_singleton.mpr
        (map_dvd _ (normalize_dvd_iff.mpr dvd_rfl))
    · exact Ideal.span_singleton_le_span_singleton.mpr
        (map_dvd _ (dvd_normalize_iff.mpr dvd_rfl))
  have he : conjugate c47f (embed c47f b) = embed c47f b := (conjugate c47f).commutes _
  rw [hI,Ideal.map_mul,mul_mul_mul_comm,Ideal.map_span,Set.image_singleton,he,HB,
    pairNormalize c47f u v,pair_conj sep47 (normalize_dvd_iff.mpr hu),
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,
    map_mul,map_pow,sq]

theorem Good.normal {I : Ideal Rational} (hi : Good I) :
    ∃ (b u v : ℚ[X]) (q : B[X]), b ≠ 0 ∧ u.Monic ∧ u ∣ c47f-v^2 ∧
      I = Ideal.span {embed c47f b} * pairIdeal c47f u v ∧
      q.Monic ∧ Pinned I q ∧ upP q=(normalize b)^2 * u := by
  obtain ⟨b,u,v,hb,hu,hI⟩ := normalPair (f:=c47f) I hi.nonzero
  have ho := pin_rational hu hI
  obtain ⟨p,hp,hpI⟩ := hi
  rw [inc_affine] at hpI
  have H : embed c47f (upP p)*embed c47f (upP p) ∈ I*I.map (conjugate c47f) := by
    have hm := Ideal.mem_map_of_mem (conjugate c47f) hpI
    rw [show conjugate c47f (embed c47f (upP p)) = embed c47f (upP p) from (conjugate c47f).commutes _] at hm
    exact Ideal.mul_mem_mul hpI hm
  rw [ho,Ideal.mem_span_singleton,←map_mul] at H
  have hdiv := reflectDvd c47f _ _ H
  have hu0 : u ≠ 0 := ne_zero_of_dvd_ne_zero (notFSquare (f:=c47f)
    (by exact natDegree_X_pow_sub_C _) v) hu
  have hmu := monic_normalize hu0
  obtain ⟨q,hq,hq'⟩ := lift_monic (hp.mul hp) (((monic_normalize hb).pow 2).mul hmu)
    (by rw [map_mul];exact hdiv)
  refine ⟨b,normalize u,v,q,hb,hmu,normalize_dvd_iff.mpr hu,?_,hq,?_,hq'⟩
  · rw [hI,pairNormalize c47f u v]
  · rw [Pinned,inc_affine,hq',ho]
end
end F547Half.COverlap

/- The pole part of the degree 47 descent. The shifted integral curve
   is Y²+5⁴⁴Y = X⁴⁷+5⁸⁸. Adapted from bangbangcow, Anon16Fermat5p11. -/
noncomputable section
namespace F547Half.DPole
open Polynomial F547Profile Ideals
open F511Half.Ideals
open LocalTwo (B up down upP)
open DOverlap (Good affine z)
open DLocalTwo (Integral Rational inc)

abbrev model : ℚ[X] := X^47 - C (-(5^89/4))
def v (l : B) := upP (C l * X^24) + C (5684341886080801486968994140625/2:ℚ)
def I (p : B[X]) (l : B) : Ideal Rational := pairIdeal model (upP p) (v l)
def H (l : B) : Integral := ⟨-(C l*X^24),1⟩

set_option maxRecDepth 4096 in
theorem model_identity (l : B) : model - (v l)^2 =
    X^47+5^88-5684341886080801486968994140625*C (up l)*X^24-(C (up l))^2*X^48 := by
  let s := C (5684341886080801486968994140625/2:ℚ)
  have h2 : s+s=5684341886080801486968994140625 := by unfold s; rw [←map_add,show (5684341886080801486968994140625/2:ℚ)+5684341886080801486968994140625/2=5684341886080801486968994140625 by norm_num,map_ofNat]
  have hq : -C (-(5^89/4:ℚ)) - s^2 = 5^88 := by
    unfold s
    rw [←map_neg,←map_pow,←map_sub,show - -(5^89/4:ℚ) - (5684341886080801486968994140625/2)^2 = 5^88 by norm_num,
      map_pow,map_ofNat]
  unfold model v
  rw [map_mul,map_pow,show upP X=X from Polynomial.map_X _,
    show upP (C l)=C (up l) from Polynomial.map_C _]
  change X^47-C (-(5^89/4:ℚ)) - (C (up l)*X^24+s)^2 = _
  linear_combination hq-C (up l)*X^24*h2

set_option maxRecDepth 4096 in
theorem model_dvd {p : B[X]} {t l c : B} (hc : IsUnit c)
    (he : (1-C t*X)*p = C c * (X^47+5^88-5684341886080801486968994140625*C l*X^24-(C l)^2*X^48)) :
    upP p ∣ model - (v l)^2 := by
  have h := congrArg upP he
  simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,map_one,show upP X=X from Polynomial.map_X _,
    show upP (C l)=C (up l) from Polynomial.map_C _] at h
  rw [model_identity]
  apply ((hc.map C).map upP).dvd_mul_left.mp
  rw [←h]
  exact dvd_mul_left _ _

set_option maxRecDepth 4096 in
theorem good {p : B[X]} (hp : p.Monic) (l : B) : Good (I p l) := by
  refine ⟨p,hp,?_⟩
  have he : inc (affine p) = embed model (upP p) := by
    apply QuadraticAlgebra.ext
    · change upP p-DLocalTwo.shift*upP 0=upP p
      rw [map_zero,mul_zero,sub_zero]
    · exact map_zero _
  rw [he]
  exact Ideal.subset_span (by simp)

set_option maxRecDepth 4096 in
theorem H_mem (p : B[X]) (l : B) : H l ∈ (I p l).comap inc := by
  have he : inc (H l) = sectionY model (v l) := by
    apply QuadraticAlgebra.ext
    · change upP (-(C l*X^24)) - DLocalTwo.shift * upP 1 = -(v l)
      rw [map_neg,map_one,mul_one,DLocalTwo.shift,v];ring
    · exact map_one _
  rw [Ideal.mem_comap,he]
  exact Ideal.subset_span (by simp)

set_option maxRecDepth 4096 in
theorem H_close {l e : B} {k : ℕ} (he : l = 2^k*e) :
    H l = z + 2^k * affine (-(C e*X^24)) := by
  rw [←map_ofNat affine 2,←map_pow,←map_mul]
  apply QuadraticAlgebra.ext
  · change -(C l * X^24) = 0+2^k * -(C e * X^24)
    rw [he,map_mul,map_pow,map_ofNat];ring
  · change (1:B[X]) = 1+0
    rw [add_zero]

set_option maxRecDepth 4096 in
theorem base_full : Full down 47 base := by
  have h : base.map down = X^47+1 := by
    rw [base,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_ofNat,
      map_X,←map_ofNat (C : GoodTwo.K →+* GoodTwo.K[X]) 5,show (5:GoodTwo.K)=1 by decide,map_one,
      one_pow]
  unfold Full
  rw [h]
  exact ⟨fun he => by have hd := DLocalTwo.chartTwentyThree;rw [he,natDegree_zero] at hd;omega,
    DLocalTwo.chartTwentyThree⟩

set_option maxRecDepth 4096 in
theorem at_pole {x y : ℚ} (h : ¬∃ a : B, up a=x) (hy : y^2+5684341886080801486968994140625*y=x^47+5^88) :
    ∃ k : ℕ, 0<k ∧ ∃ (p : B[X]) (l e : B), p.Monic ∧ p.natDegree=47 ∧ l=2^k*e ∧
      Perturb down k 47 23 p base ∧ Perturb down k (47*DOverlap.exponent) 23 (p^DOverlap.exponent) (base^DOverlap.exponent) ∧
      Good (I p l) ∧ upP p ∣ model-(v l)^2 ∧
      z + 2^k * affine (-(C e*X^24)) ∈ (I p l).comap inc := by
  obtain ⟨t,l,w,ht,_,_,he,_,hw,htw,k,hk,e,he0,hl⟩ := pole_parameters h hy
  obtain ⟨c,hc,hm,hd,hg⟩ := normal ht hw he0 hl
  refine ⟨k,hk,C c*raw t l w,l,e,hm,hd,hl,hg,
    hg.odd_pow base_full hk (by decide) (r:=DOverlap.exponent) DOverlap.exponent_odd,good hm _,?_,?_⟩
  · apply model_dvd (t:=t) hc
    rw [mul_left_comm,cover htw he]
  · rw [← H_close hl]
    exact H_mem _ _

end F547Half.DPole
end

/- Adapted from Part107. -/
section
namespace F547Half.DOverlap
open Polynomial DLocalTwo F547Profile
open LocalTwo (B upP up down downKer upInj)
noncomputable section

abbrev d47f := DPole.model
set_option maxRecDepth 4096 in
theorem inc_affine (p : B[X]) : inc (affine p)=F511Half.Ideals.embed d47f (upP p) := by
  apply QuadraticAlgebra.ext
  · change upP p-DLocalTwo.shift*upP 0=upP p
    rw [map_zero,mul_zero,sub_zero]
  · exact map_zero _

end
end F547Half.DOverlap

namespace F547Half.DOverlap
open Polynomial Ideals DLocalTwo
open F511Half.Ideals
open LocalTwo (B upP up down downKer upInj)
noncomputable section

set_option maxRecDepth 4096 in
theorem sep47 : IsCoprime d47f (derivative d47f) := by
  let a := C (4/5^89:ℚ)
  have ha : a * C (-(5^89/4:ℚ)) = -1 := by
    unfold a
    rw [←map_mul,show (4/5^89:ℚ)* -(5^89/4)= -1 by norm_num,map_neg,map_one]
  have hb : C (1/47:ℚ)*47=1 := by
    rw [←map_ofNat (C : ℚ →+* ℚ[X]) 47,←map_mul,show (1/47:ℚ)*47=1 by norm_num,map_one]
  refine ⟨a,-a*X*C (1/47:ℚ),?_⟩
  simp only [d47f,DPole.model,map_sub,derivative_C,sub_zero,derivative_X_pow,Nat.cast_ofNat,map_ofNat]
  linear_combination -ha - a*X^47*hb

def Pinned (I : Ideal Rational) (p : B[X]) :=
  I * I.map (conjugate d47f) = Ideal.span {inc (affine p)}

set_option maxRecDepth 4096 in
theorem pin_pair {p : B[X]} {v : ℚ[X]} (h : upP p ∣ d47f-v^2) :
    Pinned (pairIdeal d47f (upP p) v) p := by
  rw [Pinned,inc_affine]; exact pair_conj sep47 h

set_option maxRecDepth 4096 in
theorem Pinned.mul {I J : Ideal Rational} {p q : B[X]} (hi : Pinned I p) (hj : Pinned J q) :
    Pinned (I*J) (p*q) := by
  rw [Pinned,Ideal.map_mul,mul_mul_mul_comm,hi,hj,Ideal.span_singleton_mul_span_singleton,
    map_mul,map_mul]

set_option maxRecDepth 4096 in
theorem doubleBar (I : Ideal Rational) : (I.map (conjugate d47f)).map (conjugate d47f)=I := by
  let c := (conjugate d47f).toRingEquiv.toRingHom
  change (I.map c).map c = I
  rw [Ideal.map_map]
  have he : (conjugate d47f).toRingEquiv.toRingHom.comp
      (conjugate d47f).toRingEquiv.toRingHom = RingHom.id Rational := by
    apply RingHom.ext; intro t
    exact star_star t
  change c.comp c = RingHom.id Rational at he
  rw [he,Ideal.map_id]

set_option maxRecDepth 4096 in
theorem Pinned.conj {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) :
    Pinned (I.map (conjugate d47f)) p := by
  rw [Pinned,doubleBar,mul_comm];exact hi

set_option maxRecDepth 4096 in
theorem Pinned.good {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) (hp : p.Monic) :
    Good I := by
  refine ⟨p,hp,?_⟩
  have h : inc (affine p) ∈ I*I.map (conjugate d47f) := by
    rw [hi];exact Ideal.subset_span (by simp)
  exact Ideal.mul_le_left h

end
end F547Half.DOverlap

end

/- Adapted from Part110. -/
namespace F547Half.DOverlap
open Polynomial GoodTwo DLocalTwo
open LocalTwo (B upP downP up down translate)
noncomputable section

set_option maxRecDepth 4096 in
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

set_option maxRecDepth 4096 in
theorem incStar (x : Integral) : inc (star x) = star (inc x) := by
  unfold inc
  apply translateStar

set_option maxRecDepth 4096 in
theorem redStar (x : Integral) : red (star x) = star (red x) := by
  unfold red
  apply translateStar

abbrev barFiber : Fiber ≃ₐ[K[X]] Fiber := QuadraticAlgebra.starAlgEquiv

set_option maxRecDepth 4096 in
theorem fiberConj (I : Ideal Rational) :
    (((I.map (F511Half.Ideals.conjugate d47f)).comap inc).map red) =
      ((I.comap inc).map red).map barFiber := by
  apply Ideal.ext
  intro y
  rw [Ideal.mem_map_iff_of_surjective _ redSurj,
    Ideal.mem_map_iff_of_surjective _ barFiber.surjective]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [Ideal.mem_comap,Ideal.mem_map_iff_of_surjective _
      (F511Half.Ideals.conjugate d47f).surjective] at hx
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
    exact Ideal.mem_map_of_mem (F511Half.Ideals.conjugate d47f) (show inc x ∈ I from hx)

set_option maxRecDepth 4096 in
theorem affineRed (p : B[X]) :
    red (affine p) = algebraMap K[X] Fiber (p.map down) := by
  apply QuadraticAlgebra.ext
  · change downP p - 0*downP 0 = downP p
    rw [zero_mul,sub_zero]
  · exact map_zero downP

set_option maxRecDepth 4096 in
theorem pin_fiber {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) (hp : p.Monic)
    {g : Fiber} (hg : ((I.comap inc).map DLocalTwo.red)^exponent=Ideal.span {g}) :
    g.norm=(p.map down)^exponent := by
  let _ := ASDomain chartTwentyThree
  have hn : red (affine p) ≠ 0 := by
    rw [affineRed]
    exact (map_ne_zero_iff _ QuadraticAlgebra.algebraMap_injective).mpr (hp.map down).ne_zero
  have h := congrArg (fun J : Ideal Rational => ((J.comap inc).map red)^exponent) hi
  rw [contractMul,Ideal.map_mul,fiberConj,mul_pow,←Ideal.map_pow barFiber,hg,Ideal.map_span,
      Set.image_singleton,Ideal.span_singleton_mul_span_singleton,contractPrimitive hn,
      Ideal.map_span,Set.image_singleton,affineRed,Ideal.span_singleton_pow,
      ←map_pow,Ideal.span_singleton_eq_span_singleton] at h
  obtain ⟨u,hu⟩ := h
  rw [LocalTwo.dfiber_unit u.isUnit,mul_one] at hu
  change g * star g = _ at hu
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hu
  exact QuadraticAlgebra.algebraMap_injective hu

end
end F547Half.DOverlap

/- Adapted from Part111. -/
namespace F547Half.DOverlap
open Polynomial Ideals DLocalTwo F547Profile
open F511Half.Ideals
open LocalTwo (B upP up down downKer upInj)
noncomputable section

def Origin (I : Ideal Rational) (p : B[X]) (H : Integral) (k d i : ℕ) :=
  0<k ∧ (i=1 ∨ i=23) ∧ p.Monic ∧ p.natDegree=d ∧ Pinned I p ∧
    Near (I.comap inc) k H ∧ H.norm.natDegree=d ∧ IsUnit (H.norm.coeff d) ∧
    Perturb down k d i (C (H.norm.coeff d)*p) H.norm

set_option maxRecDepth 4096 in
theorem pole_origin {x y : ℚ} (h : ¬∃ a : B, up a=x) (hy : y^2+5684341886080801486968994140625*y=x^47+5^88) :
    ∃ (I : Ideal Rational) (p : B[X]) (k : ℕ), Origin I p z k 47 23 := by
  obtain ⟨k,hk,p,l,e,hm,hd,_,hg,_,_,hv,hnear⟩ := DPole.at_pole h hy
  have hn : z.norm = -DPole.base := by
    rw [QuadraticAlgebra.norm_def]
    change 0*0+(-5684341886080801486968994140625)*0*1-(X^47+5^88)*1*1 = -(X^47+5^88:B[X])
    ring
  have hc : z.norm.coeff 47 = -1 := by rw [hn,coeff_neg,DPole.base_coeff]
  refine ⟨DPole.I p l,p,k,hk,Or.inr rfl,hm,hd,pin_pair hv,
    ⟨_,hnear,-affine (-(C e*X^24)),by ring⟩,?_,?_,?_⟩
  · rw [hn,natDegree_neg,DPole.base,←map_ofNat (C : B →+* B[X]) 5,←map_pow,
      natDegree_X_pow_add_C]
  · rw [hc];exact isUnit_one.neg
  · have ne : C (-1:B)*p = -p := by rw [map_neg,map_one];ring
    rw [hc,ne,hn]
    obtain ⟨E,he,hE,hD⟩ := hg
    refine ⟨-E,by rw [he];ring,?_,?_⟩
    · rw [Polynomial.map_neg];exact neg_ne_zero.mpr hE
    · rw [Polynomial.map_neg,natDegree_neg,hD]

set_option maxRecDepth 4096 in
theorem integral_y {x : B} {y : ℚ} (hy : y^2+5684341886080801486968994140625*y=(up x)^47+5^88) :
    ∃ l : B, up l=y ∧ l^2+5684341886080801486968994140625*l=x^47+5^88 := by
  rcases DPole.unit_or_den y with ⟨l,hl⟩|⟨n,hn,a,ha,heq⟩
  · refine ⟨l,hl,upInj ?_⟩
    simpa only [map_add,map_pow,map_mul,map_ofNat,hl] using hy
  · have hu : a^2+5684341886080801486968994140625*a*2^n=(x^47+5^88)*(2^n)^2 := by
      apply upInj
      simp only [map_add,map_mul,map_pow,map_ofNat,←heq]
      linear_combination (2^n)^2*hy
    have hd := congrArg down hu
    simp only [map_pow,map_mul,map_add,map_ofNat,show (2:GoodTwo.K)=0 by decide,zero_pow hn.ne',
      zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hd
    exact False.elim (pow_ne_zero 2 ha hd)

end
end F547Half.DOverlap

/- Adapted from Part112. -/
section
namespace F547Half.DOverlap
open Polynomial GoodTwo DLocalTwo F547BoundedPole F547Profile
open LocalTwo (B down downP downSurj up upP upInj translate)
noncomputable section
local instance : CharZero B := baseZero
local instance : Algebra Integral Rational := chartAlgebra

set_option maxRecDepth 4096 in
theorem polyDiv {d : B[X]} (hd : d.Monic) (t e : B[X]) (m : ℕ) :
    (d*t+2^m*e) /ₘ d=t+2^m*(e /ₘ d) := by
  rw [add_divByMonic,mul_divByMonic_cancel_left t hd,
    ←map_ofNat (C : B →+* B[X]) 2,←map_pow, C_mul',C_mul',smul_divByMonic]


set_option maxRecDepth 4096 in
theorem qaDiv {d : B[X]} (hd : d.Monic) (t e : Integral) (m : ℕ) :
    let w := affine d*t+2^m*e
    ∃ r : Integral,
      (t+2^m*r).re=w.re /ₘ d ∧ (t+2^m*r).im=w.im /ₘ d := by
  refine ⟨⟨e.re /ₘ d,e.im /ₘ d⟩,?_,?_⟩
  · rw [←map_ofNat affine 2,←map_pow]
    change t.re + (2^m * (e.re /ₘ d)+(X^47+5^88)*0*(e.im /ₘ d))=
      ((d*t.re+(X^47+5^88)*0*t.im)+(2^m*e.re+(X^47+5^88)*0*e.im)) /ₘ d
    simp only [mul_zero,zero_mul,add_zero]
    exact (polyDiv hd t.re e.re m).symm
  · rw [←map_ofNat affine 2,←map_pow]
    change t.im + (2^m*(e.im /ₘ d)+0*(e.re /ₘ d)+(-5684341886080801486968994140625)*0*(e.im /ₘ d))=
      ((d*t.im+0*t.re+(-5684341886080801486968994140625)*0*t.im)+(2^m*e.im+0*e.re+(-5684341886080801486968994140625)*0*e.im)) /ₘ d
    simp only [mul_zero,zero_mul,add_zero]
    exact (polyDiv hd t.im e.im m).symm

set_option maxRecDepth 4096 in
theorem exactDivision {u w t e : Integral} {m M : ℕ} (hm : 0 < m) (hw : DLocalTwo.red w ≠ 0)
    (hu : IsUnit u.norm.leadingCoeff) (he : w=u*t+2^m*e)
    (hN : w.norm.natDegree ≤ M+u.norm.natDegree) :
    ∃ k : Integral, DLocalTwo.red k ≠ 0 ∧ k.norm.natDegree ≤ M ∧ ∃ d, k=t+2^m*d := by
  obtain ⟨c,hc⟩ := hu.exists_right_inv
  let D := u.norm * C c
  have hD : D.Monic := by rw [Monic.def,leadingCoeff_mul,leadingCoeff_C,hc]
  have hc' : C c ≠ 0 := fun h => hD.ne_zero (by unfold D; rw [h,mul_zero])
  have hn' : u.norm ≠ 0 := fun h => hD.ne_zero (by unfold D; rw [h,zero_mul])
  have hdeg : D.natDegree = u.norm.natDegree := by rw [natDegree_mul hn' hc',natDegree_C,add_zero]
  let v := star u*affine (C c)
  have hdeg' : v.norm.natDegree ≤ u.norm.natDegree := by
    unfold v affine
    rw [map_mul,QuadraticAlgebra.norm_star,QuadraticAlgebra.norm_algebraMap]
    have hb := natDegree_mul_le (p:=u.norm) (q:=(C c)^2)
    rw [natDegree_pow,natDegree_C] at hb
    omega
  have hv : w*v=affine D*t+2^m*(e*v) := by
    have hstar : u*star u=affine u.norm := (QuadraticAlgebra.algebraMap_norm_eq_mul_star u).symm
    rw [he]
    unfold D v
    rw [map_mul,←hstar];ring
  have hwv : Bounded (M+2*D.natDegree) (w*v).re (w*v).im := by
    rw [←integralBounds,map_mul]
    have hb := natDegree_mul_le (p:=w.norm) (q:=v.norm)
    omega
  obtain ⟨r,hr,hr'⟩ := qaDiv hD t (e*v) m
  refine ⟨t+2^m*r,?_,?_,r,rfl⟩
  · rw [map_add, redPow hm,add_zero]
    intro ht
    apply hw
    rw [he,map_add,map_mul,ht,mul_zero,redPow hm,zero_add]
  · rw [integralBounds,hr,hr']
    rw [hv] at hwv
    exact ⟨by simpa only [Nat.add_sub_cancel] using monic_div_bound hD hwv.1,
      by simpa only [Nat.add_sub_cancel] using monic_div_bound hD hwv.2⟩


set_option maxRecDepth 4096 in
theorem big_degree (I L : Ideal Integral) (u : Integral) (g l : Fiber)
    (hu : IsUnit u.norm.leadingCoeff) (hu0 : DLocalTwo.red u ≠ 0)
    (n : ℕ) (h : L^n=Ideal.span {u}*I)
    (hg : g ≠ 0) (he : (I.map DLocalTwo.red)^exponent=Ideal.span {g})
    (hl : l ≠ 0) (hf : (L.map DLocalTwo.red)^exponent=Ideal.span {l}) :
    n*l.norm.natDegree=g.norm.natDegree+exponent*u.norm.natDegree := by
  let _ := ASDomain chartTwentyThree
  have hh : (L.map DLocalTwo.red)^n=Ideal.span {DLocalTwo.red u}*(I.map DLocalTwo.red) := by
    rw [←Ideal.map_pow,h,Ideal.map_mul,Ideal.map_span,Set.image_singleton]
  have hpr : Ideal.span {l^n}=Ideal.span {g*(DLocalTwo.red u)^exponent} := by
    rw [←Ideal.span_singleton_pow,←hf,←pow_mul,mul_comm exponent n,pow_mul,hh,mul_pow,
       he,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,mul_comm g]
  have hd := fiber_degree (pow_ne_zero n hl) (mul_ne_zero hg (pow_ne_zero exponent hu0)) hpr
  rw [map_pow,map_mul,map_pow,natDegree_pow,natDegree_mul (ASNormNe chartTwentyThree hg)
    (pow_ne_zero _ (ASNormNe chartTwentyThree hu0)),natDegree_pow,redNormDegree hu] at hd
  exact hd

set_option maxRecDepth 4096 in
theorem approxAt (I L : Ideal Rational) (hi : Good I) (hl : Good L)
    (n : ℕ) (u : Integral) (hu : DLocalTwo.red u ≠ 0)
    (hu' : ∃ p : B[X], p.Monic ∧ u ∣ affine p)
    (h : (L.comap inc)^(2^n)=Ideal.span {u}*(I.comap inc)) :
    ∃ g : Fiber, g ≠ 0 ∧ ((I.comap inc).map DLocalTwo.red)^exponent=Ideal.span {g} ∧
      Approx (I.comap inc) g.norm.natDegree (n+1) := by
  let _ := ASDomain chartTwentyThree
  obtain ⟨g,hg,he⟩ := residuePrincipal I hi
  obtain ⟨l,hl,hf⟩ := residuePrincipal L hl
  obtain ⟨p,hp,hd⟩ := hu'
  have hun := normUnit hp hd
  obtain ⟨w,hw,hN,t,ht,e,he'⟩ := first _ _ hl hf
  rw [pow_one] at he'
  obtain ⟨q,hq,c,hc⟩ := powerApprox _ ht he' n
  rw [←pow_mul,mul_comm exponent (2^n),pow_mul,h,mul_pow,Ideal.span_singleton_pow] at hq
  obtain ⟨b,hb,rfl⟩ := Ideal.mem_span_singleton_mul.mp hq
  have hN' : (w^(2^n)).norm.natDegree ≤ g.norm.natDegree+(u^exponent).norm.natDegree := by
    rw [map_pow,map_pow,natDegree_pow,natDegree_pow]
    rw [←big_degree _ _ u g l hun hu (2^n) h hg he hl hf]
    exact Nat.mul_le_mul_left _ hN
  have hw' : DLocalTwo.red (w^(2^n)) ≠ 0 := by rw [map_pow];exact pow_ne_zero _ hw
  have hu' : IsUnit (u^exponent).norm.leadingCoeff := by rw [map_pow,leadingCoeff_pow];exact hun.pow _
  obtain ⟨k,hk,hk',d,hd⟩ := exactDivision (Nat.succ_pos n) hw' hu' hc hN'
  exact ⟨g,hg,he,k,hk,hk',b,hb,d,hd⟩

set_option maxRecDepth 4096 in
theorem cancelTwo (J : Ideal Rational) :
    ∀ t : Integral, 2*t ∈ (J.comap inc)^exponent → t ∈ (J.comap inc)^exponent := by
  intro t ht
  rw [←contractPow,Ideal.mem_comap,map_mul] at ht
  rw [←contractPow,Ideal.mem_comap]
  have h : IsUnit (inc 2) := by
    let _ := awayChart
    exact IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
  exact ((J^exponent).unit_mul_mem_iff_mem h).mp ht

set_option maxRecDepth 4096 in
theorem closeTop {n k : ℕ} (J : Ideal Rational) {g : Fiber}
    (he : ((J.comap inc).map DLocalTwo.red)^exponent=Ideal.span {g})
    (ha : Approx (J.comap inc) g.norm.natDegree (n+1))
    (q : B[X]) (H : Integral) (ε : B) (hq : q.Monic)
    (hd : ∀ t ∈ (J.comap inc)^exponent, q ∣ t.norm) (hk : 0 < k) (hn : k ≤ n)
    (hH : DLocalTwo.red H ≠ 0) (hb : H.norm.natDegree ≤ q.natDegree)
    (hε : H.norm.coeff q.natDegree=ε)
    (haH : Near ((J.comap inc)^exponent) k H) :
    TopAgree k q.natDegree H.norm (C ε*q) := by
  obtain ⟨Y,hy,hy',haY⟩ := ha
  change Near ((J.comap inc)^exponent) (n+1) Y at haY
  rw [← Ideal.map_pow] at he
  have hdeg := match_degree hq he hd haY hy' hy haH hk hH hb
  obtain ⟨G,⟨t,ht,e,hGe⟩,hGn,E,hE⟩ := extend_one he (cancelTwo J)
    (haY.weaken (Nat.succ_le_succ hn)) hy' hy haH (by rwa [hdeg])
  rw [hdeg] at hGn
  apply normCoeff G H t e q ε k hq hGn (hd _ ht) hGe _ hε
  have hH' := (integralBounds _ _).mp hb
  have hG' := (integralBounds _ _).mp hGn
  obtain ⟨h1,h2⟩ := decompose hE
  have hev := bounded_diff hH' hG' h1 h2
  have heq (z : Integral) : z.norm=normPoly (X^47+5^88) 5684341886080801486968994140625 z.re z.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  rw [heq,heq G,h1,h2]
  exact (d_norm_linear_top H.re H.im E.re E.im _ hH' hev hk).symm


set_option maxRecDepth 4096 in
theorem norm_translate {D E : Type*} [CommRing D] [CommRing E] (φ : D →+* E)
    {A B : D} {F G : E} (c : E)
    (ha : φ A = F+G*c-c^2) (hb : φ B = G-2*c) (k : QuadraticAlgebra D A B) :
    QuadraticAlgebra.norm (translate φ c ha hb k) = φ (QuadraticAlgebra.norm k) := by
  rw [QuadraticAlgebra.norm_def,QuadraticAlgebra.norm_def]
  change (φ k.re - c*φ k.im)*(φ k.re-c*φ k.im) + G*(φ k.re-c*φ k.im)*φ k.im -
    F*φ k.im*φ k.im = _
  simp only [map_sub,map_mul,map_add,ha,hb]
  ring


set_option maxRecDepth 4096 in
theorem norm_inc (k : Integral) :
    (inc k).norm = k.norm.map up := by
  unfold inc
  exact norm_translate _ _ _ _ _



set_option maxRecDepth 4096 in
theorem Pinned.norm_dvd {I : Ideal Rational} {p : B[X]} (hi : Pinned I p)
    (hp : p.Monic) (n : ℕ) (t : Integral) (ht : t ∈ (I.comap inc)^n) :
    p^n ∣ t.norm := by
  have h' : I^n*(I^n).map (F511Half.Ideals.conjugate d47f) = Ideal.span {F511Half.Ideals.embed d47f (upP (p^n))} := by
    rw [Ideal.map_pow,←mul_pow,hi,Ideal.span_singleton_pow,inc_affine,map_pow,map_pow]
  rw [←contractPow,Ideal.mem_comap] at ht
  apply (Polynomial.map_dvd_map up upInj (hp.pow n)).mp
  rw [←norm_inc]
  apply F511Half.Ideals.reflectDvd d47f
  change F511Half.Ideals.embed d47f (upP (p^n)) ∣ algebraMap ℚ[X] Rational (inc t).norm
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,←Ideal.mem_span_singleton,←h']
  exact Ideal.mul_mem_mul ht (Ideal.mem_map_of_mem (F511Half.Ideals.conjugate d47f) ht)

set_option maxRecDepth 4096 in
theorem Near.pow {I : Ideal Integral} {H : Integral} {k : ℕ} (h : Near I k H) (e : ℕ) :
    Near (I^e) k (H^e) := by
  obtain ⟨t,ht,c,hc⟩ := h
  have hh : (2:Integral)^k ∣ H-t := ⟨c,by rw [hc,add_sub_cancel_left]⟩
  obtain ⟨b,hb⟩ := dvd_trans hh (sub_dvd_pow_sub_pow H t e)
  exact ⟨t^e,Ideal.pow_mem_pow ht e,b,by linear_combination hb⟩

end
end F547Half.DOverlap

end

section
namespace F547Half.DOverlap
open Polynomial GoodTwo DLocalTwo F547Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

variable {I L : Ideal Rational} {p : B[X]} {H u : Integral} {k n d i : ℕ}

set_option maxRecDepth 4096 in
theorem full_unit {q : B[X]} (hd : q.natDegree=d) (hu : IsUnit (q.coeff d)) :
    Full down d q := by
  subst d
  change IsUnit q.leadingCoeff at hu
  exact ⟨fun h => (hu.map down).ne_zero (by
    change down (q.coeff q.natDegree)=0
    rw [←coeff_map,h,coeff_zero]),natDegree_map_eq_of_isUnit_leadingCoeff down hu⟩

set_option maxRecDepth 4096 in
theorem Origin.power (ho : Origin I p H k d i) :
    Perturb down k (d*exponent) i (C (H.norm.coeff d ^ exponent) * p^exponent) (H^exponent).norm := by
  obtain ⟨hk,_,_,_,_,_,hd,hu,hg⟩ := ho
  have h := hg.odd_pow (full_unit hd hu) hk (by decide) exponent_odd
  rw [mul_pow,←map_pow] at h
  rw [map_pow QuadraticAlgebra.norm]
  exact h

set_option maxRecDepth 4096 in
theorem Origin.not_deep (ho : Origin I p H k d i)
    (hL : Good L) (hu : DLocalTwo.red u ≠ 0)
    (hu' : ∃ p : B[X], p.Monic ∧ u ∣ affine p)
    (hh : (L.comap inc)^(2^k)=Ideal.span {u}*(I.comap inc)) : False := by
  have hpw := ho.power
  obtain ⟨hk,hi,hp,hpd,hpin,hnear,hd,hlc,_⟩ := ho
  obtain ⟨g,_,he,ha⟩ := approxAt I L (hpin.good hp) hL k u hu hu' hh
  have hr : DLocalTwo.red H ≠ 0 := by
    intro h
    apply (full_unit hd hlc).1
    change LocalTwo.downP H.norm=0
    rw [←redNorm,h];simp [QuadraticAlgebra.norm_def]
  have hrr : DLocalTwo.red (H^exponent) ≠ 0 := by
    let _ := ASDomain chartTwentyThree
    rw [map_pow];exact pow_ne_zero _ hr
  have hdeg : (H^exponent).norm.natDegree=(p^exponent).natDegree := by
    rw [map_pow,natDegree_pow,natDegree_pow,hpd,hd]
  have hcoeff : (H^exponent).norm.coeff (p^exponent).natDegree=H.norm.coeff d ^ exponent := by
    rw [←hdeg,coeff_natDegree,map_pow,leadingCoeff_pow,←hd,coeff_natDegree]
  have hc := closeTop I he ha (p^exponent) (H^exponent) _ (hp.pow _) (hpin.norm_dvd hp _)
    hk le_rfl hrr hdeg.le hcoeff (hnear.pow _)
  rw [natDegree_pow,hpd,mul_comm exponent d] at hc
  exact hpw.no_top (by omega) (by decide) hc.symm

set_option maxRecDepth 4096 in
theorem Origin.stop (ho : Origin I p H k d i) :
    ∃ (n : ℕ) (L : Ideal Rational) (u : Integral), n < k ∧ ¬HasHalf L ∧
      Good L ∧ DLocalTwo.red u ≠ 0 ∧ (∃ q : B[X], q.Monic ∧ u ∣ affine q) ∧
      (L.comap inc)^(2^n)=Ideal.span {u}*(I.comap inc) := by
  have hpin := ho.2.2.2.2.1
  obtain ⟨n,L,u,hn,hstop,hL,hu,hup,he⟩ := maximal k I (hpin.good ho.2.2.1)
  have hne : n ≠ k := by intro e;subst n;exact ho.not_deep hL hu hup he
  exact ⟨n,L,u,lt_of_le_of_ne hn hne,hstop.resolve_left hne,hL,hu,hup,he⟩

end
end F547Half.DOverlap

end

/- Adapted from Part113. -/
section
namespace F547Half.DOverlap
open Polynomial GoodTwo DLocalTwo F547Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero
abbrev barIntegral : Integral ≃ₐ[B[X]] Integral := QuadraticAlgebra.starAlgEquiv

variable {I L : Ideal Rational} {p q : B[X]} {H u : Integral} {k n d i : ℕ}

set_option maxRecDepth 4096 in
theorem Pinned.integral (hi : Pinned I p) (hp : p.Monic) :
    I.comap inc * (I.comap inc).map barIntegral = Ideal.span {affine p} := by
  have hf : (I.comap inc).map barIntegral = (I.map (F511Half.Ideals.conjugate d47f)).comap inc := by
    apply Ideal.ext
    intro a
    rw [Ideal.mem_map_iff_of_surjective _ barIntegral.surjective,Ideal.mem_comap,
      Ideal.mem_map_iff_of_surjective _ (F511Half.Ideals.conjugate d47f).surjective]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨inc t,ht,(incStar t).symm⟩
    · rintro ⟨t,ht,he⟩
      change star t=inc a at he
      refine ⟨star a,?_,star_star a⟩
      rw [Ideal.mem_comap,incStar,←he,star_star]
      exact ht
  have hn : red (affine p) ≠ 0 := by
    rw [affineRed]
    exact (map_ne_zero_iff _ QuadraticAlgebra.algebraMap_injective).mpr (hp.map down).ne_zero
  rw [hf,←contractMul,hi,contractPrimitive hn]

set_option maxRecDepth 4096 in
theorem affine_dvd (h : affine p ∣ affine q) : p ∣ q := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z.re,?_⟩
  have hh := congrArg QuadraticAlgebra.re hz
  change q = p*z.re+(X^47+5^88)*0*z.im at hh
  simpa using hh

set_option maxRecDepth 4096 in
theorem norm_link (hi : Pinned I p) (hp : p.Monic) (hl : Pinned L q) (hq : q.Monic)
    (hh : (L.comap inc)^n=Ideal.span {u}*(I.comap inc)) :
    u.norm*p = C u.norm.leadingCoeff*q^n := by
  have he : Ideal.span {affine (q^n)} = Ideal.span {affine (u.norm*p)} := by
    rw [map_pow,←Ideal.span_singleton_pow,←hl.integral hq,mul_pow,←Ideal.map_pow,hh,
      Ideal.map_mul,mul_mul_mul_comm,hi.integral hp,Ideal.map_span,Set.image_singleton,
      Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,map_mul]
    have hstar : u * barIntegral u=affine u.norm :=
      (QuadraticAlgebra.algebraMap_norm_eq_mul_star u).symm
    rw [hstar]
  have h1 := affine_dvd (Ideal.span_singleton_le_span_singleton.mp he.le)
  have h2 := affine_dvd (Ideal.span_singleton_le_span_singleton.mp he.ge)
  have h := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (hq.pow n) h2
    (natDegree_le_of_dvd h1 (hq.pow n).ne_zero)
  rw [leadingCoeff_mul,hp.leadingCoeff,mul_one] at h
  exact h

set_option maxRecDepth 4096 in
theorem Near.scale {J : Ideal Integral} (h : Near J k H) (u : Integral) :
    Near (Ideal.span {u}*J) k (u*H) := by
  obtain ⟨t,ht,c,hc⟩ := h
  exact ⟨u*t,Ideal.mul_mem_mul (Ideal.subset_span (by simp)) ht,u*c,by rw [hc];ring⟩

set_option maxRecDepth 4096 in
theorem Near.rise {J : Ideal Integral} (h : Near J 1 H) (n : ℕ) :
    Near (J^(2^n)) (n+1) (H^(2^n)) := by
  obtain ⟨t,ht,c,hc⟩ := h
  rw [pow_one] at hc
  exact powerApprox _ ht hc n

set_option maxRecDepth 4096 in
theorem PerturbFlip {a b : B[X]} (h : Perturb down k d i a b) :
    Perturb down k d i b a := by
  obtain ⟨E,he,hE,hd⟩ := h
  exact ⟨-E,by rw [he];ring,by rw [Polynomial.map_neg];exact neg_ne_zero.mpr hE,
    by rw [Polynomial.map_neg,natDegree_neg,hd]⟩

end
end F547Half.DOverlap

end

section
namespace F547Half.DOverlap
open Polynomial GoodTwo DLocalTwo F547Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

structure Signal (I : Ideal Integral) (p : B[X]) (H : Integral) (k i : ℕ) : Prop where
  depth : 0 < k
  gap : 0 < i ∧ i ≤ 23
  near : Near I k H
  degree : H.norm.natDegree = p.natDegree
  unit : IsUnit H.norm.leadingCoeff
  error : Perturb down k p.natDegree i (C H.norm.leadingCoeff * p) H.norm

variable {I L : Ideal Rational} {J : Ideal Integral} {p q : B[X]} {H G u : Integral} {k n d i j : ℕ}

set_option maxRecDepth 4096 in
theorem Origin.signal (ho : Origin I p H k d i) : Signal (I.comap inc) p H k i := by
  obtain ⟨hk,hi,_,hd,_,hn,hD,hu,he⟩ := ho
  subst d
  rw [← hD,coeff_natDegree] at hu
  rw [← hD,coeff_natDegree,hD] at he
  exact ⟨hk,by omega,hn,hD,hu,he⟩

set_option maxRecDepth 4096 in
theorem Signal.full (a : Signal J p H k i) : Full down p.natDegree H.norm := by
  apply full_unit a.degree
  rw [←a.degree,coeff_natDegree]
  exact a.unit

set_option maxRecDepth 4096 in
theorem Signal.odd (a : Signal J p H k i) :
    Signal (J^exponent) (p^exponent) (H^exponent) k i := by
  refine ⟨a.depth,a.gap,a.near.pow _,?_,?_,?_⟩
  · rw [map_pow,natDegree_pow,natDegree_pow,a.degree]
  · rw [map_pow,leadingCoeff_pow];exact a.unit.pow _
  · have h := a.error.odd_pow a.full a.depth (by decide) exponent_odd
    rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm exponent]
    rw [mul_pow] at h;exact h

set_option maxRecDepth 4096 in
theorem Signal.rise (a : Signal J p H 1 i) (n : ℕ) :
    Signal (J^(2^n)) (p^(2^n)) (H^(2^n)) (n+1) i := by
  refine ⟨Nat.succ_pos n,a.gap,a.near.rise n,?_,?_,?_⟩
  · rw [map_pow,natDegree_pow,natDegree_pow,a.degree]
  · rw [map_pow,leadingCoeff_pow];exact a.unit.pow _
  · have h := a.error.pow_two a.full a.depth a.gap.1 n
    rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm (2^n:ℕ)]
    rw [mul_pow,add_comm 1 n] at h;exact h

set_option maxRecDepth 4096 in
theorem Signal.scale (a : Signal J p H k i) (hu : IsUnit u.norm.leadingCoeff)
    (he : u.norm*p=C u.norm.leadingCoeff*q) (hp : p.Monic) :
    Signal (Ideal.span {u}*J) q (u*H) k i := by
  have hun : u.norm ≠ 0 := leadingCoeff_ne_zero.mp hu.ne_zero
  have hn : H.norm ≠ 0 := leadingCoeff_ne_zero.mp a.unit.ne_zero
  have hd : u.norm.natDegree+p.natDegree=q.natDegree := by
    rw [←natDegree_mul hun hp.ne_zero,he,natDegree_C_mul hu.ne_zero]
  refine ⟨a.depth,a.gap,a.near.scale _,?_,?_,?_⟩
  · rw [map_mul,natDegree_mul hun hn,a.degree,hd]
  · rw [map_mul,leadingCoeff_mul];exact hu.mul a.unit
  · have h := a.error.mul_left (full_unit (q:=u.norm) rfl (by rw [coeff_natDegree];exact hu))
    rw [map_mul QuadraticAlgebra.norm,leadingCoeff_mul,map_mul,←hd]
    rw [show C u.norm.leadingCoeff*C H.norm.leadingCoeff*q =
        u.norm*(C H.norm.leadingCoeff*p) by rw [mul_left_comm u.norm, he];ring]
    exact h

set_option maxRecDepth 4096 in
theorem Signal.red_ne (a : Signal J p H k i) : red H ≠ 0 := by
  intro h
  apply a.full.1
  change LocalTwo.downP H.norm=0
  rw [←redNorm,h];simp [QuadraticAlgebra.norm_def]

set_option maxRecDepth 4096 in
theorem Signal.clash (a : Signal J p H k i) (b : Signal J p G n j) (hne : i ≠ j)
    {g : Fiber} (he : J.map red = Ideal.span {g}) (hd : g.norm.natDegree=p.natDegree)
    (hs : ∀ t : Integral, 2*t ∈ J → t ∈ J) : False := by
  have htop := compare he hs (b.near.weaken (min_le_right k n))
    (b.degree.trans hd.symm).le b.red_ne (a.near.weaken (min_le_left k n))
    (a.degree.trans hd.symm).le (lt_min a.depth b.depth)
  dsimp at htop
  rw [hd,←a.degree,coeff_natDegree,a.degree,←b.degree,coeff_natDegree,b.degree] at htop
  have hA := (PerturbFlip a.error).mul_left
    (full_unit (q:=C G.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact b.unit))
  have hB := (PerturbFlip b.error).mul_left
    (full_unit (q:=C H.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact a.unit))
  rw [zero_add,mul_left_comm (C G.norm.leadingCoeff) (C H.norm.leadingCoeff)] at hA
  rw [zero_add] at hB
  exact hA.separate_min hB a.gap.2 b.gap.2 hne (by decide) htop

end
end F547Half.DOverlap

end

section
namespace F547Half.DOverlap
open Polynomial GoodTwo DLocalTwo F547Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

def Frontier (L : Ideal Rational) : Prop :=
  ∃ (q : B[X]) (G : Integral) (j : ℕ), q.Monic ∧ Pinned L q ∧ (0 < j ∧ j < 23) ∧
    Signal ((L.comap inc)^exponent) (q^exponent) G 1 j

set_option maxRecDepth 4096 in
theorem exact_escape {x y : ℚ} (hy : y^2+5684341886080801486968994140625*y=x^47+5^88)
    (hn : ¬∃ a : LocalTwo.B, LocalTwo.up a=x) :
    ∃ L : Ideal Rational, Good L ∧ ¬HasHalf L ∧ ¬Frontier L := by
  obtain ⟨I,p,k,ho⟩ := pole_origin hn hy
  obtain ⟨n,L,u,_,hstop,hL,hu,⟨r,hr,hru⟩,he⟩ := ho.stop
  refine ⟨L,hL,hstop,?_⟩
  rintro ⟨q,G,j,hq,hpin,hj,hG⟩
  have hp := ho.2.2.1
  have hi := ho.2.1
  have hlink := norm_link ho.2.2.2.2.1 hp hpin hq he
  have hA := (ho.signal.scale (normUnit hr hru) hlink hp).odd
  rw [←he,←pow_mul,←pow_mul q,mul_comm (2^n:ℕ) exponent,pow_mul,pow_mul q] at hA
  have hB := hG.rise n
  obtain ⟨g,_,hg⟩ := residuePrincipal L hL
  have hg' : (((L.comap inc)^exponent)^(2^n)).map red = Ideal.span {g^(2^n)} := by
    rw [Ideal.map_pow,Ideal.map_pow,hg,Ideal.span_singleton_pow]
  have hd : (g^(2^n)).norm.natDegree=((q^exponent)^(2^n)).natDegree := by
    rw [map_pow,pin_fiber hpin hq hg,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
      hq.natDegree_map]
  have hs : ∀ t : Integral, 2*t ∈ ((L.comap inc)^exponent)^(2^n) →
      t ∈ ((L.comap inc)^exponent)^(2^n) := by
    rw [←pow_mul,mul_comm exponent,pow_mul,←contractPow]
    exact cancelTwo _
  exact hA.clash hB (by omega) hg' hd hs

end
end F547Half.DOverlap
end

namespace F547Half.DOverlap
open Polynomial DLocalTwo Ideals
open F511Half.Ideals
open LocalTwo (B down up upP upInj)
noncomputable section
local instance : CharZero B := baseZero

set_option maxRecDepth 4096 in
theorem pin_rational {I : Ideal Rational} {b u v : ℚ[X]} (hu : u ∣ d47f-v^2)
    (hI : I = Ideal.span {embed d47f b} * pairIdeal d47f u v) :
    I*I.map (conjugate d47f)= Ideal.span {embed d47f ((normalize b)^2 * normalize u)} := by
  have HB : Ideal.span {embed d47f b} = Ideal.span {embed d47f (normalize b)} := by
    apply le_antisymm
    · exact Ideal.span_singleton_le_span_singleton.mpr
        (map_dvd _ (normalize_dvd_iff.mpr dvd_rfl))
    · exact Ideal.span_singleton_le_span_singleton.mpr
        (map_dvd _ (dvd_normalize_iff.mpr dvd_rfl))
  have he : conjugate d47f (embed d47f b) = embed d47f b := (conjugate d47f).commutes _
  rw [hI,Ideal.map_mul,mul_mul_mul_comm,Ideal.map_span,Set.image_singleton,he,HB,
    pairNormalize d47f u v,pair_conj sep47 (normalize_dvd_iff.mpr hu),
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,
    map_mul,map_pow,sq]

set_option maxRecDepth 4096 in
theorem Good.normal {I : Ideal Rational} (hi : Good I) :
    ∃ (b u v : ℚ[X]) (q : B[X]), b ≠ 0 ∧ u.Monic ∧ u ∣ d47f-v^2 ∧
      I = Ideal.span {embed d47f b} * pairIdeal d47f u v ∧
      q.Monic ∧ Pinned I q ∧ upP q=(normalize b)^2 * u := by
  obtain ⟨b,u,v,hb,hu,hI⟩ := normalPair (f:=d47f) I hi.nonzero
  have ho := pin_rational hu hI
  obtain ⟨p,hp,hpI⟩ := hi
  rw [inc_affine] at hpI
  have H : embed d47f (upP p)*embed d47f (upP p) ∈ I*I.map (conjugate d47f) := by
    have hm := Ideal.mem_map_of_mem (conjugate d47f) hpI
    rw [show conjugate d47f (embed d47f (upP p)) = embed d47f (upP p) from (conjugate d47f).commutes _] at hm
    exact Ideal.mul_mem_mul hpI hm
  rw [ho,Ideal.mem_span_singleton,←map_mul] at H
  have hdiv := reflectDvd d47f _ _ H
  have hu0 : u ≠ 0 := ne_zero_of_dvd_ne_zero (notFSquare (f:=d47f)
    (by exact natDegree_X_pow_sub_C _) v) hu
  have hmu := monic_normalize hu0
  obtain ⟨q,hq,hq'⟩ := COverlap.lift_monic (hp.mul hp) (((monic_normalize hb).pow 2).mul hmu)
    (by rw [map_mul];exact hdiv)
  refine ⟨b,normalize u,v,q,hb,hmu,normalize_dvd_iff.mpr hu,?_,hq,?_,hq'⟩
  · rw [hI,pairNormalize d47f u v]
  · rw [Pinned,inc_affine,hq',ho]
end
end F547Half.DOverlap
