import Conjectures.Goldbach.Anon16Fermat5p17.ANear
import Conjectures.Goldbach.Anon16Fermat5p17.AWitness

section
/- Adapted from Anon16Fermat5p11.Part112 by bangbangcow. -/
section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517BoundedPole F517Profile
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
    change t.re + (2^m * (e.re /ₘ d)+(X^17+5^16)*0*(e.im /ₘ d))=
      ((d*t.re+(X^17+5^16)*0*t.im)+(2^m*e.re+(X^17+5^16)*0*e.im)) /ₘ d
    simp only [mul_zero,zero_mul,add_zero]
    exact (polyDiv hd t.re e.re m).symm
  · rw [←map_ofNat affine 2,←map_pow]
    change t.im + (2^m*(e.im /ₘ d)+0*(e.re /ₘ d)+(-390625)*0*(e.im /ₘ d))=
      ((d*t.im+0*t.re+(-390625)*0*t.im)+(2^m*e.im+0*e.re+(-390625)*0*e.im)) /ₘ d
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
  let _ := ASDomain chartSeventeen
  have hh : (L.map CLocalTwo.red)^n=Ideal.span {CLocalTwo.red u}*(I.map CLocalTwo.red) := by
    rw [←Ideal.map_pow,h,Ideal.map_mul,Ideal.map_span,Set.image_singleton]
  have hpr : Ideal.span {l^n}=Ideal.span {g*(CLocalTwo.red u)^exponent} := by
    rw [←Ideal.span_singleton_pow,←hf,←pow_mul,mul_comm exponent n,pow_mul,hh,mul_pow,
       he,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,mul_comm g]
  have hd := fiber_degree (pow_ne_zero n hl) (mul_ne_zero hg (pow_ne_zero exponent hu0)) hpr
  rw [map_pow,map_mul,map_pow,natDegree_pow,natDegree_mul (ASNormNe chartSeventeen hg)
    (pow_ne_zero _ (ASNormNe chartSeventeen hu0)),natDegree_pow,redNormDegree hu] at hd
  exact hd

theorem approxAt (I L : Ideal Rational) (hi : Good I) (hl : Good L)
    (n : ℕ) (u : Integral) (hu : CLocalTwo.red u ≠ 0)
    (hu' : ∃ p : B[X], p.Monic ∧ u ∣ affine p)
    (h : (L.comap inc)^(2^n)=Ideal.span {u}*(I.comap inc)) :
    ∃ g : Fiber, g ≠ 0 ∧ ((I.comap inc).map CLocalTwo.red)^exponent=Ideal.span {g} ∧
      Approx (I.comap inc) g.norm.natDegree (n+1) := by
  let _ := ASDomain chartSeventeen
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
  have heq (z : Integral) : z.norm=normPoly (X^17+5^16) 390625 z.re z.im := by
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
  have h' : I^n*(I^n).map (Ideals.conjugate c17f) = Ideal.span {Ideals.embed c17f (upP (p^n))} := by
    rw [Ideal.map_pow,←mul_pow,hi,Ideal.span_singleton_pow,inc_affine,map_pow,map_pow]
  rw [←contractPow,Ideal.mem_comap] at ht
  apply (Polynomial.map_dvd_map up upInj (hp.pow n)).mp
  rw [←norm_inc]
  apply Ideals.reflectDvd c17f
  change Ideals.embed c17f (upP (p^n)) ∣ algebraMap ℚ[X] Rational (inc t).norm
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,←Ideal.mem_span_singleton,←h']
  exact Ideal.mul_mem_mul ht (Ideal.mem_map_of_mem (Ideals.conjugate c17f) ht)

theorem Near.pow {I : Ideal Integral} {H : Integral} {k : ℕ} (h : Near I k H) (e : ℕ) :
    Near (I^e) k (H^e) := by
  obtain ⟨t,ht,c,hc⟩ := h
  have hh : (2:Integral)^k ∣ H-t := ⟨c,by rw [hc,add_sub_cancel_left]⟩
  obtain ⟨b,hb⟩ := dvd_trans hh (sub_dvd_pow_sub_pow H t e)
  exact ⟨t^e,Ideal.pow_mem_pow ht e,b,by linear_combination hb⟩

end
end F517Half.COverlap

end

section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517Profile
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
    let _ := ASDomain chartSeventeen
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

theorem maximal_obstruction {x y : ℚ} (hy : 5*y^2=4*x^17+1) (hn : x ≠ 1) :
    ∃ I p H k d i, Origin I p H k d i ∧
      ∃ (n : ℕ) (L : Ideal Rational) (u : Integral), n < k ∧ ¬HasHalf L ∧
        Good L ∧ CLocalTwo.red u ≠ 0 ∧ (∃ q : B[X], q.Monic ∧ u ∣ affine q) ∧
        (L.comap inc)^(2^n)=Ideal.span {u}*(I.comap inc) := by
  obtain ⟨I,p,H,k,d,i,ho⟩ := origin_of_C17 hy hn
  exact ⟨I,p,H,k,d,i,ho,ho.stop⟩
end
end F517Half.COverlap

end
end

section
/- Adapted from Anon16Fermat5p11.Part113 by bangbangcow. -/
section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero
abbrev barIntegral : Integral ≃ₐ[B[X]] Integral := QuadraticAlgebra.starAlgEquiv

variable {I L : Ideal Rational} {p q : B[X]} {H u : Integral} {k n d i : ℕ}

theorem Pinned.integral (hi : Pinned I p) (hp : p.Monic) :
    I.comap inc * (I.comap inc).map barIntegral = Ideal.span {affine p} := by
  have hf : (I.comap inc).map barIntegral = (I.map (Ideals.conjugate c17f)).comap inc := by
    apply Ideal.ext
    intro a
    rw [Ideal.mem_map_iff_of_surjective _ barIntegral.surjective,Ideal.mem_comap,
      Ideal.mem_map_iff_of_surjective _ (Ideals.conjugate c17f).surjective]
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
  change q = p*z.re+(X^17+5^16)*0*z.im at hh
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
end F517Half.COverlap

end

section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

structure Signal (I : Ideal Integral) (p : B[X]) (H : Integral) (k i : ℕ) : Prop where
  depth : 0 < k
  gap : 0 < i ∧ i ≤ 8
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

theorem scaleBits (hu : IsUnit u.norm.leadingCoeff)
    (he : u.norm*p=C u.norm.leadingCoeff*q) (hp : p.Monic)
    (ht : Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits) :
    Window k q.natDegree (C (u*H).norm.leadingCoeff*q) (u*H).norm allBits := by
  have hun : u.norm ≠ 0 := leadingCoeff_ne_zero.mp hu.ne_zero
  have hd : u.norm.natDegree+p.natDegree=q.natDegree := by
    rw [←natDegree_mul hun hp.ne_zero,he,natDegree_C_mul hu.ne_zero]
  rw [map_mul QuadraticAlgebra.norm,leadingCoeff_mul,map_mul,←hd]
  rw [show C u.norm.leadingCoeff*C H.norm.leadingCoeff*q =
        u.norm*(C H.norm.leadingCoeff*p) by rw [mul_left_comm u.norm, he];ring]
  exact ht.mul_left (full_unit (q:=u.norm) rfl (by rw [coeff_natDegree];exact hu))

theorem Signal.oddBits (a : Signal J p H k i)
    (ht : Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits) :
    Window k (p^exponent).natDegree (C (H^exponent).norm.leadingCoeff*p^exponent)
      (H^exponent).norm allBits := by
  have h := ht.odd a.full a.depth exponent_odd
  rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm exponent]
  rw [mul_pow] at h
  exact h

theorem Signal.riseBits (a : Signal J p H 1 i) (n : ℕ)
    (ht : ∃ t : K[X], Choice t ∧ Window 1 p.natDegree (C H.norm.leadingCoeff*p) H.norm t) :
    ∃ w : K[X], w ≠ allBits ∧ Window (n+1) (p^(2^n)).natDegree
      (C (H^(2^n)).norm.leadingCoeff*p^(2^n)) (H^(2^n)).norm w := by
  obtain ⟨t,hc,ht⟩ := ht
  obtain ⟨w,hw,h⟩ := ht.lifted a.full hc n
  refine ⟨w,hw,?_⟩
  rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm (2^n:ℕ)]
  rw [mul_pow] at h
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

theorem Signal.distinguish (a : Signal J p H k i) (b : Signal J p G n j)
    (ha : Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits)
    {w : K[X]} (hw : w ≠ allBits)
    (hb : Window n p.natDegree (C G.norm.leadingCoeff*p) G.norm w)
    {g : Fiber} (he : J.map red = Ideal.span {g}) (hd : g.norm.natDegree=p.natDegree)
    (hs : ∀ t : Integral, 2*t ∈ J → t ∈ J) : False := by
  have htop := compare he hs (b.near.weaken (min_le_right k n))
    (b.degree.trans hd.symm).le b.red_ne (a.near.weaken (min_le_left k n))
    (a.degree.trans hd.symm).le (lt_min a.depth b.depth)
  dsimp at htop
  rw [hd,←a.degree,coeff_natDegree,a.degree,←b.degree,coeff_natDegree,b.degree] at htop
  have h1 := full_unit (q:=C G.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact b.unit)
  have h2 := full_unit (q:=C H.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact a.unit)
  have hA := (PerturbFlip a.error).mul_left h1
  have hB := (PerturbFlip b.error).mul_left h2
  have hA' := (ha.flip a.depth).mul_left h1
  have hB' := (hb.flip b.depth).mul_left h2
  rw [zero_add,mul_left_comm (C G.norm.leadingCoeff) (C H.norm.leadingCoeff)] at hA hA'
  rw [zero_add] at hB hB'
  rcases lt_trichotomy k n with hkn|rfl|hkn
  · rw [min_eq_left hkn.le] at htop
    exact hA.no_top a.gap.2 (by decide) (htop.trans (top_of_perturb hkn hB))
  · rw [min_self] at htop
    have hf := h2.mul (b.full.left b.error b.depth (by decide))
    rw [zero_add] at hf
    exact hw (hB'.agree hA' hf htop.symm)
  · rw [min_eq_right hkn.le] at htop
    exact hB.no_top b.gap.2 (by decide) (htop.symm.trans (top_of_perturb hkn hA))

end
end F517Half.COverlap

end

section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

def Frontier (L : Ideal Rational) : Prop :=
  ∃ (q : B[X]) (G : Integral) (j : ℕ), q.Monic ∧ Pinned L q ∧ (j=1 ∨ j=2 ∨ j=5) ∧
    Signal ((L.comap inc)^exponent) (q^exponent) G 1 j ∧
    (j=1 → ∃ t : GoodTwo.K[X], Choice t ∧ Window 1 (q^exponent).natDegree
      (C G.norm.leadingCoeff*q^exponent) G.norm t)

theorem exact_escape {x y : ℚ} (hy : 5*y^2=4*x^17+1) (hn : x ≠ 1) :
    ∃ L : Ideal Rational, Good L ∧ ¬HasHalf L ∧ ¬Frontier L := by
  obtain ⟨I,p,H,k,d,i,ho,n,L,u,_,hstop,hL,hu,⟨r,hr,hru⟩,he⟩ := maximal_obstruction hy hn
  refine ⟨L,hL,hstop,?_⟩
  rintro ⟨q,G,j,hq,hpin,hj,hG,hbits⟩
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
  by_cases hij : i=j
  · have hi' : i=1 := by omega
    subst hi'
    obtain ⟨w,hw,hb⟩ := hG.riseBits n (hbits (by omega))
    have ha := (ho.signal.scale (normUnit hr hru) hlink hp).oddBits
      (scaleBits (normUnit hr hru) hlink hp ho.bits)
    rw [←pow_mul q,mul_comm (2^n:ℕ) exponent,pow_mul q] at ha
    exact hA.distinguish hB ha hw hb hg' hd hs
  exact hA.clash hB hij hg' hd hs

theorem c17_of_frontier (h : ∀ L : Ideal Rational, Good L → ¬HasHalf L → Frontier L)
    {x y : ℚ} (hy : 5*y^2=4*x^17+1) : x=1 := by
  by_contra hn
  obtain ⟨L,hL,hl,hf⟩ := exact_escape hy hn
  exact hf (h L hL hl)

end
end F517Half.COverlap

end
end
