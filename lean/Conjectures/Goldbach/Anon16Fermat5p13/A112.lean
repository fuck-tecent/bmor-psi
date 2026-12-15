import Conjectures.Goldbach.Anon16Fermat5p13.A104
import Conjectures.Goldbach.Anon16Fermat5p13.A098
import Conjectures.Goldbach.Anon16Fermat5p13.A111

/- Adapted from Anon16Fermat5p11.Part112 by bangbangcow. -/
section
namespace F513Half.COverlap
open Polynomial GoodTwo CLocalTwo F513BoundedPole F513Profile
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
    change t.re + (2^m * (e.re /ₘ d)+(X^13+5^12)*0*(e.im /ₘ d))=
      ((d*t.re+(X^13+5^12)*0*t.im)+(2^m*e.re+(X^13+5^12)*0*e.im)) /ₘ d
    simp only [mul_zero,zero_mul,add_zero]
    exact (polyDiv hd t.re e.re m).symm
  · rw [←map_ofNat affine 2,←map_pow]
    change t.im + (2^m*(e.im /ₘ d)+0*(e.re /ₘ d)+(-15625)*0*(e.im /ₘ d))=
      ((d*t.im+0*t.re+(-15625)*0*t.im)+(2^m*e.im+0*e.re+(-15625)*0*e.im)) /ₘ d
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
  let _ := ASDomain chartThirteen
  have hh : (L.map CLocalTwo.red)^n=Ideal.span {CLocalTwo.red u}*(I.map CLocalTwo.red) := by
    rw [←Ideal.map_pow,h,Ideal.map_mul,Ideal.map_span,Set.image_singleton]
  have hpr : Ideal.span {l^n}=Ideal.span {g*(CLocalTwo.red u)^exponent} := by
    rw [←Ideal.span_singleton_pow,←hf,←pow_mul,mul_comm exponent n,pow_mul,hh,mul_pow,
       he,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,mul_comm g]
  have hd := fiber_degree (pow_ne_zero n hl) (mul_ne_zero hg (pow_ne_zero exponent hu0)) hpr
  rw [map_pow,map_mul,map_pow,natDegree_pow,natDegree_mul (ASNormNe chartThirteen hg)
    (pow_ne_zero _ (ASNormNe chartThirteen hu0)),natDegree_pow,redNormDegree hu] at hd
  exact hd

theorem approxAt (I L : Ideal Rational) (hi : Good I) (hl : Good L)
    (n : ℕ) (u : Integral) (hu : CLocalTwo.red u ≠ 0)
    (hu' : ∃ p : B[X], p.Monic ∧ u ∣ affine p)
    (h : (L.comap inc)^(2^n)=Ideal.span {u}*(I.comap inc)) :
    ∃ g : Fiber, g ≠ 0 ∧ ((I.comap inc).map CLocalTwo.red)^exponent=Ideal.span {g} ∧
      Approx (I.comap inc) g.norm.natDegree (n+1) := by
  let _ := ASDomain chartThirteen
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
  have heq (z : Integral) : z.norm=normPoly (X^13+5^12) 15625 z.re z.im := by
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
  have h' : I^n*(I^n).map (Ideals.conjugate c13f) = Ideal.span {Ideals.embed c13f (upP (p^n))} := by
    rw [Ideal.map_pow,←mul_pow,hi,Ideal.span_singleton_pow,inc_affine,map_pow,map_pow]
  rw [←contractPow,Ideal.mem_comap] at ht
  apply (Polynomial.map_dvd_map up upInj (hp.pow n)).mp
  rw [←norm_inc]
  apply Ideals.reflectDvd c13f
  change Ideals.embed c13f (upP (p^n)) ∣ algebraMap ℚ[X] Rational (inc t).norm
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,←Ideal.mem_span_singleton,←h']
  exact Ideal.mul_mem_mul ht (Ideal.mem_map_of_mem (Ideals.conjugate c13f) ht)

theorem Near.pow {I : Ideal Integral} {H : Integral} {k : ℕ} (h : Near I k H) (e : ℕ) :
    Near (I^e) k (H^e) := by
  obtain ⟨t,ht,c,hc⟩ := h
  have hh : (2:Integral)^k ∣ H-t := ⟨c,by rw [hc,add_sub_cancel_left]⟩
  obtain ⟨b,hb⟩ := dvd_trans hh (sub_dvd_pow_sub_pow H t e)
  exact ⟨t^e,Ideal.pow_mem_pow ht e,b,by linear_combination hb⟩

end
end F513Half.COverlap

end

section
namespace F513Half.COverlap
open Polynomial GoodTwo CLocalTwo F513Profile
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
    let _ := ASDomain chartThirteen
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

theorem maximal_obstruction {x y : ℚ} (hy : 5*y^2=4*x^13+1) (hn : x ≠ 1) :
    ∃ I p H k d i, Origin I p H k d i ∧
      ∃ (n : ℕ) (L : Ideal Rational) (u : Integral), n < k ∧ ¬HasHalf L ∧
        Good L ∧ CLocalTwo.red u ≠ 0 ∧ (∃ q : B[X], q.Monic ∧ u ∣ affine q) ∧
        (L.comap inc)^(2^n)=Ideal.span {u}*(I.comap inc) := by
  obtain ⟨I,p,H,k,d,i,ho⟩ := origin_of_C13 hy hn
  exact ⟨I,p,H,k,d,i,ho,ho.stop⟩
end
end F513Half.COverlap

end
