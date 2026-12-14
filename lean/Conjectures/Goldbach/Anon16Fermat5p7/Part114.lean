import Conjectures.Goldbach.Anon16Fermat5p7.Part113
import Conjectures.Goldbach.Anon16Fermat5p7.Part016
import Conjectures.Goldbach.Anon16Fermat5p7.Part065

section
namespace F57Half.COverlap
open Polynomial GoodTwo CLocalTwo F57BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

theorem redPow {m : ℕ} (hm : 0 < m) (e : Integral) : CLocalTwo.red (2^m*e) = 0 := by
  rw [redZero]
  exact dvd_mul_of_dvd_left (dvd_pow_self (2:Integral) hm.ne') _

open Overlap (polyDiv fiber_degree)

theorem qaDiv {d : B[X]} (hd : d.Monic) (t e : Integral) (m : ℕ) :
    let w := affine d*t+2^m*e
    ∃ r : Integral,
      (t+2^m*r).re=w.re /ₘ d ∧ (t+2^m*r).im=w.im /ₘ d := by
  refine ⟨⟨e.re /ₘ d,e.im /ₘ d⟩,?_,?_⟩
  · rw [←map_ofNat affine 2,←map_pow]
    change t.re + (2^m * (e.re /ₘ d)+(X^7+5^6)*0*(e.im /ₘ d))=
      ((d*t.re+(X^7+5^6)*0*t.im)+(2^m*e.re+(X^7+5^6)*0*e.im)) /ₘ d
    simp only [mul_zero,zero_mul,add_zero]
    exact (polyDiv hd t.re e.re m).symm
  · rw [←map_ofNat affine 2,←map_pow]
    change t.im + (2^m*(e.im /ₘ d)+0*(e.re /ₘ d)+(-125)*0*(e.im /ₘ d))=
      ((d*t.im+0*t.re+(-125)*0*t.im)+(2^m*e.im+0*e.re+(-125)*0*e.im)) /ₘ d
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

def Approx (I : Ideal Integral) (M n : ℕ) : Prop :=
    ∃ k : Integral, CLocalTwo.red k ≠ 0 ∧ k.norm.natDegree ≤ M ∧
      ∃ t ∈ I^11, ∃ e : Integral, k=t+2^n*e

theorem first (I : Ideal Integral) (g : Fiber) (hg : g ≠ 0)
    (he : (I.map CLocalTwo.red)^11=Ideal.span {g}) : Approx I g.norm.natDegree 1 := by
  obtain ⟨k,hk,hN⟩ := lowLift g
  have hh : g ∈ (I^11).map CLocalTwo.red := by rw [Ideal.map_pow,he];exact Ideal.subset_span (by simp)
  obtain ⟨t,ht,ht'⟩ := (Ideal.mem_map_iff_of_surjective CLocalTwo.red redSurj).mp hh
  obtain ⟨e,ha⟩ := redZero.mp (show CLocalTwo.red (k-t)=0 by rw [map_sub,hk,ht',sub_self])
  refine ⟨k,by rw [hk];exact hg,hN,t,ht,e,?_⟩
  rw [pow_one];linear_combination ha

end
end F57Half.COverlap
end

section
namespace F57Half.COverlap
open Polynomial GoodTwo CLocalTwo F57BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

theorem powerApprox (I : Ideal Integral) {k t e : Integral} (ht : t ∈ I)
    (he : k=t+2*e) (n : ℕ) :
    ∃ q ∈ I^(2^n), ∃ c : Integral, k^(2^n)=q+2^(n+1)*c := by
  induction n with
  | zero => exact ⟨t,by simpa, e,by simpa⟩
  | succ n ih =>
    obtain ⟨q,hq,c,hc⟩ := ih
    rw [pow_succ (2:ℕ) n,pow_mul,pow_mul]
    exact square_lift _ (Nat.succ_pos n) hq hc

theorem residuePrincipal (I : Ideal Rational) (hi : Good I) :
    ∃ g : Fiber, g ≠ 0 ∧ ((I.comap inc).map CLocalTwo.red)^11=Ideal.span {g} := by
  let _ := ASDomain chartSeven
  let _ := integralNoetherian
  let _ := integralDomain
  let _ := chartAlgebra
  let _ := awayChart
  exact F57D7.Special.eleven _ (underNonzero redKer hi.nonzero)

theorem big_degree (I L : Ideal Integral) (u : Integral) (g l : Fiber)
    (hu : IsUnit u.norm.leadingCoeff) (hu0 : CLocalTwo.red u ≠ 0)
    (n : ℕ) (h : L^n=Ideal.span {u}*I)
    (hg : g ≠ 0) (he : (I.map CLocalTwo.red)^11=Ideal.span {g})
    (hl : l ≠ 0) (hf : (L.map CLocalTwo.red)^11=Ideal.span {l}) :
    n*l.norm.natDegree=g.norm.natDegree+11*u.norm.natDegree := by
  let _ := ASDomain chartSeven
  have hh : (L.map CLocalTwo.red)^n=Ideal.span {CLocalTwo.red u}*(I.map CLocalTwo.red) := by
    rw [←Ideal.map_pow,h,Ideal.map_mul,Ideal.map_span,Set.image_singleton]
  have hpr : Ideal.span {l^n}=Ideal.span {g*(CLocalTwo.red u)^11} := by
    rw [←Ideal.span_singleton_pow,←hf,←pow_mul,mul_comm 11 n,pow_mul,hh,mul_pow,
       he,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,mul_comm g]
  have hd := Overlap.fiber_degree (pow_ne_zero n hl) (mul_ne_zero hg (pow_ne_zero 11 hu0)) hpr
  rw [map_pow,map_mul,map_pow,natDegree_pow,natDegree_mul (ASNormNe chartSeven hg)
    (pow_ne_zero _ (ASNormNe chartSeven hu0)),natDegree_pow,redNormDegree hu] at hd
  exact hd

theorem approxAt (I L : Ideal Rational) (hi : Good I) (hl : Good L)
    (n : ℕ) (u : Integral) (hu : CLocalTwo.red u ≠ 0)
    (hu' : ∃ p : B[X], p.Monic ∧ u ∣ affine p)
    (h : (L.comap inc)^(2^n)=Ideal.span {u}*(I.comap inc)) :
    ∃ g : Fiber, g ≠ 0 ∧ ((I.comap inc).map CLocalTwo.red)^11=Ideal.span {g} ∧
      Approx (I.comap inc) g.norm.natDegree (n+1) := by
  let _ := ASDomain chartSeven
  obtain ⟨g,hg,he⟩ := residuePrincipal I hi
  obtain ⟨l,hl,hf⟩ := residuePrincipal L hl
  obtain ⟨p,hp,hd⟩ := hu'
  have hun := normUnit hp hd
  obtain ⟨w,hw,hN,t,ht,e,he'⟩ := first _ _ hl hf
  rw [pow_one] at he'
  obtain ⟨q,hq,c,hc⟩ := powerApprox _ ht he' n
  rw [←pow_mul,mul_comm 11 (2^n),pow_mul,h,mul_pow,Ideal.span_singleton_pow] at hq
  obtain ⟨b,hb,rfl⟩ := Ideal.mem_span_singleton_mul.mp hq
  have hN' : (w^(2^n)).norm.natDegree ≤ g.norm.natDegree+(u^11).norm.natDegree := by
    rw [map_pow,map_pow,natDegree_pow,natDegree_pow]
    rw [←big_degree _ _ u g l hun hu (2^n) h hg he hl hf]
    exact Nat.mul_le_mul_left _ hN
  have hw' : CLocalTwo.red (w^(2^n)) ≠ 0 := by rw [map_pow];exact pow_ne_zero _ hw
  have hu' : IsUnit (u^11).norm.leadingCoeff := by rw [map_pow,leadingCoeff_pow];exact hun.pow _
  obtain ⟨k,hk,hk',d,hd⟩ := exactDivision (Nat.succ_pos n) hw' hu' hc hN'
  exact ⟨g,hg,he,k,hk,hk',b,hb,d,hd⟩

end
end F57Half.COverlap
end
