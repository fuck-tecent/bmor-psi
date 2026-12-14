import Conjectures.Goldbach.Anon16Fermat5p7.Part015

namespace F57Half.Overlap
open Polynomial GoodTwo LocalTwo F57BoundedPole
noncomputable section

theorem redPow {m : ℕ} (hm : 0 < m) (e : Integral) : red (2^m*e) = 0 := by
  rw [redZero]
  exact dvd_mul_of_dvd_left (dvd_pow_self (2:Integral) hm.ne') _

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
    change t.re + (2^m * (e.re /ₘ d)+(X^7+5^8)*0*(e.im /ₘ d))=
      ((d*t.re+(X^7+5^8)*0*t.im)+(2^m*e.re+(X^7+5^8)*0*e.im)) /ₘ d
    simp only [mul_zero,zero_mul,add_zero]
    exact (polyDiv hd t.re e.re m).symm
  · rw [←map_ofNat affine 2,←map_pow]
    change t.im + (2^m*(e.im /ₘ d)+0*(e.re /ₘ d)+(-625)*0*(e.im /ₘ d))=
      ((d*t.im+0*t.re+(-625)*0*t.im)+(2^m*e.im+0*e.re+(-625)*0*e.im)) /ₘ d
    simp only [mul_zero,zero_mul,add_zero]
    exact (polyDiv hd t.im e.im m).symm

theorem exactDivision {u w t e : Integral} {m M : ℕ} (hm : 0 < m) (hw : red w ≠ 0)
    (hu : IsUnit u.norm.leadingCoeff) (he : w=u*t+2^m*e)
    (hN : w.norm.natDegree ≤ M+u.norm.natDegree) :
    ∃ k : Integral, red k ≠ 0 ∧ k.norm.natDegree ≤ M ∧ ∃ d, k=t+2^m*d := by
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

theorem fiber_le {g l : Fiber} (hl : l ≠ 0) (he : Ideal.span {l} ≤ Ideal.span {g}) :
    g.norm.natDegree ≤ l.norm.natDegree := by
  obtain ⟨r,hr⟩ := (show g ∣ l from Ideal.span_singleton_le_span_singleton.mp he)
  have hn : g.norm*r.norm ≠ 0 := by rw [← map_mul,←hr];exact ASNormNe chartSeven hl
  rw [hr,map_mul,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  exact Nat.le_add_right _ _

theorem fiber_degree {g l : Fiber} (hg : g ≠ 0) (hl : l ≠ 0) (he : Ideal.span {g}=Ideal.span {l}) :
    g.norm.natDegree=l.norm.natDegree :=
  le_antisymm (fiber_le hl he.ge) (fiber_le hg he.le)

theorem step_degree (I L : Ideal Integral) (u : Integral) (g l : Fiber)
    (hu : IsUnit u.norm.leadingCoeff) (hu0 : red u ≠ 0)
    (h : L^2=Ideal.span {u}*I)
    (hg : g ≠ 0) (he : (I.map red)^11=Ideal.span {g})
    (hl : l ≠ 0) (hf : (L.map red)^11=Ideal.span {l}) :
    2*l.norm.natDegree=g.norm.natDegree+11*u.norm.natDegree := by
  let _ := ASDomain chartSeven
  have hh : (L.map red)^2=Ideal.span {red u}*(I.map red) := by
    rw [←Ideal.map_pow,h,Ideal.map_mul,Ideal.map_span,Set.image_singleton]
  have hpr : Ideal.span {l^2}=Ideal.span {g*(red u)^11} := by
    rw [←Ideal.span_singleton_pow,←hf,←pow_mul,mul_comm 11 2,pow_mul,hh,mul_pow,
       he,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,mul_comm g]
  have hd := fiber_degree (pow_ne_zero 2 hl) (mul_ne_zero hg (pow_ne_zero 11 hu0)) hpr
  rw [map_pow,map_mul,map_pow,natDegree_pow,natDegree_mul (ASNormNe chartSeven hg)
    (pow_ne_zero _ (ASNormNe chartSeven hu0)),natDegree_pow,redNormDegree hu] at hd
  exact hd

def Approx (I : Ideal Integral) (M n : ℕ) : Prop :=
    ∃ k : Integral, red k ≠ 0 ∧ k.norm.natDegree ≤ M ∧
      ∃ t ∈ I^11, ∃ e : Integral, k=t+2^n*e

theorem first (I : Ideal Integral) (g : Fiber) (hg : g ≠ 0)
    (he : (I.map red)^11=Ideal.span {g}) : Approx I g.norm.natDegree 1 := by
  obtain ⟨k,hk,hN⟩ := lowLift g
  have hh : g ∈ (I^11).map red := by rw [Ideal.map_pow,he];exact Ideal.subset_span (by simp)
  obtain ⟨t,ht,ht'⟩ := (Ideal.mem_map_iff_of_surjective red redSurj).mp hh
  obtain ⟨e,ha⟩ := redZero.mp (show red (k-t)=0 by rw [map_sub,hk,ht',sub_self])
  refine ⟨k,by rw [hk];exact hg,hN,t,ht,e,?_⟩
  rw [pow_one];linear_combination ha

theorem next (I L : Ideal Integral) (u : Integral) (g l : Fiber)
    (hu : IsUnit u.norm.leadingCoeff) (hu0 : red u ≠ 0)
    (h : L^2=Ideal.span {u}*I)
    (hg : g ≠ 0) (he : (I.map red)^11=Ideal.span {g})
    (hl : l ≠ 0) (hf : (L.map red)^11=Ideal.span {l})
    {n : ℕ} (hn : 0 < n) (ha : Approx L l.norm.natDegree n) :
    Approx I g.norm.natDegree (n+1) := by
  let _ := ASDomain chartSeven
  obtain ⟨w,hw,hN,t,ht,e,he'⟩ := ha
  obtain ⟨q,hq,c,hc⟩ := square_lift (L^11) hn ht he'
  rw [←pow_mul,mul_comm 11 2,pow_mul,h,mul_pow,Ideal.span_singleton_pow] at hq
  obtain ⟨b,hb,rfl⟩ := Ideal.mem_span_singleton_mul.mp hq
  have hN' : (w^2).norm.natDegree ≤ g.norm.natDegree+(u^11).norm.natDegree := by
    rw [map_pow,map_pow,natDegree_pow,natDegree_pow]
    have hd := step_degree I L u g l hu hu0 h hg he hl hf
    omega
  have hw' : red (w^2) ≠ 0 := by rw [map_pow];exact pow_ne_zero _ hw
  have hu' : IsUnit (u^11).norm.leadingCoeff := by rw [map_pow,leadingCoeff_pow];exact hu.pow _
  obtain ⟨k,hk,hk',d,hd⟩ := exactDivision (Nat.succ_pos n) hw' hu' hc hN'
  exact ⟨k,hk,hk',b,hb,d,hd⟩

def Residue11 : Prop := ∀ J : Ideal Fiber, J ≠ ⊥ →
    ∃ g : Fiber, g ≠ 0 ∧ J^11=Ideal.span {g}

theorem residuePrincipal (h : Residue11) (I : Ideal Rational) (hi : Good I) :
    ∃ g : Fiber, g ≠ 0 ∧ ((I.comap inc).map red)^11=Ideal.span {g} := by
  let _ := ASDomain chartSeven
  let _ := integralNoetherian
  let _ := integralDomain
  let _ := chartAlgebra
  let _ := awayChart
  exact h _ (underNonzero redKer hi.nonzero)

theorem iterate (h : Halving) (hr : Residue11) (n : ℕ) (I : Ideal Rational) (hi : Good I)
    (g : Fiber) (hg : g ≠ 0) (he : ((I.comap inc).map red)^11=Ideal.span {g}) :
    Approx (I.comap inc) g.norm.natDegree (n+1) := by
  induction n generalizing I g with
  | zero => exact first _ _ hg he
  | succ n ih =>
    obtain ⟨L,u,hL,hu,⟨p,hp,hup⟩,huL⟩ := integralHalf h I hi
    obtain ⟨l,hl,hgl⟩ := residuePrincipal hr L hL
    exact F57Half.Overlap.next _ _ _ _ _ (normUnit hp hup) hu huL hg he hl hgl
      (Nat.succ_pos _) (ih L hL l hl hgl)

theorem boundedApprox (h : Halving) (hr : Residue11) (I : Ideal Rational) (hi : Good I)
    (g : Fiber) (hg : g ≠ 0) (he : ((I.comap inc).map red)^11=Ideal.span {g}) :
    ∀ n : ℕ, ∃ k : Integral, red k ≠ 0 ∧ k.norm.natDegree ≤ g.norm.natDegree ∧
      ∃ t ∈ (I.comap inc)^11, ∃ e : Integral, k=t+2^n*e := by
  intro n
  obtain ⟨k,hk,hN,t,ht,e,hke⟩ := iterate h hr n I hi g hg he
  refine ⟨k,hk,hN,t,ht,2*e,?_⟩
  rw [hke,pow_succ (2:Integral) n,mul_assoc]

end
end F57Half.Overlap
