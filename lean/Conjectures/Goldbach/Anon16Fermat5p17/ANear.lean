import Conjectures.Goldbach.Anon16Fermat5p17.AOverlap
import Conjectures.Goldbach.Anon16Fermat5p17.APole
import Mathlib.Algebra.Polynomial.Lifts
import Conjectures.Goldbach.Anon16Fermat5p17.AValuation

section
/- Adapted from Anon16Fermat5p11.Part087 by bangbangcow. -/
noncomputable section
namespace F517Half.CPole
open Polynomial LocalTwo GoodTwo
open COverlap (unitLC)
variable {x y : ℚ}

theorem unit_or_den (x : ℚ) :
    (∃ a : B, up a=x) ∨ ∃ n : ℕ, 0<n ∧ ∃ a : B, down a ≠ 0 ∧ x*2^n=up a := by
  classical
  let n := Nat.find (clearQ x)
  obtain ⟨a,ha⟩ := Nat.find_spec (clearQ x)
  change x*2^n=up a at ha
  by_cases hz : n=0
  · left;exact ⟨a,by simpa [hz] using ha.symm⟩
  right
  refine ⟨n,Nat.pos_of_ne_zero hz,a,?_,ha⟩
  intro h
  obtain ⟨b,hb⟩ := downKer.mp h
  have he : x*2^(n-1)=up b := by
    rw [hb,map_mul,map_ofNat] at ha
    apply mul_right_cancel₀ (by norm_num : (2:ℚ) ≠ 0)
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega),ha,mul_comm]
  exact (Nat.find_min (clearQ x) (show n-1 < n by omega)) ⟨b,he⟩

theorem inv_parameter (h : ¬∃ a : B, up a=x) : ∃ t : B, down t=0 ∧ x*up t=1 := by
  obtain ⟨n,hn,a,ha,he⟩ := (unit_or_den x).resolve_left h
  obtain ⟨b,hb⟩ := (unitLC ha).exists_right_inv
  refine ⟨2^n*b,?_,?_⟩
  · rw [map_mul,map_pow,map_ofNat,show (2:K)=0 by decide,zero_pow hn.ne',zero_mul]
  · rw [map_mul,map_pow,map_ofNat,←mul_assoc,he,←map_mul,hb,map_one]

theorem integral_root {t : B} {z : ℚ}
    (he : z^2+390625*(up t)^9*z=up t+5^16*(up t)^18) :
    ∃ l : B, up l=z ∧ l^2+390625*t^9*l=t+5^16*t^18 := by
  rcases unit_or_den z with ⟨l,hl⟩|⟨n,hn,a,ha,heq⟩
  · refine ⟨l,hl,upInj ?_⟩
    simpa only [map_add,map_pow,map_mul,map_ofNat,hl] using he
  · have hu : a^2+390625*t^9*a*2^n=(t+5^16*t^18)*(2^n)^2 := by
      apply upInj
      simp only [map_add,map_mul,map_pow,map_ofNat,←heq]
      linear_combination (2^n)^2*he
    have hd := congrArg down hu
    simp only [map_pow,map_mul,map_add,map_ofNat,show (2:K)=0 by decide,zero_pow hn.ne',
      zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hd
    exact False.elim (pow_ne_zero 2 ha hd)

theorem prime_two : Prime (2:B) := by
  have h2 : (2:B) ≠ 0 := by
    intro h
    have he := congrArg up h
    rw [map_ofNat,map_zero] at he
    norm_num at he
  refine ⟨h2,?_,?_⟩
  · intro h
    have hn := (h.map down).ne_zero
    exact hn (by rw [map_ofNat];decide)
  · intro a b h
    rw [←downKer,map_mul,mul_eq_zero] at h
    exact h.imp downKer.mp downKer.mp

theorem max_order {l : B} (h0 : l ≠ 0) (h : down l = 0) :
    ∃ k : ℕ, 0<k ∧ ∃ e : B, down e ≠ 0 ∧ l=2^k*e := by
  obtain ⟨e,he,he'⟩ := (FiniteMultiplicity.of_prime_left prime_two h0).exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity 2 l,?_,e,mt downKer.mp he',he⟩
  by_contra! hh
  rw [Nat.eq_zero_of_le_zero hh,pow_zero,one_mul] at he
  exact he' (downKer.mp (by rwa [←he]))

theorem pole_parameters (h : ¬∃ a : B, up a=x) (hy : y^2+390625*y=x^17+5^16) :
    ∃ t l w : B, down t=0 ∧ x*up t=1 ∧ y=up l*x^9 ∧
      l^2+390625*t^9*l=t+5^16*t^18 ∧ down l=0 ∧ down w=0 ∧ t=l*w ∧
      ∃ k : ℕ, 0<k ∧ ∃ e : B, down e ≠ 0 ∧ l=2^k*e := by
  obtain ⟨t,ht,hx⟩ := inv_parameter h
  have ht0 : t ≠ 0 := by intro hh;rw [hh,map_zero,mul_zero] at hx;exact zero_ne_one hx
  have he : (y*(up t)^9)^2 + 390625*(up t)^9*(y*(up t)^9)=up t+5^16*(up t)^18 := by
    have h0 : x^17*(up t)^18=up t := by rw [pow_succ (up t) 17,←mul_assoc,←mul_pow,hx,one_pow,one_mul]
    linear_combination (up t)^18*hy+h0
  obtain ⟨l,hl,heq⟩ := integral_root he
  have hd := congrArg down heq
  simp only [map_add,map_mul,map_pow,ht,zero_pow (by decide : 9 ≠ 0),zero_pow (by decide : 18 ≠ 0),
    mul_zero,zero_mul,add_zero] at hd
  have hl0 : down l=0 := by by_contra hh; exact pow_ne_zero 2 hh hd
  obtain ⟨c,hc⟩ := (unitLC (b:=1+5^16*t^17) (by rw [map_add,map_one,map_mul,map_pow,
    map_pow,ht,zero_pow (by decide),mul_zero,add_zero];exact one_ne_zero)).exists_right_inv
  let w := (l+390625*t^9)*c
  have hw : down w=0 := by
    rw [show w=(l+390625*t^9)*c by rfl,map_mul,map_add,map_mul,map_pow,ht,hl0,
      zero_pow (by decide),mul_zero,add_zero,zero_mul]
  have htw : t=l*w := by
    unfold w
    linear_combination -c*heq-t*hc
  have hn : l ≠ 0 := by intro h0;apply ht0;rw [htw,h0,zero_mul]
  refine ⟨t,l,w,ht,hx,?_,heq,hl0,hw,htw,max_order hn hl0⟩
  rw [hl,mul_assoc,←mul_pow,mul_comm (up t),hx,one_pow,mul_one]

end F517Half.CPole
end
end

section
/- Adapted from Anon16Fermat5p11.Part093 by bangbangcow. -/
noncomputable section
namespace F517Half.CPole
open Polynomial GoodTwo F517Profile
open LocalTwo (B up down)
open COverlap (unitLC)

def base : B[X] := X^17+5^16

def err (t w : B) : B[X] :=
  5^16*C w*X*(1+C t*X+(C t*X)^2+(C t*X)^3+(C t*X)^4+(C t*X)^5+(C t*X)^6+(C t*X)^7) +
  (5^16*C w*(C t)^8-390625)*X^9*(1+C t*X+(C t*X)^2+(C t*X)^3+(C t*X)^4+(C t*X)^5+(C t*X)^6+(C t*X)^7+(C t*X)^8)

def raw (t l w : B) := base + C l*err t w

variable {t l w : B}

theorem cover (htw : t=l*w) (he : l^2+390625*t^9*l=t+5^16*t^18) :
    (1-C t*X)*raw t l w = X^17+5^16-390625*C l*X^9-(C l)^2*X^18 := by
  have he' := congrArg (C : B →+* B[X]) he
  simp only [map_pow,map_add,map_mul,map_ofNat] at he'
  have ht : C t=C l*C w := by rw [htw,map_mul]
  unfold raw err base
  rw [ht] at he' ⊢
  linear_combination X^18*he'

theorem err_reduction (ht : down t=0) (hw : down w=0) :
    (err t w).map down = (X:K[X])^9 := by
  simp only [err,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_ofNat,map_C,map_X,ht,hw,map_zero,mul_zero,zero_mul,
    zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 5 ≠ 0),zero_pow (by decide : 6 ≠ 0),zero_pow (by decide : 7 ≠ 0),zero_pow (by decide : 8 ≠ 0),add_zero,mul_one]
  rw [←map_ofNat (C : K →+* K[X]) 390625,show (390625:K)=1 by decide,map_one]
  have hn : (-1 : K[X]) = 1 := by
    rw [←map_one (C : K →+* K[X]),←map_neg,show (-1:K)=1 by decide]
  rw [zero_sub,hn,one_mul,zero_add]

theorem base_coeff : base.coeff 17 = 1 := by
  rw [base,coeff_add,coeff_X_pow_self,←map_ofNat (C : B →+* B[X]) 5,←map_pow,coeff_C]
  norm_num

theorem raw_degree (t l w : B) : (raw t l w).natDegree ≤ 17 := by
  unfold raw base err
  compute_degree

theorem err_top (ht : down t=0) (hw : down w=0) : down ((err t w).coeff 17)=0 := by
  rw [← coeff_map,err_reduction ht hw,coeff_X_pow];decide

theorem normal (ht : down t=0) (hw : down w=0)
    {k : ℕ} {e : B} (he : down e ≠ 0) (hl : l=2^k*e) :
    ∃ c : B, IsUnit c ∧ (C c*raw t l w).Monic ∧
      (C c*raw t l w).natDegree=17 ∧ Perturb down k 17 8 (C c*raw t l w) base := by
  have hq := err_top ht hw
  have hu : down (1+l*(err t w).coeff 17)=1 := by rw [map_add,map_mul,hq,mul_zero,add_zero,map_one]
  obtain ⟨c,hc⟩ := (unitLC (by rw [hu];exact one_ne_zero)).exists_left_inv
  have hc1 : down c=1 := by
    have h := congrArg down hc
    rwa [map_mul,hu,mul_one,map_one] at h
  have hcu := unitLC (by rw [hc1];exact one_ne_zero)
  have hm : (C c*raw t l w).coeff 17 = 1 := by
    rw [coeff_C_mul,raw,coeff_add,coeff_C_mul,base_coeff,hc]
  have hd : (C c*raw t l w).natDegree ≤ 17 := by
    rw [natDegree_C_mul hcu.ne_zero];exact raw_degree _ _ _
  refine ⟨c,hcu,monic_of_natDegree_le_of_coeff_eq_one 17 hd hm,?_,?_⟩
  · exact hd.antisymm (le_natDegree_of_ne_zero (by rw [hm];exact one_ne_zero))
  let E := C e*C c*(err t w-C ((err t w).coeff 17)*base)
  have her : E.map down = X^9 := by
    have h1 : down e=1 := (by decide : ∀ x : K, x ≠ 0 → x = 1) _ he
    rw [show E=C e*C c*(err t w-C ((err t w).coeff 17)*base) by rfl,Polynomial.map_mul,
      Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_mul,map_C,map_C,map_C,h1,hc1,hq,
      map_zero,map_one,zero_mul,sub_zero,one_mul,one_mul,err_reduction ht hw]
  refine ⟨E,?_,by rw [her];exact pow_ne_zero _ X_ne_zero,by rw [her,natDegree_X_pow]⟩
  have heq := congrArg (C : B →+* B[X]) hc
  rw [hl] at heq
  simp only [map_mul,map_add,map_pow,map_one,map_ofNat] at heq
  unfold E raw
  rw [hl,map_mul,map_pow,map_ofNat]
  linear_combination base*heq

end F517Half.CPole
end
end

section
/- Adapted from Anon16Fermat5p11.Part094 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo
open LocalTwo (B)
noncomputable section

/-- Stop at the first ideal which cannot be halved, or at the requested depth. -/
theorem maximal (k : ℕ) (I : Ideal Rational) (hi : Good I) :
    ∃ (n : ℕ) (L : Ideal Rational) (u : Integral),
      n ≤ k ∧ (n=k ∨ ¬ HasHalf L) ∧ Good L ∧ CLocalTwo.red u ≠ 0 ∧
      (∃ p : B[X], p.Monic ∧ u ∣ affine p) ∧
      (L.comap inc)^(2^n) = Ideal.span {u} * (I.comap inc) := by
  let _ := ASDomain chartSeventeen
  induction k generalizing I with
  | zero =>
    refine ⟨0,I,1,le_rfl,Or.inl rfl,hi,by simp,⟨1,monic_one,one_dvd _⟩,?_⟩
    rw [pow_zero,pow_one,Ideal.span_singleton_eq_top.mpr isUnit_one,Ideal.top_mul]
  | succ k ih =>
    by_cases h : HasHalf I
    · obtain ⟨J,v,hJ,hv,⟨p,hp,hvp⟩,hstep⟩ := integralHalf I hi h
      obtain ⟨n,L,u,hn,hstop,hL,hu,⟨q,hq,huq⟩,hit⟩ := ih J hJ
      refine ⟨n+1,L,u^2*v,Nat.succ_le_succ hn,hstop.imp_left (fun e => by omega),
        hL,?_,⟨q^2*p,(hq.pow _).mul hp,?_⟩,?_⟩
      · rw [map_mul,map_pow];exact mul_ne_zero (pow_ne_zero 2 hu) hv
      · rw [map_mul,map_pow];exact mul_dvd_mul (pow_dvd_pow_of_dvd huq _) hvp
      · rw [pow_succ (2:ℕ) n,pow_mul,hit,mul_pow,hstep,
          ←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_pow]
        ring
    · refine ⟨0,I,1,Nat.zero_le _,Or.inr h,hi,by simp,⟨1,monic_one,one_dvd _⟩,?_⟩
      rw [pow_zero,pow_one,Ideal.span_singleton_eq_top.mpr isUnit_one,Ideal.top_mul]

end
end F517Half.COverlap
end

section
/- Adapted from Anon16Fermat5p11.Part095 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

open Overlap (qaBounds fiberBounds)

theorem integralBounds (z : Integral) (n : ℕ) :
    z.norm.natDegree ≤ n ↔ Bounded n z.re z.im := by
  apply qaBounds
  · rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow,natDegree_X_pow_add_C]
  · rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow]
    exact monic_X_pow_add_C _ (by decide)
  · rw [natDegree_neg,←map_ofNat (C : B →+* B[X]) 390625,natDegree_C];decide

theorem redNorm (z : Integral) : (CLocalTwo.red z).norm=downP z.norm := by
  have hre : (CLocalTwo.red z).re=downP z.re := by
    change downP z.re-0*downP z.im=_
    ring
  have him : (CLocalTwo.red z).im=downP z.im := rfl
  have h5 : (5:K[X])=1 := by
    rw [← map_ofNat (C : K →+* K[X]) 5,show (5:K)=1 by decide,map_one]
  have h6 : -(390625:K[X])=1 := by
    rw [← map_ofNat (C : K →+* K[X]) 390625,←map_neg,show (-(390625:K))=1 by decide,map_one]
  simp only [QuadraticAlgebra.norm_def,hre,him,map_add,map_mul,map_neg,map_ofNat,
     map_sub,map_pow,show downP X=X from Polynomial.map_X _,h5,h6,one_pow]

theorem normUnit {u : Integral} {p : B[X]} (hp : p.Monic) (hu : u ∣ affine p) :
    IsUnit u.norm.leadingCoeff := by
  have h := map_dvd QuadraticAlgebra.norm hu
  unfold affine at h
  rw [QuadraticAlgebra.norm_algebraMap] at h
  obtain ⟨v,hv⟩ := h
  have hc := (hp.pow 2).leadingCoeff
  rw [hv,leadingCoeff_mul] at hc
  exact isUnit_of_mul_isUnit_left (by rw [hc];exact isUnit_one : IsUnit (u.norm.leadingCoeff*v.leadingCoeff))

theorem redNormDegree {u : Integral} (hu : IsUnit u.norm.leadingCoeff) :
    (CLocalTwo.red u).norm.natDegree=u.norm.natDegree := by
  rw [redNorm]
  exact natDegree_map_eq_of_isUnit_leadingCoeff down hu

theorem lowLift (g : Fiber) : ∃ k : Integral, CLocalTwo.red k=g ∧ k.norm.natDegree ≤ g.norm.natDegree := by
  obtain ⟨a,ha,ha'⟩ := exists_degree_eq_of_mem_lifts (mem_lifts_of_surjective downSurj g.re)
  obtain ⟨b,hb,hb'⟩ := exists_degree_eq_of_mem_lifts (mem_lifts_of_surjective downSurj g.im)
  refine ⟨⟨a,b⟩,QuadraticAlgebra.ext ?_ hb,?_⟩
  · change downP a-0*downP b=g.re
    rw [zero_mul,sub_zero];exact ha
  · rw [integralBounds]
    have hh := (fiberBounds g _).mp le_rfl
    change Bounded _ a b
    unfold Bounded Weight at *
    rw [natDegree_eq_of_degree_eq ha',natDegree_eq_of_degree_eq hb']
    exact ⟨hh.1.imp_left (fun h => degree_eq_bot.mp (ha'.trans (degree_eq_bot.mpr h))),
      hh.2.imp_left (fun h => degree_eq_bot.mp (hb'.trans (degree_eq_bot.mpr h)))⟩

end
end F517Half.COverlap
end

section
/- Adapted from Anon16Fermat5p11.Part097 by bangbangcow. -/
section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

theorem redPow {m : ℕ} (hm : 0 < m) (e : Integral) : CLocalTwo.red (2^m*e) = 0 := by
  rw [redZero]
  exact dvd_mul_of_dvd_left (dvd_pow_self (2:Integral) hm.ne') _

theorem fiber_le {g l : Fiber} (hl : l ≠ 0) (he : Ideal.span {l} ≤ Ideal.span {g}) :
    g.norm.natDegree ≤ l.norm.natDegree := by
  obtain ⟨r,hr⟩ := (show g ∣ l from Ideal.span_singleton_le_span_singleton.mp he)
  have hn : g.norm*r.norm ≠ 0 := by rw [← map_mul,←hr];exact ASNormNe chartSeventeen hl
  rw [hr,map_mul,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  exact Nat.le_add_right _ _

theorem fiber_degree {g l : Fiber} (hg : g ≠ 0) (hl : l ≠ 0) (he : Ideal.span {g}=Ideal.span {l}) :
    g.norm.natDegree=l.norm.natDegree :=
  le_antisymm (fiber_le hl he.ge) (fiber_le hg he.le)

local instance : IsDomain F517Residue.Special.S := F517Residue.Special.domain
noncomputable abbrev exponent := Nat.card (ClassGroup F517Residue.Special.S)

theorem exponent_odd : Odd exponent := F517Residue.Special.odd_card

def Approx (I : Ideal Integral) (M n : ℕ) : Prop :=
    ∃ k : Integral, CLocalTwo.red k ≠ 0 ∧ k.norm.natDegree ≤ M ∧
      ∃ t ∈ I^exponent, ∃ e : Integral, k=t+2^n*e

theorem first (I : Ideal Integral) (g : Fiber) (hg : g ≠ 0)
    (he : (I.map CLocalTwo.red)^exponent=Ideal.span {g}) : Approx I g.norm.natDegree 1 := by
  obtain ⟨k,hk,hN⟩ := lowLift g
  have hh : g ∈ (I^exponent).map CLocalTwo.red := by rw [Ideal.map_pow,he];exact Ideal.subset_span (by simp)
  obtain ⟨t,ht,ht'⟩ := (Ideal.mem_map_iff_of_surjective CLocalTwo.red redSurj).mp hh
  obtain ⟨e,ha⟩ := redZero.mp (show CLocalTwo.red (k-t)=0 by rw [map_sub,hk,ht',sub_self])
  refine ⟨k,by rw [hk];exact hg,hN,t,ht,e,?_⟩
  rw [pow_one];linear_combination ha

end
end F517Half.COverlap
end

section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517BoundedPole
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
    ∃ g : Fiber, g ≠ 0 ∧ ((I.comap inc).map CLocalTwo.red)^exponent=Ideal.span {g} := by
  let _ := ASDomain chartSeventeen
  let _ := integralNoetherian
  let _ := integralDomain
  let _ := chartAlgebra
  let _ := awayChart
  exact F517Residue.Special.odd_principal _ (underNonzero redKer hi.nonzero)

end
end F517Half.COverlap
end
end

section
/- Adapted from Anon16Fermat5p11.Part098 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial CLocalTwo F517Profile
open LocalTwo (B)

theorem norm_error (G t e : Integral) (r : ℕ) (h : G = t+2^r*e) :
    ∃ W : B[X], G.norm = t.norm + 2^r*W := by
  rw [←map_ofNat affine 2,←map_pow] at h
  have hre : G.re = t.re+2^r*e.re := by
    rw [h]
    change t.re + (2^r*e.re+(X^17+5^16)*0*e.im) = _
    simp only [mul_zero,zero_mul,add_zero]
  have him : G.im = t.im+2^r*e.im := by
    rw [h]
    change t.im + (2^r*e.im+0*e.re+(-390625)*0*e.im) = _
    simp only [mul_zero,zero_mul,add_zero]
  refine ⟨2*t.re*e.re - 390625*(t.re*e.im+t.im*e.re) - 2*(X^17+5^16)*t.im*e.im + 2^r*e.norm,?_⟩
  simp only [QuadraticAlgebra.norm_def,hre,him]
  ring

theorem close_constant_mul {q F T : B[X]} (hq : q.Monic) (hF : F.natDegree ≤ q.natDegree)
    (hd : q ∣ T) {r : ℕ} {W : B[X]} (h : F = T + 2^r*W) :
    ∃ c : B, ∃ R : B[X], F = C c*q + 2^r*R := by
  have hd0 : (F /ₘ q).natDegree = 0 := by
    rw [natDegree_divByMonic F hq,Nat.sub_eq_zero_of_le hF]
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hd0
  have hmod : F %ₘ q = 2^r*(W %ₘ q) := by
    rw [h, add_modByMonic, (modByMonic_eq_zero_iff_dvd hq).mpr hd,zero_add,
      ← map_ofNat (C:B →+* B[X]) 2,←map_pow,C_mul',C_mul',smul_modByMonic]
  refine ⟨c,W %ₘ q,?_⟩
  rw [hc,←hmod,mul_comm,add_comm,modByMonic_add_div]

theorem normCoeff (G H t e : Integral) (q : B[X]) (ε : B) (k : ℕ)
    (hq : q.Monic) (hG : G.norm.natDegree ≤ q.natDegree) (hd : q ∣ t.norm)
    (h : G=t+2^(k+1)*e) (hTop : TopAgree k q.natDegree H.norm G.norm)
    (hε : H.norm.coeff q.natDegree=ε) :
    TopAgree k q.natDegree H.norm (C ε*q) := by
  obtain ⟨W,hw⟩ := norm_error G t e (k+1) h
  obtain ⟨c,R,hc⟩ := close_constant_mul hq hG hd hw
  have hu := hTop.trans (top_of_deep (by omega) hc)
  have he := hu q.natDegree (by omega)
  rw [hε,coeff_C_mul,hq.coeff_natDegree,mul_one] at he
  apply hu.trans
  intro i _
  rw [coeff_C_mul,coeff_C_mul,←sub_mul]
  exact dvd_mul_of_dvd_left (dvd_sub_comm.mp he) _

end F517Half.COverlap
end

section
/- Adapted from Anon16Fermat5p11.Part102 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

theorem baseZero : CharZero B := by
  constructor
  intro m n h
  have hh := congrArg LocalTwo.up h
  rw [map_natCast,map_natCast] at hh
  exact Nat.cast_injective hh
local instance : CharZero B := baseZero

def Near (I : Ideal Integral) (k : ℕ) (H : Integral) :=
  ∃ t ∈ I, ∃ e : Integral, H=t+2^k*e

variable {I : Ideal Integral} {n m k : ℕ} {H G Y : Integral}

theorem Near.zero (I : Ideal Integral) (n : ℕ) : Near I n 0 :=
  ⟨0,I.zero_mem,0,by rw [mul_zero,add_zero]⟩

theorem Near.weaken (h : Near I n H) (h' : m ≤ n) : Near I m H := by
  obtain ⟨t,ht,e,he⟩ := h
  obtain ⟨d,hd⟩ := pow_dvd_pow (2:Integral) h'
  exact ⟨t,ht,d*e,by rw [he,hd,mul_assoc]⟩

theorem Near.sub (h : Near I n H) (h' : Near I n G) : Near I n (H-G) := by
  obtain ⟨t,ht,e,he⟩ := h
  obtain ⟨u,hu,d,hd⟩ := h'
  exact ⟨t-u,I.sub_mem ht hu,e-d,by rw [he,hd];ring⟩

theorem Near.compose (h : Near I (n+1) H) (h' : Near I n G) :
    Near I (n+1) (H+2*G) := by
  obtain ⟨t,ht,e,he⟩ := h
  obtain ⟨u,hu,d,hd⟩ := h'
  exact ⟨t+2*u,I.add_mem ht (I.mul_mem_left _ hu),e+d,
    by rw [he,hd,pow_succ (2:Integral) n];ring⟩

theorem Near.of_double (h : Near I (n+1) (2*H)) (hs : ∀ t : Integral, 2*t ∈ I → t ∈ I) :
    Near I n H := by
  obtain ⟨t,ht,e,he⟩ := h
  refine ⟨H-2^n*e,hs _ ?_,e,by ring⟩
  rw [mul_sub,←mul_assoc,←pow_succ' (2:Integral) n,he,add_sub_cancel_right]
  exact ht

theorem Near.redmem (h : Near I n H) (hn : 0 < n) : CLocalTwo.red H ∈ I.map CLocalTwo.red := by
  obtain ⟨t,ht,e,he⟩ := h
  rw [he,map_add,redPow hn,add_zero]
  exact Ideal.mem_map_of_mem CLocalTwo.red ht

theorem Near.fixed {g : Fiber} (h : Near I n H) (hn : 0 < n)
    (he : I.map CLocalTwo.red=Ideal.span {g})
    (hr : CLocalTwo.red H ≠ 0) (hb : H.norm.natDegree ≤ g.norm.natDegree) :
    CLocalTwo.red H = g := by
  have hh := h.redmem hn
  rw [he,Ideal.mem_span_singleton] at hh
  obtain ⟨r,hrr⟩ := hh
  have hm := ASNormNe chartSeventeen hr
  have hg := congrArg QuadraticAlgebra.norm hrr
  rw [map_mul] at hg
  have h0 := mul_ne_zero_iff.mp (hg ▸ hm : g.norm*r.norm ≠ 0)
  have h1 := congrArg natDegree hg
  rw [natDegree_mul h0.1 h0.2] at h1
  have h2 : (CLocalTwo.red H).norm.natDegree ≤ H.norm.natDegree := by
    rw [redNorm];exact natDegree_map_le
  have hd : r.norm.natDegree=0 := by omega
  have hu : IsUnit r := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
    obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hd
    exact Polynomial.isUnit_iff.mpr ⟨c,isUnit_iff_ne_zero.mpr
      (fun e => h0.2 (by rw [←hc,e,map_zero])),hc⟩
  rw [hrr,LocalTwo.fiber_unit hu,mul_one]

theorem decompose {H G E : Integral} (he : G=H+2^k*E) :
    G.re=H.re+2^k*E.re ∧ G.im=H.im+2^k*E.im := by
  rw [he,←map_ofNat affine 2,←map_pow]
  change H.re+(2^k*E.re+(X^17+5^16)*0*E.im)=_ ∧
    H.im+(2^k*E.im+0*E.re+(-390625)*0*E.im)=_
  simp

theorem halveBudget {R : Integral} (hH : H.norm.natDegree ≤ m)
    (hG : G.norm.natDegree ≤ m) (hr : H-G=2*R) : R.norm.natDegree ≤ m := by
  have he : H=G+2^1*R := by rw [pow_one];linear_combination hr
  have hc := decompose he
  rw [integralBounds] at hH hG ⊢
  exact F517Profile.bounded_diff hG hH hc.1 hc.2

theorem combineBudget {R : Integral} (hG : G.norm.natDegree ≤ m)
    (hR : R.norm.natDegree ≤ m) : (G+2*R).norm.natDegree ≤ m := by
  have hc := decompose (show G+2*R=G+2^1*R by rw [pow_one])
  rw [integralBounds] at hG hR ⊢
  rw [hc.1,hc.2]
  have h2 : Weight 0 0 ((2:B[X])^1) := by
    right;rw [pow_one,← map_ofNat (C:B →+* B[X]) 2,natDegree_C]
  constructor
  · exact add_weight hG.1 (by simpa using mul_weight h2 hR.1)
  · exact add_weight hG.2 (by simpa using mul_weight h2 hR.2)

theorem extend_one {g : Fiber} (he : I.map CLocalTwo.red=Ideal.span {g})
    (hs : ∀ t : Integral, 2*t ∈ I → t ∈ I)
    (hY : Near I (k+1) Y) (hY' : Y.norm.natDegree ≤ g.norm.natDegree)
    (hyr : CLocalTwo.red Y ≠ 0)
    (hH : Near I k H) (hH' : H.norm.natDegree ≤ g.norm.natDegree) :
    ∃ G : Integral, Near I (k+1) G ∧ G.norm.natDegree ≤ g.norm.natDegree ∧
      ∃ E : Integral, G=H+2^k*E := by
  induction k generalizing H with
  | zero => exact ⟨0,Near.zero _ _,by simp,-H,by simp⟩
  | succ k ih =>
    have chooseY : ∃ A : Integral, Near I (k+2) A ∧ A.norm.natDegree ≤ g.norm.natDegree ∧
        CLocalTwo.red H=CLocalTwo.red A := by
      by_cases h0 : CLocalTwo.red H=0
      · exact ⟨0,Near.zero _ _,by simp,by rw [h0,map_zero]⟩
      · exact ⟨Y,hY,hY',(hH.fixed (Nat.succ_pos _) he h0 hH').trans
          (hY.fixed (Nat.succ_pos _) he hyr hY').symm⟩
    obtain ⟨A,hA,hA',hra⟩ := chooseY
    obtain ⟨R,hR⟩ := redZero.mp (show CLocalTwo.red (H-A)=0 by rw [map_sub,hra,sub_self])
    have hh := hH.sub (hA.weaken (Nat.le_succ _))
    rw [hR] at hh
    obtain ⟨S,hS,hS',E,hE⟩ := ih (hY.weaken (Nat.le_succ _)) (hh.of_double hs)
      (halveBudget hH' hA' hR)
    refine ⟨A+2*S,hA.compose hS,combineBudget hA' hS',E,?_⟩
    rw [hE,pow_succ (2:Integral) k]
    linear_combination -hR

theorem near_degree {g : Fiber} (he : I.map CLocalTwo.red=Ideal.span {g})
    (hH : Near I k H) (hk : 0 < k) (hH' : CLocalTwo.red H ≠ 0) :
    g.norm.natDegree ≤ H.norm.natDegree := by
  have hm := hH.redmem hk
  rw [he] at hm
  have hl : g.norm.natDegree ≤ (CLocalTwo.red H).norm.natDegree :=
    fiber_le hH' ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  apply hl.trans
  rw [redNorm]
  exact natDegree_map_le

theorem match_degree {g : Fiber} {q : B[X]} (hq : q.Monic)
    (he : I.map CLocalTwo.red=Ideal.span {g})
    (hd : ∀ t ∈ I, q ∣ t.norm)
    (hY : Near I (n+1) Y) (hY' : Y.norm.natDegree ≤ g.norm.natDegree)
    (hyr : CLocalTwo.red Y ≠ 0)
    (hH : Near I k H) (hk : 0 < k) (hH' : CLocalTwo.red H ≠ 0)
    (hN : H.norm.natDegree ≤ q.natDegree) :
    g.norm.natDegree=q.natDegree := by
  apply le_antisymm ((near_degree he hH hk hH').trans hN)
  have hh := hY.fixed (Nat.succ_pos n) he hyr hY'
  have hg : g ≠ 0 := hh ▸ hyr
  obtain ⟨t,ht,e,hT⟩ := hY
  rw [hT,map_add,redPow (Nat.succ_pos n),add_zero] at hh
  have h : q.map down ∣ g.norm := by
    rw [←hh, redNorm]
    obtain ⟨v,hv⟩ := hd _ ht
    refine ⟨downP v,?_⟩
    rw [hv,map_mul];rfl
  obtain ⟨z,hz⟩ := h
  have h0 : q.map down*z ≠ 0 := by rw [←hz];exact ASNormNe chartSeventeen hg
  rw [hz,natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),hq.natDegree_map]
  exact Nat.le_add_right _ _

end
end F517Half.COverlap
end

section
/- Adapted from Anon16Fermat5p11.Part104 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517BoundedPole F517Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero
variable {I : Ideal Integral} {n m k : ℕ} {H G : Integral} {g : Fiber}

theorem proportional (he : I.map CLocalTwo.red=Ideal.span {g})
    (hs : ∀ t : Integral, 2*t ∈ I → t ∈ I)
    (hG : Near I k G) (hG' : G.norm.natDegree ≤ g.norm.natDegree)
    (hgr : CLocalTwo.red G ≠ 0)
    (hH : Near I k H) (hH' : H.norm.natDegree ≤ g.norm.natDegree) :
    ∃ (c : B) (E : Integral), H=affine (C c)*G+2^k*E := by
  induction k generalizing H with
  | zero => exact ⟨0,H,by rw [map_zero,map_zero,zero_mul,pow_zero,one_mul,zero_add]⟩
  | succ k ih =>
    have choose : ∃ (A : Integral) (a : B), Near I (k+1) A ∧
        A.norm.natDegree ≤ g.norm.natDegree ∧ CLocalTwo.red H=CLocalTwo.red A ∧
        A=affine (C a)*G := by
      by_cases h0 : CLocalTwo.red H=0
      · exact ⟨0,0,Near.zero _ _,by simp,by rw [h0,map_zero],by rw [map_zero,map_zero,zero_mul]⟩
      · exact ⟨G,1,hG,hG',(hH.fixed (Nat.succ_pos _) he h0 hH').trans
          (hG.fixed (Nat.succ_pos _) he hgr hG').symm,by rw [map_one,map_one,one_mul]⟩
    obtain ⟨A,a,hA,hA',hra,ha⟩ := choose
    obtain ⟨R,hR⟩ := redZero.mp (show CLocalTwo.red (H-A)=0 by rw [map_sub,hra,sub_self])
    have hh := hH.sub hA
    rw [hR] at hh
    obtain ⟨b,E,he'⟩ := ih (hG.weaken (Nat.le_succ _)) (hh.of_double hs) (halveBudget hH' hA' hR)
    refine ⟨a+2*b,E,?_⟩
    rw [map_add,map_add,map_mul,map_mul,map_ofNat,map_ofNat,pow_succ (2:Integral) k]
    rw [ha,he'] at hR
    linear_combination hR

theorem compare (he : I.map CLocalTwo.red=Ideal.span {g})
    (hs : ∀ t : Integral, 2*t ∈ I → t ∈ I)
    (hG : Near I k G) (hG' : G.norm.natDegree ≤ g.norm.natDegree)
    (hgr : CLocalTwo.red G ≠ 0)
    (hH : Near I k H) (hH' : H.norm.natDegree ≤ g.norm.natDegree) (hk : 0<k) :
    let d := g.norm.natDegree
    TopAgree k d (C (G.norm.coeff d)*H.norm) (C (H.norm.coeff d)*G.norm) := by
  obtain ⟨c,E,hE⟩ := proportional he hs hG hG' hgr hH hH'
  let A := affine (C c)*G
  have hN : A.norm=C (c^2)*G.norm := by
    unfold A affine
    rw [map_mul,QuadraticAlgebra.norm_algebraMap,map_pow]
  have hA' : A.norm.natDegree ≤ g.norm.natDegree := by
    rw [hN]
    have ht := natDegree_mul_le (p:=C (c^2)) (q:=G.norm)
    rw [natDegree_C,zero_add] at ht
    exact ht.trans hG'
  have hx : TopAgree k g.norm.natDegree H.norm (C (c^2)*G.norm) := by
    rw [←hN]
    have ha := (integralBounds _ _).mp hA'
    have hh := (integralBounds _ _).mp hH'
    obtain ⟨h1,h2⟩ := decompose (show H=A+2^k*E from hE)
    have hev := bounded_diff ha hh h1 h2
    have hq (z : Integral) : z.norm=normPoly (X^17+5^16) 390625 z.re z.im := by
      rw [QuadraticAlgebra.norm_def,normPoly];ring
    rw [hq H,hq A,h1,h2]
    exact norm_linear_top A.re A.im E.re E.im _ ha hev hk
  intro d j hj
  have hj' := hx j hj
  have hd := hx d (by unfold d;omega)
  rw [coeff_C_mul] at hj' hd
  rw [coeff_C_mul,coeff_C_mul]
  have hv := dvd_sub (dvd_mul_of_dvd_left hj' (G.norm.coeff d))
    (dvd_mul_of_dvd_left hd (G.norm.coeff j))
  convert hv using 1
  ring

end
end F517Half.COverlap
end
