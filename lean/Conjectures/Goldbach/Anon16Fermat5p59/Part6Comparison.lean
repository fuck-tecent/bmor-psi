import Conjectures.Goldbach.Anon16Fermat5p59.Part5Model

/- Adapted from Anon16Fermat5p37, Part9Comparison. -/

/- Adapted to degree 59 from kkkkkkyle’s Anon16Fermat5p13 (01d27d29b),
including the exponent 11 ideal machinery by bangbangcow. -/

section
/- Adapted from Anon16Fermat5p11.Part087 by bangbangcow. -/
noncomputable section
namespace F559Half.CPole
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
    (he : z^2+186264514923095703125*(up t)^30*z=up t+5^58*(up t)^60) :
    ∃ l : B, up l=z ∧ l^2+186264514923095703125*t^30*l=t+5^58*t^60 := by
  rcases unit_or_den z with ⟨l,hl⟩|⟨n,hn,a,ha,heq⟩
  · refine ⟨l,hl,upInj ?_⟩
    simpa only [map_add,map_pow,map_mul,map_ofNat,hl] using he
  · have hu : a^2+186264514923095703125*t^30*a*2^n=(t+5^58*t^60)*(2^n)^2 := by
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

theorem pole_parameters (h : ¬∃ a : B, up a=x) (hy : y^2+186264514923095703125*y=x^59+5^58) :
    ∃ t l w : B, down t=0 ∧ x*up t=1 ∧ y=up l*x^30 ∧
      l^2+186264514923095703125*t^30*l=t+5^58*t^60 ∧ down l=0 ∧ down w=0 ∧ t=l*w ∧
      ∃ k : ℕ, 0<k ∧ ∃ e : B, down e ≠ 0 ∧ l=2^k*e := by
  obtain ⟨t,ht,hx⟩ := inv_parameter h
  have ht0 : t ≠ 0 := by intro hh;rw [hh,map_zero,mul_zero] at hx;exact zero_ne_one hx
  have he : (y*(up t)^30)^2 + 186264514923095703125*(up t)^30*(y*(up t)^30)=up t+5^58*(up t)^60 := by
    have h0 : x^59*(up t)^60=up t := by rw [pow_succ (up t) 59,←mul_assoc,←mul_pow,hx,one_pow,one_mul]
    linear_combination (up t)^60*hy+h0
  obtain ⟨l,hl,heq⟩ := integral_root he
  have hd := congrArg down heq
  simp only [map_add,map_mul,map_pow,ht,zero_pow (by decide : 30 ≠ 0),zero_pow (by decide : 60 ≠ 0),
    mul_zero,zero_mul,add_zero] at hd
  have hl0 : down l=0 := by by_contra hh; exact pow_ne_zero 2 hh hd
  obtain ⟨c,hc⟩ := (unitLC (b:=1+5^58*t^59) (by rw [map_add,map_one,map_mul,map_pow,
    map_pow,ht,zero_pow (by decide),mul_zero,add_zero];exact one_ne_zero)).exists_right_inv
  let w := (l+186264514923095703125*t^30)*c
  have hw : down w=0 := by
    rw [show w=(l+186264514923095703125*t^30)*c by rfl,map_mul,map_add,map_mul,map_pow,ht,hl0,
      zero_pow (by decide),mul_zero,add_zero,zero_mul]
  have htw : t=l*w := by
    unfold w
    linear_combination -c*heq-t*hc
  have hn : l ≠ 0 := by intro h0;apply ht0;rw [htw,h0,zero_mul]
  refine ⟨t,l,w,ht,hx,?_,heq,hl0,hw,htw,max_order hn hl0⟩
  rw [hl,mul_assoc,←mul_pow,mul_comm (up t),hx,one_pow,mul_one]

end F559Half.CPole
end

section
/- Adapted from Anon16Fermat5p11.Part088 by bangbangcow. -/
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo CInfinity
open LocalTwo (B)

noncomputable section
local instance : Algebra Integral Rational := chartAlgebra

theorem dividePrincipal {D : Type*} [CommRing D] [IsDomain D] (I : Ideal D) {a s : D}
    (ha : a ≠ 0) (hs : s ≠ 0) (h : Ideal.span {a}*I=Ideal.span {s}) :
    ∃ t : D, t ≠ 0 ∧ I=Ideal.span {t} := by
  have hh : s ∈ Ideal.span {a}*I := by rw [h];exact Ideal.subset_span (by simp)
  obtain ⟨t,_,ht⟩ := Ideal.mem_span_singleton_mul.mp hh
  refine ⟨t,fun e => hs (by rw [←ht,e,mul_zero]),?_⟩
  apply (Ideal.span_singleton_mul_left_inj ha).mp
  rw [mul_comm I,h,Ideal.span_singleton_mul_span_singleton,mul_comm t,ht]

def HasHalf (I : Ideal Rational) : Prop :=
  ∃ (J : Ideal Rational) (s : Rational), s ≠ 0 ∧ I * J^2 = Ideal.span {s}

def Good (I : Ideal Rational) : Prop :=
  ∃ p : B[X], p.Monic ∧ inc (affine p) ∈ I

theorem Good.nonzero {I : Ideal Rational} (hi : Good I) : I ≠ ⊥ := by
  obtain ⟨p,hp,hm⟩ := hi
  rintro he
  rw [he,Submodule.mem_bot] at hm
  exact affineNe hp hm

theorem Good.mul {I J : Ideal Rational} (hi : Good I) (hj : Good J) : Good (I*J) := by
  obtain ⟨p,hp,hm⟩ := hi
  obtain ⟨q,hq,hn⟩ := hj
  refine ⟨p*q,hp.mul hq,?_⟩
  rw [map_mul,map_mul]
  exact Ideal.mul_mem_mul hm hn

theorem normalizedHalf (I : Ideal Rational) (hi : Good I) (h : HasHalf I) :
    ∃ (L : Ideal Rational) (s : Rational), Good L ∧ s ≠ 0 ∧ Good (Ideal.span {s}) ∧
      L^2=Ideal.span {s}*I := by
  let _ := rationalDomain
  obtain ⟨J,s,hs,he⟩ := h
  have hj : J ≠ ⊥ := by
    intro e
    rw [e,sq,Ideal.bot_mul,Ideal.mul_bot] at he
    exact hs (Ideal.span_singleton_eq_bot.mp he.symm)
  obtain ⟨K,p,a,hp,hm,ha,hk⟩ := normalizeIdeal J hj
  have hg : Good K := ⟨p,hp,hm⟩
  let t := inc (affine p)
  have hr : Ideal.span {a^2}*(I*K^2) = Ideal.span {t^2*s} := by
    calc
      _ = I*(Ideal.span {a}*K)^2 := by rw [←Ideal.span_singleton_pow];ring
      _ = I*(Ideal.span {t}*J)^2 := by rw [hk]
      _ = Ideal.span {t}^2*(I*J^2) := by ring
      _ = _ := by rw [he,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]
  obtain ⟨r,hr0,hr⟩ := dividePrincipal _ (pow_ne_zero 2 ha) (mul_ne_zero (pow_ne_zero 2 (affineNe hp)) hs) hr
  refine ⟨I*K,r,hi.mul hg,hr0,?_,?_⟩
  · rw [←hr,sq]
    exact hi.mul (hg.mul hg)
  · rw [←hr];ring

theorem redZero {x : Integral} : CLocalTwo.red x=0 ↔ 2 ∣ x := by
  rw [←RingHom.mem_ker,redKer,Ideal.mem_span_singleton]

theorem primitiveGenerator {s : Rational} (hs : s ≠ 0) :
    ∃ u : Integral, CLocalTwo.red u ≠ 0 ∧ Ideal.span {s}=Ideal.span {inc u} := by
  let _ := integralDomain
  let _ := integralNoetherian
  let _ := rationalDomain
  let _ := awayChart
  obtain ⟨n,x,hx⟩ := denomChart s
  have hu : IsUnit (2:Rational) := by
    have he := IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
    rwa [map_ofNat] at he
  have hn : x ≠ 0 := by
    intro e
    rw [e,map_zero] at hx
    exact mul_ne_zero hs (hu.pow n).ne_zero hx
  have hd : FiniteMultiplicity (2:Integral) x := by
    by_contra h
    unfold FiniteMultiplicity at h
    push Not at h
    have he : x ∈ ⨅ k : ℕ, RingHom.ker CLocalTwo.red^k := by
      rw [Submodule.mem_iInf]
      intro k
      rw [redKer,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      cases k with
      | zero => simp
      | succ k => exact h k
    rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top CLocalTwo.red),Submodule.mem_bot] at he
    exact hn he
  obtain ⟨u,he,ho⟩ := hd.exists_eq_pow_mul_and_not_dvd
  refine ⟨u,mt redZero.mp ho,?_⟩
  rw [he,map_mul,map_pow,map_ofNat] at hx
  rw [←Ideal.span_singleton_mul_right_unit (x:=s) (hu.pow n),hx,
      Ideal.span_singleton_mul_left_unit (hu.pow _)]

theorem contractPrimitive {u : Integral} (hu : CLocalTwo.red u ≠ 0) :
    (Ideal.span {inc u}).comap inc=Ideal.span {u} := by
  let _ := integralDomain
  let _ := ASDomain chartThirteen
  apply Ideal.ext
  intro t
  rw [Ideal.mem_comap,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  refine ⟨?_,map_dvd inc⟩
  rintro ⟨x,hx⟩
  obtain ⟨n,b,hb⟩ := denomChart x
  have e : t*2^n=u*b := by apply incInj;rw [map_mul,map_mul,map_pow,map_ofNat,hx,mul_assoc,hb]
  clear x hx hb
  induction n generalizing b with
  | zero => exact ⟨b,by simpa using e⟩
  | succ n ih =>
    have hd : 2 ∣ u*b := by rw [←e,pow_succ (2:Integral) n,←mul_assoc];exact dvd_mul_left _ _
    rw [← redZero,map_mul] at hd
    obtain ⟨d,rfl⟩ := redZero.mp ((mul_eq_zero.mp hd).resolve_left hu)
    apply ih d
    apply mul_right_cancel₀ twoNe
    rw [pow_succ (2:Integral) n,←mul_assoc, mul_comm (2:Integral) d,←mul_assoc] at e
    exact e

theorem integralHalf (I : Ideal Rational) (hi : Good I) (h : HasHalf I) :
    ∃ (L : Ideal Rational) (u : Integral), Good L ∧ CLocalTwo.red u ≠ 0 ∧
      (∃ p : B[X], p.Monic ∧ u ∣ affine p) ∧
      (L.comap inc)^2=Ideal.span {u}*(I.comap inc) := by
  obtain ⟨L,s,hL,hs,⟨p,hp,hp'⟩,he⟩ := normalizedHalf I hi h
  obtain ⟨u,hu,hg⟩ := primitiveGenerator hs
  refine ⟨L,u,hL,hu,⟨p,hp,?_⟩,?_⟩
  · rw [←Ideal.mem_span_singleton,←contractPrimitive hu,Ideal.mem_comap,←hg]
    exact hp'
  · rw [←contractPow,he,contractMul,hg,contractPrimitive hu]

end
end F559Half.COverlap
end

section
/- Adapted from Anon16Fermat5p11.Part093 by bangbangcow. -/
noncomputable section
namespace F559Half.CPole
open Polynomial GoodTwo F559Profile
open LocalTwo (B up down)
open COverlap (unitLC)

def base : B[X] := X^59+5^58

def err (t w : B) : B[X] :=
  5^58*C w*X*(1+C t*X+(C t*X)^2+(C t*X)^3+(C t*X)^4+(C t*X)^5+(C t*X)^6+(C t*X)^7+(C t*X)^8+(C t*X)^9+(C t*X)^10+(C t*X)^11+(C t*X)^12+(C t*X)^13+(C t*X)^14+(C t*X)^15+(C t*X)^16+(C t*X)^17+(C t*X)^18+(C t*X)^19+(C t*X)^20+(C t*X)^21+(C t*X)^22+(C t*X)^23+(C t*X)^24+(C t*X)^25+(C t*X)^26+(C t*X)^27+(C t*X)^28) +
  (5^58*C w*(C t)^29-186264514923095703125)*X^30*(1+C t*X+(C t*X)^2+(C t*X)^3+(C t*X)^4+(C t*X)^5+(C t*X)^6+(C t*X)^7+(C t*X)^8+(C t*X)^9+(C t*X)^10+(C t*X)^11+(C t*X)^12+(C t*X)^13+(C t*X)^14+(C t*X)^15+(C t*X)^16+(C t*X)^17+(C t*X)^18+(C t*X)^19+(C t*X)^20+(C t*X)^21+(C t*X)^22+(C t*X)^23+(C t*X)^24+(C t*X)^25+(C t*X)^26+(C t*X)^27+(C t*X)^28+(C t*X)^29)

def raw (t l w : B) := base + C l*err t w

variable {t l w : B}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem cover (htw : t=l*w) (he : l^2+186264514923095703125*t^30*l=t+5^58*t^60) :
    (1-C t*X)*raw t l w = X^59+5^58-186264514923095703125*C l*X^30-(C l)^2*X^60 := by
  have he' := congrArg (C : B →+* B[X]) he
  simp only [map_pow,map_add,map_mul,map_ofNat] at he'
  have ht : C t=C l*C w := by rw [htw,map_mul]
  unfold raw err base
  rw [ht] at he' ⊢
  linear_combination X^60*he'

theorem err_reduction (ht : down t=0) (hw : down w=0) :
    (err t w).map down = (X:K[X])^30 := by
  simp only [err,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_ofNat,map_C,map_X,ht,hw,map_zero,mul_zero,zero_mul,
    zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 5 ≠ 0),zero_pow (by decide : 6 ≠ 0),zero_pow (by decide : 7 ≠ 0),zero_pow (by decide : 8 ≠ 0),zero_pow (by decide : 9 ≠ 0),zero_pow (by decide : 10 ≠ 0),zero_pow (by decide : 11 ≠ 0),zero_pow (by decide : 12 ≠ 0),zero_pow (by decide : 13 ≠ 0),zero_pow (by decide : 14 ≠ 0),zero_pow (by decide : 15 ≠ 0),zero_pow (by decide : 16 ≠ 0),zero_pow (by decide : 17 ≠ 0),zero_pow (by decide : 18 ≠ 0),zero_pow (by decide : 19 ≠ 0),zero_pow (by decide : 20 ≠ 0),zero_pow (by decide : 21 ≠ 0),zero_pow (by decide : 22 ≠ 0),zero_pow (by decide : 23 ≠ 0),zero_pow (by decide : 24 ≠ 0),zero_pow (by decide : 25 ≠ 0),zero_pow (by decide : 26 ≠ 0),zero_pow (by decide : 27 ≠ 0),zero_pow (by decide : 28 ≠ 0),zero_pow (by decide : 29 ≠ 0),add_zero,mul_one]
  rw [←map_ofNat (C : K →+* K[X]) 186264514923095703125,show (186264514923095703125:K)=1 by decide,map_one]
  have hn : (-1 : K[X]) = 1 := by
    rw [←map_one (C : K →+* K[X]),←map_neg,show (-1:K)=1 by decide]
  rw [zero_sub,hn,one_mul,zero_add]

theorem base_coeff : base.coeff 59 = 1 := by
  rw [base,coeff_add,coeff_X_pow_self,←map_ofNat (C : B →+* B[X]) 5,←map_pow,coeff_C]
  norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem raw_degree (t l w : B) : (raw t l w).natDegree ≤ 59 := by
  unfold raw base err
  compute_degree

theorem err_top (ht : down t=0) (hw : down w=0) : down ((err t w).coeff 59)=0 := by
  rw [← coeff_map,err_reduction ht hw,coeff_X_pow];decide

theorem normal (ht : down t=0) (hw : down w=0)
    {k : ℕ} {e : B} (he : down e ≠ 0) (hl : l=2^k*e) :
    ∃ c : B, IsUnit c ∧ (C c*raw t l w).Monic ∧
      (C c*raw t l w).natDegree=59 ∧ Perturb down k 59 29 (C c*raw t l w) base := by
  have hq := err_top ht hw
  have hu : down (1+l*(err t w).coeff 59)=1 := by rw [map_add,map_mul,hq,mul_zero,add_zero,map_one]
  obtain ⟨c,hc⟩ := (unitLC (by rw [hu];exact one_ne_zero)).exists_left_inv
  have hc1 : down c=1 := by
    have h := congrArg down hc
    rwa [map_mul,hu,mul_one,map_one] at h
  have hcu := unitLC (by rw [hc1];exact one_ne_zero)
  have hm : (C c*raw t l w).coeff 59 = 1 := by
    rw [coeff_C_mul,raw,coeff_add,coeff_C_mul,base_coeff,hc]
  have hd : (C c*raw t l w).natDegree ≤ 59 := by
    rw [natDegree_C_mul hcu.ne_zero];exact raw_degree _ _ _
  refine ⟨c,hcu,monic_of_natDegree_le_of_coeff_eq_one 59 hd hm,?_,?_⟩
  · exact hd.antisymm (le_natDegree_of_ne_zero (by rw [hm];exact one_ne_zero))
  let E := C e*C c*(err t w-C ((err t w).coeff 59)*base)
  have her : E.map down = X^30 := by
    have h1 : down e=1 := (by decide : ∀ x : K, x ≠ 0 → x = 1) _ he
    rw [show E=C e*C c*(err t w-C ((err t w).coeff 59)*base) by rfl,Polynomial.map_mul,
      Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_mul,map_C,map_C,map_C,h1,hc1,hq,
      map_zero,map_one,zero_mul,sub_zero,one_mul,one_mul,err_reduction ht hw]
  refine ⟨E,?_,by rw [her];exact pow_ne_zero _ X_ne_zero,by rw [her,natDegree_X_pow]⟩
  have heq := congrArg (C : B →+* B[X]) hc
  rw [hl] at heq
  simp only [map_mul,map_add,map_pow,map_one,map_ofNat] at heq
  unfold E raw
  rw [hl,map_mul,map_pow,map_ofNat]
  linear_combination base*heq

end F559Half.CPole
end

section
/- Adapted from Anon16Fermat5p11.Part095 by bangbangcow. -/
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo F559BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

open Overlap (qaBounds fiberBounds)

theorem integralBounds (z : Integral) (n : ℕ) :
    z.norm.natDegree ≤ n ↔ Bounded n z.re z.im := by
  apply qaBounds
  · rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow,natDegree_X_pow_add_C]
  · rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow]
    exact monic_X_pow_add_C _ (by decide)
  · rw [natDegree_neg,←map_ofNat (C : B →+* B[X]) 186264514923095703125,natDegree_C];decide

theorem redNorm (z : Integral) : (CLocalTwo.red z).norm=downP z.norm := by
  have hre : (CLocalTwo.red z).re=downP z.re := by
    change downP z.re-0*downP z.im=_
    ring
  have him : (CLocalTwo.red z).im=downP z.im := rfl
  have h5 : (5:K[X])=1 := by
    rw [← map_ofNat (C : K →+* K[X]) 5,show (5:K)=1 by decide,map_one]
  have h6 : -(186264514923095703125:K[X])=1 := by
    rw [← map_ofNat (C : K →+* K[X]) 186264514923095703125,←map_neg,show (-(186264514923095703125:K))=1 by decide,map_one]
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
end F559Half.COverlap
end

section
/- Adapted from Anon16Fermat5p11.Part097 by bangbangcow. -/
section
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo F559BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

theorem redPow {m : ℕ} (hm : 0 < m) (e : Integral) : CLocalTwo.red (2^m*e) = 0 := by
  rw [redZero]
  exact dvd_mul_of_dvd_left (dvd_pow_self (2:Integral) hm.ne') _

theorem fiber_le {g l : Fiber} (hl : l ≠ 0) (he : Ideal.span {l} ≤ Ideal.span {g}) :
    g.norm.natDegree ≤ l.norm.natDegree := by
  obtain ⟨r,hr⟩ := (show g ∣ l from Ideal.span_singleton_le_span_singleton.mp he)
  have hn : g.norm*r.norm ≠ 0 := by rw [← map_mul,←hr];exact ASNormNe chartThirteen hl
  rw [hr,map_mul,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  exact Nat.le_add_right _ _

theorem fiber_degree {g l : Fiber} (hg : g ≠ 0) (hl : l ≠ 0) (he : Ideal.span {g}=Ideal.span {l}) :
    g.norm.natDegree=l.norm.natDegree :=
  le_antisymm (fiber_le hl he.ge) (fiber_le hg he.le)

local instance : IsDomain F559Residue.Special.S := F559Residue.Special.domain
noncomputable abbrev exponent := Nat.card (ClassGroup F559Residue.Special.S)

theorem exponent_odd : Odd exponent := F559Residue.Special.odd_card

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
end F559Half.COverlap
end

section
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo F559BoundedPole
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
  let _ := ASDomain chartThirteen
  let _ := integralNoetherian
  let _ := integralDomain
  let _ := chartAlgebra
  let _ := awayChart
  exact F559Residue.Special.odd_principal _ (underNonzero redKer hi.nonzero)

end
end F559Half.COverlap
end
end

section
/- Adapted from Anon16Fermat5p11.Part098 by bangbangcow. -/
namespace F559Half.COverlap
open Polynomial CLocalTwo F559Profile
open LocalTwo (B)

theorem norm_error (G t e : Integral) (r : ℕ) (h : G = t+2^r*e) :
    ∃ W : B[X], G.norm = t.norm + 2^r*W := by
  rw [←map_ofNat affine 2,←map_pow] at h
  have hre : G.re = t.re+2^r*e.re := by
    rw [h]
    change t.re + (2^r*e.re+(X^59+5^58)*0*e.im) = _
    simp only [mul_zero,zero_mul,add_zero]
  have him : G.im = t.im+2^r*e.im := by
    rw [h]
    change t.im + (2^r*e.im+0*e.re+(-186264514923095703125)*0*e.im) = _
    simp only [mul_zero,zero_mul,add_zero]
  refine ⟨2*t.re*e.re - 186264514923095703125*(t.re*e.im+t.im*e.re) - 2*(X^59+5^58)*t.im*e.im + 2^r*e.norm,?_⟩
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

end F559Half.COverlap
end

section
/- Adapted from Anon16Fermat5p11.Part102 by bangbangcow. -/
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo F559BoundedPole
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
  have hm := ASNormNe chartThirteen hr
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
  change H.re+(2^k*E.re+(X^59+5^58)*0*E.im)=_ ∧
    H.im+(2^k*E.im+0*E.re+(-186264514923095703125)*0*E.im)=_
  simp

theorem halveBudget {R : Integral} (hH : H.norm.natDegree ≤ m)
    (hG : G.norm.natDegree ≤ m) (hr : H-G=2*R) : R.norm.natDegree ≤ m := by
  have he : H=G+2^1*R := by rw [pow_one];linear_combination hr
  have hc := decompose he
  rw [integralBounds] at hH hG ⊢
  exact F559Profile.bounded_diff hG hH hc.1 hc.2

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
  have h0 : q.map down*z ≠ 0 := by rw [←hz];exact ASNormNe chartThirteen hg
  rw [hz,natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),hq.natDegree_map]
  exact Nat.le_add_right _ _

end
end F559Half.COverlap
end

section
/- Adapted from Anon16Fermat5p11.Part104 by bangbangcow. -/
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo F559BoundedPole F559Profile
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
    have hq (z : Integral) : z.norm=normPoly (X^59+5^58) 186264514923095703125 z.re z.im := by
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
end F559Half.COverlap
end

section
noncomputable section
namespace F559Half.CPole
open Polynomial F559Profile F513Half.Ideals F537Curve.Ideals
open LocalTwo (B up down upP)
open COverlap (Good affine z)
open CLocalTwo (Integral Rational inc)

abbrev model : ℚ[X] := X^59 - C (-(5^59/4))
def v (l : B) := upP (C l * X^30) + C (186264514923095703125/2:ℚ)
def I (p : B[X]) (l : B) : Ideal Rational := pairIdeal model (upP p) (v l)
def H (l : B) : Integral := ⟨-(C l*X^30),1⟩

set_option maxRecDepth 8192 in
theorem model_identity (l : B) : model - (v l)^2 =
    X^59+5^58-186264514923095703125*C (up l)*X^30-(C (up l))^2*X^60 := by
  let s := C (186264514923095703125/2:ℚ)
  have h2 : s+s=186264514923095703125 := by unfold s; rw [←map_add,show (186264514923095703125/2:ℚ)+186264514923095703125/2=186264514923095703125 by norm_num,map_ofNat]
  have hq : -C (-(5^59/4:ℚ)) - s^2 = 5^58 := by
    unfold s
    rw [←map_neg,←map_pow,←map_sub,show - -(5^59/4:ℚ) - (186264514923095703125/2)^2 = 5^58 by norm_num,
      map_pow,map_ofNat]
  unfold model v
  rw [map_mul,map_pow,show upP X=X from Polynomial.map_X _,
    show upP (C l)=C (up l) from Polynomial.map_C _]
  change X^59-C (-(5^59/4:ℚ)) - (C (up l)*X^30+s)^2 = _
  linear_combination hq-C (up l)*X^30*h2

theorem model_dvd {p : B[X]} {t l c : B} (hc : IsUnit c)
    (he : (1-C t*X)*p = C c * (X^59+5^58-186264514923095703125*C l*X^30-(C l)^2*X^60)) :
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
    · change upP (-(C l*X^30)) - CLocalTwo.shift * upP 1 = -(v l)
      rw [map_neg,map_one,mul_one,CLocalTwo.shift,v];ring
    · exact map_one _
  rw [Ideal.mem_comap,he]
  exact Ideal.subset_span (by simp)

theorem H_close {l e : B} {k : ℕ} (he : l = 2^k*e) :
    H l = z + 2^k * affine (-(C e*X^30)) := by
  rw [←map_ofNat affine 2,←map_pow,←map_mul]
  apply QuadraticAlgebra.ext
  · change -(C l * X^30) = 0+2^k * -(C e * X^30)
    rw [he,map_mul,map_pow,map_ofNat];ring
  · change (1:B[X]) = 1+0
    rw [add_zero]

theorem base_full : Full down 59 base := by
  have h : base.map down = X^59+1 := by
    rw [base,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_ofNat,
      map_X,←map_ofNat (C : GoodTwo.K →+* GoodTwo.K[X]) 5,show (5:GoodTwo.K)=1 by decide,map_one,
      one_pow]
  unfold Full
  rw [h]
  exact ⟨fun he => by have hd := CLocalTwo.chartThirteen;rw [he,natDegree_zero] at hd;omega,
    CLocalTwo.chartThirteen⟩

theorem at_pole {x y : ℚ} (h : ¬∃ a : B, up a=x) (hy : y^2+186264514923095703125*y=x^59+5^58) :
    ∃ k : ℕ, 0<k ∧ ∃ (p : B[X]) (l e : B), p.Monic ∧ p.natDegree=59 ∧ l=2^k*e ∧
      Perturb down k 59 29 p base ∧ Perturb down k (59*COverlap.exponent) 29 (p^COverlap.exponent) (base^COverlap.exponent) ∧
      Good (I p l) ∧ upP p ∣ model-(v l)^2 ∧
      z + 2^k * affine (-(C e*X^30)) ∈ (I p l).comap inc := by
  obtain ⟨t,l,w,ht,_,_,he,_,hw,htw,k,hk,e,he0,hl⟩ := pole_parameters h hy
  obtain ⟨c,hc,hm,hd,hg⟩ := normal ht hw he0 hl
  refine ⟨k,hk,C c*raw t l w,l,e,hm,hd,hl,hg,
    hg.odd_pow base_full hk (by decide) (r:=COverlap.exponent) COverlap.exponent_odd,good hm _,?_,?_⟩
  · apply model_dvd (t:=t) hc
    rw [mul_left_comm,cover htw he]
  · rw [← H_close hl]
    exact H_mem _ _

end F559Half.CPole
end

section
/- Adapted from Anon16Fermat5p11.Part107 by bangbangcow. -/
section
namespace F559Half.COverlap
open Polynomial CLocalTwo F559Profile
open LocalTwo (B upP up down downKer upInj)
noncomputable section

abbrev c13f := CPole.model
def pointP := F513Half.Ideals.pointIdeal c13f 5 (931322574615478515625/2)

theorem inc_affine (p : B[X]) : inc (affine p)=F513Half.Ideals.embed c13f (upP p) := by
  apply QuadraticAlgebra.ext
  · change upP p-CLocalTwo.shift*upP 0=upP p
    rw [map_zero,mul_zero,sub_zero]
  · exact map_zero _

def finiteI (x z : B) : Ideal Rational :=
  F537Curve.Ideals.pairIdeal c13f (upP (X-C x)) (C (up z+186264514923095703125/2))

set_option maxRecDepth 8192 in
theorem finiteDiv {x z : B} (he : z^2+186264514923095703125*z=x^59+5^58) :
    upP (X-C x) ∣ c13f - C (up z+186264514923095703125/2)^2 := by
  have hh := congrArg up he
  rw [map_add,map_add,map_mul,map_pow,map_pow,map_pow,map_ofNat,map_ofNat] at hh
  change (X-C x : B[X]).map up ∣ _
  rw [Polynomial.map_sub,map_X,map_C,dvd_iff_isRoot,IsRoot.def,
    c13f,CPole.model,eval_sub,eval_sub,eval_pow,eval_X,eval_C,eval_pow,eval_C]
  linear_combination -hh

theorem finiteGood (x z : B) : Good (finiteI x z) := by
  refine ⟨X-C x,monic_X_sub_C _,?_⟩
  rw [inc_affine]
  exact Ideal.subset_span (Set.mem_insert _ _)

set_option maxRecDepth 8192 in
theorem finiteP : finiteI 5 372529029846191406250 = pointP := by
  have hx : upP (X-C 5) = X-C 5 := by
    change (X-C 5 : B[X]).map up = _
    rw [Polynomial.map_sub,map_X,map_C,map_ofNat]
  have hz : up 372529029846191406250+186264514923095703125/2 = 931322574615478515625/2 := by rw [map_ofNat];norm_num
  rw [finiteI,hx,hz]
  rfl

theorem finiteVertical {x z : B} (he : z^2+186264514923095703125*z=x^59+5^58) (hz : down z = 0) :
    x-5 ∣ z-372529029846191406250 := by
  have hunit : IsUnit (z+558793544769287109375) := by
    apply unitLC
    rw [map_add,hz,map_ofNat,zero_add]
    decide
  apply hunit.dvd_mul_right.mp
  rw [show (z-372529029846191406250)*(z+558793544769287109375) = x^59-5^59 by linear_combination he]
  exact sub_dvd_pow_sub_pow _ _ _

theorem finiteX (x z : B) : affine (X-C x) ∈ (finiteI x z).comap inc := by
  rw [Ideal.mem_comap,inc_affine]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem finiteZ (x z : B) : (⟨-C z,1⟩ : Integral) ∈ (finiteI x z).comap inc := by
  have he : inc (⟨-C z,1⟩ : Integral) = F537Curve.Ideals.sectionY c13f (C (up z+186264514923095703125/2)) := by
    apply QuadraticAlgebra.ext
    · change upP (-C z)-CLocalTwo.shift*upP 1= -C (up z+186264514923095703125/2)
      rw [map_one,mul_one,map_neg,CLocalTwo.shift,map_add,show upP (C z) = C (up z) from map_C _]
      ring
    · exact map_one _
  rw [Ideal.mem_comap,he]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))


theorem dyadic_finite {x z : B} (he : z^2+186264514923095703125*z=x^59+5^58) (hn : x ≠ 5) :
    ∃ (k : ℕ) (u : B), 0 < k ∧ x = 5 + 2^k*u ∧ down u ≠ 0 := by
  have hh := congrArg down he
  rw [map_add,map_add,map_mul,map_pow,map_pow,map_pow,map_ofNat,map_ofNat] at hh
  have hf : ∀ a b : ZMod 2, b^2+186264514923095703125*b=a^59+5^58 → a-5=0 := by decide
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
    X-C 5 ∣ t.re+C 372529029846191406250*t.im := by
  change inc t ∈ Ideal.span { (⟨(X-C 5),0⟩ : Rational),
    (⟨-(C (931322574615478515625/2)),1⟩ : Rational)} at ht
  obtain ⟨a,b,ha⟩ := Ideal.mem_span_pair.mp ht
  have hp := congrArg (fun w : Rational => w.re.eval 5+(931322574615478515625/2)*w.im.eval 5) ha
  change (_:ℚ) = (upP t.re-CLocalTwo.shift*upP t.im).eval 5+(931322574615478515625/2)*(upP t.im).eval 5 at hp
  simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul,CLocalTwo.shift,eval_add,eval_mul,eval_pow,eval_neg,
    eval_sub,eval_X,eval_zero,eval_one,eval_C,evalUp] at hp
  rw [dvd_iff_isRoot,IsRoot.def,eval_add,eval_mul,eval_C]
  apply upInj
  rw [map_add,map_mul,map_ofNat,map_zero]
  linear_combination -hp

private theorem contractionP : pointP.comap inc ≤
    Ideal.span {affine (X-C 5), (⟨-C 372529029846191406250,1⟩ : Integral)} := by
  intro t ht
  obtain ⟨q,hq⟩ := vanishP ht
  refine Ideal.mem_span_pair.mpr ⟨affine q,affine t.im,?_⟩
  rw [mul_comm (affine q),←map_mul,←hq]
  apply QuadraticAlgebra.ext <;> simp [affine]; ring


theorem finite_lift {x z u : B} {k : ℕ} (he : z^2+186264514923095703125*z=x^59+5^58) (hz : down z=0)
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
end F559Half.COverlap

end

section
namespace F559Half.Ideals
open F513Half.Ideals F537Curve.Ideals
open Polynomial
noncomputable section

set_option maxRecDepth 8192 in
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

set_option maxRecDepth 8192 in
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
end F559Half.Ideals

namespace F559Half.COverlap
open Polynomial Ideals F513Half.Ideals F537Curve.Ideals CLocalTwo
open LocalTwo (B upP up down downKer upInj)
noncomputable section

theorem sep11 : IsCoprime c13f (derivative c13f) := by
  let a := C (4/5^59:ℚ)
  have ha : a * C (-(5^59/4:ℚ)) = -1 := by
    unfold a
    rw [←map_mul,show (4/5^59:ℚ)* -(5^59/4)= -1 by norm_num,map_neg,map_one]
  have hb : C (1/59:ℚ)*59=1 := by
    rw [←map_ofNat (C : ℚ →+* ℚ[X]) 59,←map_mul,show (1/59:ℚ)*59=1 by norm_num,map_one]
  refine ⟨a,-a*X*C (1/59:ℚ),?_⟩
  simp only [c13f,CPole.model,map_sub,derivative_C,sub_zero,derivative_X_pow,Nat.cast_ofNat,map_ofNat]
  linear_combination -ha - a*X^59*hb

def Pinned (I : Ideal Rational) (p : B[X]) :=
  I * I.map (conjugate c13f) = Ideal.span {inc (affine p)}

set_option maxRecDepth 8192 in
theorem pin_pair {p : B[X]} {v : ℚ[X]} (h : upP p ∣ c13f-v^2) :
    Pinned (pairIdeal c13f (upP p) v) p := by
  rw [Pinned,inc_affine]; exact pair_conj sep11 h

theorem Pinned.mul {I J : Ideal Rational} {p q : B[X]} (hi : Pinned I p) (hj : Pinned J q) :
    Pinned (I*J) (p*q) := by
  rw [Pinned,Ideal.map_mul,mul_mul_mul_comm,hi,hj,Ideal.span_singleton_mul_span_singleton,
    map_mul,map_mul]

theorem doubleBar (I : Ideal Rational) : (I.map (conjugate c13f)).map (conjugate c13f)=I := by
  let c := (conjugate c13f).toRingEquiv.toRingHom
  change (I.map c).map c = I
  rw [Ideal.map_map]
  have he : (conjugate c13f).toRingEquiv.toRingHom.comp
      (conjugate c13f).toRingEquiv.toRingHom = RingHom.id Rational := by
    apply RingHom.ext; intro t
    exact star_star t
  change c.comp c = RingHom.id Rational at he
  rw [he,Ideal.map_id]

theorem Pinned.conj {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) :
    Pinned (I.map (conjugate c13f)) p := by
  rw [Pinned,doubleBar,mul_comm];exact hi

theorem Pinned.good {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) (hp : p.Monic) :
    Good I := by
  refine ⟨p,hp,?_⟩
  have h : inc (affine p) ∈ I*I.map (conjugate c13f) := by
    rw [hi];exact Ideal.subset_span (by simp)
  exact Ideal.mul_le_left h

end
end F559Half.COverlap

end
end

section
/- Adapted from Anon16Fermat5p11.Part110 by bangbangcow. -/
namespace F559Half.COverlap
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
    (((I.map (F513Half.Ideals.conjugate c13f)).comap inc).map red) =
      ((I.comap inc).map red).map barFiber := by
  apply Ideal.ext
  intro y
  rw [Ideal.mem_map_iff_of_surjective _ redSurj,
    Ideal.mem_map_iff_of_surjective _ barFiber.surjective]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [Ideal.mem_comap,Ideal.mem_map_iff_of_surjective _
      (F513Half.Ideals.conjugate c13f).surjective] at hx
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
    exact Ideal.mem_map_of_mem (F513Half.Ideals.conjugate c13f) (show inc x ∈ I from hx)

theorem affineRed (p : B[X]) :
    red (affine p) = algebraMap K[X] Fiber (p.map down) := by
  apply QuadraticAlgebra.ext
  · change downP p - 0*downP 0 = downP p
    rw [zero_mul,sub_zero]
  · exact map_zero downP

theorem pin_fiber {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) (hp : p.Monic)
    {g : Fiber} (hg : ((I.comap inc).map CLocalTwo.red)^exponent=Ideal.span {g}) :
    g.norm=(p.map down)^exponent := by
  let _ := ASDomain chartThirteen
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
end F559Half.COverlap
end

section
/- Adapted from Anon16Fermat5p11.Part111 by bangbangcow. -/
namespace F559Half.COverlap
open Polynomial Ideals F513Half.Ideals F537Curve.Ideals CLocalTwo F559Profile
open LocalTwo (B upP up down downKer upInj)
noncomputable section

def Origin (I : Ideal Rational) (p : B[X]) (H : Integral) (k d i : ℕ) :=
  0<k ∧ (i=1 ∨ i=29) ∧ p.Monic ∧ p.natDegree=d ∧ Pinned I p ∧
    Near (I.comap inc) k H ∧ H.norm.natDegree=d ∧ IsUnit (H.norm.coeff d) ∧
    Perturb down k d i (C (H.norm.coeff d)*p) H.norm ∧
    (i = 1 → d = 2 ∧ H.norm = (X-C 5)*(X-C 5) ∧ p.eval 5 = 0)

theorem pinP : Pinned pointP (X-C 5) := by
  rw [←finiteP]
  exact pin_pair (finiteDiv (by norm_num))

theorem finite_near {x y u : B} {k : ℕ} (he : y^2+186264514923095703125*y=x^59+5^58) (hz : down y=0)
    (hx : x = 5 + 2^k*u) :
    Near ((finiteI x y * pointP.map (conjugate c13f)).comap inc) k (affine (X-C 5)) := by
  have hx' := finite_lift he hz hx
  let J := pointP.map (conjugate c13f)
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

theorem finite_origin {x y : B} (he : y^2+186264514923095703125*y=x^59+5^58)
    (hz : down y=0) (hn : x ≠ 5) :
    ∃ k, Origin (finiteI x y * pointP.map (conjugate c13f))
      ((X-C x)*(X-C 5)) (affine (X-C 5)) k 2 1 := by
  obtain ⟨k,u,hk,hx,hu⟩ := dyadic_finite he hn
  have hp : Pinned (finiteI x y) (X-C x) := pin_pair (finiteDiv he)
  have hct : ∀ a : B, ((X-C a)*(X-C (5:B))).natDegree=2 := by
    intro a
    rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
      natDegree_X_sub_C,natDegree_X_sub_C]
  have hnorm : (affine (X-C 5)).norm = (X-C 5)*(X-C 5) := by
    rw [QuadraticAlgebra.norm_def]
    change (X-C 5)*(X-C 5)+(-186264514923095703125)*(X-C 5)*0-(X^59+5^58)*0*0 = (_:B[X])
    ring
  have hm : (affine (X-C 5)).norm.coeff 2=1 := by
    rw [hnorm,←hct 5,coeff_natDegree]
    exact ((monic_X_sub_C _).mul (monic_X_sub_C _)).leadingCoeff
  refine ⟨k,hk,Or.inl rfl,(monic_X_sub_C _).mul (monic_X_sub_C _),hct _,hp.mul pinP.conj,
    finite_near he hz hx,by rw [hnorm,hct],by rw [hm];exact isUnit_one,?_,
    fun _ => ⟨rfl,hnorm,by simp⟩⟩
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

theorem pole_origin {x y : ℚ} (h : ¬∃ a : B, up a=x) (hy : y^2+186264514923095703125*y=x^59+5^58) :
    ∃ (I : Ideal Rational) (p : B[X]) (k : ℕ), Origin I p z k 59 29 := by
  obtain ⟨k,hk,p,l,e,hm,hd,_,hg,_,_,hv,hnear⟩ := CPole.at_pole h hy
  have hn : z.norm = -CPole.base := by
    rw [QuadraticAlgebra.norm_def]
    change 0*0+(-186264514923095703125)*0*1-(X^59+5^58)*1*1 = -(X^59+5^58:B[X])
    ring
  have hc : z.norm.coeff 59 = -1 := by rw [hn,coeff_neg,CPole.base_coeff]
  refine ⟨CPole.I p l,p,k,hk,Or.inr rfl,hm,hd,pin_pair hv,
    ⟨_,hnear,-affine (-(C e*X^30)),by ring⟩,?_,?_,?_,by intro hbad; omega⟩
  · rw [hn,natDegree_neg,CPole.base,←map_ofNat (C : B →+* B[X]) 5,←map_pow,
      natDegree_X_pow_add_C]
  · rw [hc];exact isUnit_one.neg
  · have ne : C (-1:B)*p = -p := by rw [map_neg,map_one];ring
    rw [hc,ne,hn]
    obtain ⟨E,he,hE,hD⟩ := hg
    refine ⟨-E,by rw [he];ring,?_,?_⟩
    · rw [Polynomial.map_neg];exact neg_ne_zero.mpr hE
    · rw [Polynomial.map_neg,natDegree_neg,hD]

theorem integral_y {x : B} {y : ℚ} (hy : y^2+186264514923095703125*y=(up x)^59+5^58) :
    ∃ l : B, up l=y ∧ l^2+186264514923095703125*l=x^59+5^58 := by
  rcases CPole.unit_or_den y with ⟨l,hl⟩|⟨n,hn,a,ha,heq⟩
  · refine ⟨l,hl,upInj ?_⟩
    simpa only [map_add,map_pow,map_mul,map_ofNat,hl] using hy
  · have hu : a^2+186264514923095703125*a*2^n=(x^59+5^58)*(2^n)^2 := by
      apply upInj
      simp only [map_add,map_mul,map_pow,map_ofNat,←heq]
      linear_combination (2^n)^2*hy
    have hd := congrArg down hu
    simp only [map_pow,map_mul,map_add,map_ofNat,show (2:GoodTwo.K)=0 by decide,zero_pow hn.ne',
      zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hd
    exact False.elim (pow_ne_zero 2 ha hd)

end
end F559Half.COverlap
end

section
/- Adapted from Anon16Fermat5p11.Part112 by bangbangcow. -/
section
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo F559BoundedPole F559Profile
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
    change t.re + (2^m * (e.re /ₘ d)+(X^59+5^58)*0*(e.im /ₘ d))=
      ((d*t.re+(X^59+5^58)*0*t.im)+(2^m*e.re+(X^59+5^58)*0*e.im)) /ₘ d
    simp only [mul_zero,zero_mul,add_zero]
    exact (polyDiv hd t.re e.re m).symm
  · rw [←map_ofNat affine 2,←map_pow]
    change t.im + (2^m*(e.im /ₘ d)+0*(e.re /ₘ d)+(-186264514923095703125)*0*(e.im /ₘ d))=
      ((d*t.im+0*t.re+(-186264514923095703125)*0*t.im)+(2^m*e.im+0*e.re+(-186264514923095703125)*0*e.im)) /ₘ d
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
    (haY.weaken (Nat.succ_le_succ hn)) hy' hy haH (by rw [hdeg];exact hb)
  rw [hdeg] at hGn
  apply normCoeff G H t e q ε k hq hGn (hd _ ht) hGe _ hε
  have hH' := (integralBounds _ _).mp hb
  have hG' := (integralBounds _ _).mp hGn
  obtain ⟨h1,h2⟩ := decompose hE
  have hev := bounded_diff hH' hG' h1 h2
  have heq (z : Integral) : z.norm=normPoly (X^59+5^58) 186264514923095703125 z.re z.im := by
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


set_option maxRecDepth 8192 in
theorem norm_inc (k : Integral) :
    (inc k).norm = k.norm.map up := by
  unfold inc
  exact norm_translate _ _ _ _ _



theorem Pinned.norm_dvd {I : Ideal Rational} {p : B[X]} (hi : Pinned I p)
    (hp : p.Monic) (n : ℕ) (t : Integral) (ht : t ∈ (I.comap inc)^n) :
    p^n ∣ t.norm := by
  have h' : I^n*(I^n).map (F513Half.Ideals.conjugate c13f) = Ideal.span {F513Half.Ideals.embed c13f (upP (p^n))} := by
    rw [Ideal.map_pow,←mul_pow,hi,Ideal.span_singleton_pow,inc_affine,map_pow,map_pow]
  rw [←contractPow,Ideal.mem_comap] at ht
  apply (Polynomial.map_dvd_map up upInj (hp.pow n)).mp
  rw [←norm_inc]
  apply F513Half.Ideals.reflectDvd c13f
  change F513Half.Ideals.embed c13f (upP (p^n)) ∣ algebraMap ℚ[X] Rational (inc t).norm
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,←Ideal.mem_span_singleton,←h']
  exact Ideal.mul_mem_mul ht (Ideal.mem_map_of_mem (F513Half.Ideals.conjugate c13f) ht)

theorem Near.pow {I : Ideal Integral} {H : Integral} {k : ℕ} (h : Near I k H) (e : ℕ) :
    Near (I^e) k (H^e) := by
  obtain ⟨t,ht,c,hc⟩ := h
  have hh : (2:Integral)^k ∣ H-t := ⟨c,by rw [hc,add_sub_cancel_left]⟩
  obtain ⟨b,hb⟩ := dvd_trans hh (sub_dvd_pow_sub_pow H t e)
  exact ⟨t^e,Ideal.pow_mem_pow ht e,b,by linear_combination hb⟩

end
end F559Half.COverlap

end

section
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo F559Profile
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

end
end F559Half.COverlap
end
end
