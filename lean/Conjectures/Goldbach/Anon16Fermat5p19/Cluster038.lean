import Conjectures.Goldbach.Anon16Fermat5p19.Cluster032
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster037
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster021
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

section
noncomputable section
namespace Fermat519.RealNine
open F519Half Polynomial NumberField Module
local instance hirForCompare19 : Fact (Irreducible F519Half.f) := Fermat519.RealNine.hir

def SignEq (x y : O4) := x=y ∨ x= -y

theorem ratK (r:ℚ) : (algebraMap ℚ K) r = (r:K) := by simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) r

theorem int_sign {a:ℤ} (ha:Odd a) : SignEq (a:O4) 1 := by
  obtain ⟨b,rfl⟩ := ha
  rcases Int.even_or_odd b with ⟨c,rfl⟩|⟨c,rfl⟩
  · left; push_cast; linear_combination c*four_eq
  · right; push_cast; linear_combination ((c:O4)+1)*four_eq

theorem int_sign_of_unit {a:ℤ} (ha : IsUnit (a:O4)) : SignEq (a:O4) 1 := by
  apply int_sign
  rw [←Int.not_even_iff_odd]
  rintro ⟨c,rfl⟩
  apply two_ne
  apply ha.mul_right_cancel
  push_cast
  linear_combination c*four_eq

theorem compare_units {a b : ℤ} {x y : O4} (hab : IsCoprime a b)
    (hx : IsUnit x) (hy : IsUnit y) (he : (a:O4)*x = (b:O4)*y) :
    SignEq x y := by
  obtain ⟨u,v,huv⟩ := hab
  have h : (u:O4)*a+v*b = 1 := by exact_mod_cast congrArg (Int.castRingHom O4) huv
  have ha : IsUnit (a:O4) := by
    apply isUnit_of_mul_isUnit_left (y:=(u:O4)*y+v*x)
    convert hy using 1
    linear_combination v*he + y*h
  have hb : IsUnit (b:O4) := by
    apply isUnit_of_mul_isUnit_left (y:=y)
    rw [←he]
    exact ha.mul hx
  rcases int_sign_of_unit ha with h1|h1 <;> rcases int_sign_of_unit hb with h2|h2 <;>
    simp only [h1,h2,neg_mul,one_mul,neg_neg,neg_eq_iff_eq_neg] at he
  · exact Or.inl he
  · exact Or.inr he
  · exact Or.inr he
  · exact Or.inl he

theorem primitive_clear {z:K} (hz : z ≠ 0) :
    ∃ (k:ℚ) (u:O), (u:K) = (k:K)*z ∧ (res4 u)^1022 = 1 := by
  obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective (g:=f) z
  have hp' : AdjoinRoot.mk f (p %ₘ f) = z :=
    (AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub p f)).trans hp
  obtain ⟨k,U,_,hu,he,hd⟩ := F519Half.clear (show p %ₘ f ≠ 0 by
    intro h; rw [h,map_zero] at hp'; exact hz hp'.symm)
  refine ⟨k,aeval beta U,?_,res4_eval_pow1022 hu (by
    rw [hd,←f_deg]; exact natDegree_modByMonic_lt p f_monic f_ne_one)⟩
  change algebraMap O K (aeval beta U) = _
  rw [←aeval_algebraMap_apply]
  change aeval (AdjoinRoot.root f) U = _
  rw [←aeval_map_algebraMap ℚ]
  refine (AdjoinRoot.aeval_eq _).trans ?_
  change AdjoinRoot.mk f (U.map rat) = _
  rw [he,map_mul,hp',AdjoinRoot.mk_C,←AdjoinRoot.algebraMap_eq]
  exact congrArg (· * z) (ratK k)

theorem compare_sign {e d:O} {z:K} {r:ℚ} (he:IsUnit e) (hz:z≠0)
    (h : (e:K)*z^2=(r:K)*(d:K))
    (hd : (res4 d)^1022=1) : SignEq ((res4 e)^511) ((res4 d)^511) := by
  obtain ⟨k,u,hk,hu⟩ := primitive_clear hz
  let q := k^2*r
  have hq : (e:K)*(u:K)^2 = (q:K)*(d:K) := by
    rw [hk]
    unfold q; push_cast
    linear_combination (k:K)^2 * h
  have hc : IsCoprime (q.den:ℤ) q.num := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact q.reduced.symm
  have hden : ((q.den:ℤ):O)*(e*u^2) = (q.num:O)*d := by
    apply IsFractionRing.injective O K
    simp only [map_mul,map_pow,map_intCast,Int.cast_natCast]
    change (q.den:K)*((e:K)*(u:K)^2)=(q.num:K)*(d:K)
    rw [hq,←mul_assoc]
    have hn := congrArg (algebraMap ℚ K) (Rat.den_mul_eq_num q)
    simp only [map_mul,map_natCast,map_intCast,ratK] at hn
    rw [hn]
  have h4 := congrArg res4 hden
  simp only [map_mul,map_intCast,map_pow] at h4
  have hu' : IsUnit (res4 u) := IsUnit.of_mul_eq_one ((res4 u)^1021)
    (by rw [←pow_succ'];exact hu)
  have hd' : IsUnit (res4 d) := IsUnit.of_mul_eq_one ((res4 d)^1021)
    (by rw [←pow_succ'];exact hd)
  have h511 : (res4 e * res4 u ^ 2)^511=(res4 e)^511 := by
    rw [mul_pow,←pow_mul,hu,mul_one]
  rcases compare_units hc ((he.map res4).mul (hu'.pow 2)) hd' h4 with h'|h'
  · left; rw [←h511,h']
  · right; rw [←h511,h',Odd.neg_pow (by decide : Odd (511:ℕ))]

theorem compare_scaled {e d:O} {z:K} {r:ℚ} {a:ℤ} {w:O4}
    (he:IsUnit e) (hz:z≠0) (h : (e:K)*z^2=(r:K)*(d:K))
    (ha:Odd a) (hd:res4 d=(a:O4)*w) (hw:w^1022=1) :
    SignEq ((res4 e)^511) (w^511) := by
  have hd' : (res4 d)^1022 = 1 := by
    rw [hd]
    rcases int_sign ha with h'|h' <;> rw [h',mul_pow,hw] <;> norm_num
  have hc := compare_sign he hz h hd'
  rw [hd] at hc
  rcases int_sign ha with h'|h'
  · rw [h',one_mul] at hc; exact hc
  · rw [h',neg_mul,one_mul,Odd.neg_pow (by decide : Odd (511:ℕ)),SignEq,neg_neg] at hc
    exact Or.symm hc

theorem mkC (a:ℚ) : AdjoinRoot.mk f (C a) = (a:K) :=
  (AdjoinRoot.mk_C _).trans (ratK _)

theorem signed_ne {A:ℚ[X]} (h:A.Monic) (hd:A.natDegree≤4) :
    AdjoinRoot.mk f ((-1)^A.natDegree*A) ≠ 0 := by
  rw [map_mul,map_pow,map_neg,map_one]
  refine mul_ne_zero (by simp) ?_
  intro he
  exact h.ne_zero (eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_zero.mp he)
    (by rw [f_deg];omega))

end Fermat519.RealNine
end
end

section
namespace Fermat519.RealNine
variable {R : Type*} [CommRing R] {t : R}

def FrobNine (z : R) := ∃ w, z^512=z+2*w

private theorem evenSum (x y : R) (n : ℕ) :
    ∃ u,(x+y)^(2^n)=x^(2^n)+y^(2^n)+2*u := by
  induction n with
  | zero => exact ⟨0,by ring⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    rw [pow_succ,pow_mul,pow_mul,pow_mul,hu]
    exact ⟨x^(2^n)*y^(2^n)+2*u*(x^(2^n)+y^(2^n)+u),by ring⟩

theorem FrobNine.add {x y : R} (hx : FrobNine x) (hy : FrobNine y) :
    FrobNine (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨u,hu⟩ := evenSum x y 9
  rw [show (2:ℕ)^9=512 by decide,ha,hb] at hu
  exact ⟨a+b+u,by rw [hu];ring⟩

theorem FrobNine.pow {x : R} (hx : FrobNine x) (n : ℕ) :
    FrobNine (x^n) := by
  induction n with
  | zero => exact ⟨0,by rw [pow_zero,one_pow,mul_zero,add_zero]⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨a,ha⟩ := hx
    rw [pow_succ]
    exact ⟨x^n*a+x*u+2*a*u,by rw [mul_pow,hu,ha];ring⟩

theorem FrobNine.one : FrobNine (1:R) :=
  ⟨0,by rw [one_pow,mul_zero,add_zero]⟩

theorem FrobNine.square {x : R} (hx : FrobNine x) (h4 : (4:R)=0) :
    x^1024=x^2 := by
  obtain ⟨u,hu⟩ := hx
  rw [show (1024:ℕ)=512*2 by decide,pow_mul,hu]
  linear_combination (x*u+u^2)*h4

theorem FrobNine.power {x y v : R} (hy : FrobNine y) (h4 : (4:R)=0)
    (he : x*y^2=1+2*v) : x^511=1+2*v := by
  let z := 1+2*v
  have hz : z^2=1 := by unfold z;linear_combination (v+v^2)*h4
  have hz' : x*y^2*z=1 := by rw [he];simpa only [z,sq] using hz
  have hy1 : y^1022=1 := by
    calc
      y^1022 = y^1022*(x*y^2*z) := by rw [hz',mul_one]
      _ = x*(y^1022*y^2)*z := by ac_rfl
      _ = 1 := by rw [←pow_add,show (1022:ℕ)+2=1024 by decide,hy.square h4,hz']
  calc
    x^511 = (x*y^2)^511 := by rw [mul_pow,←pow_mul,show (2:ℕ)*511=1022 by decide,hy1,mul_one]
    _ = 1+2*v := by rw [he,show (511:ℕ)=2*255+1 by decide,pow_succ,pow_mul,hz,one_pow,one_mul]

set_option maxHeartbeats 1200000 in
theorem frob_t (hf : g t=0) : FrobNine t := by
  unfold g at hf
  have h8 : ∃ v, t^8=t^8+2*v := ⟨0,by ring⟩
  obtain ⟨w16,hw16⟩ : ∃ w, t^16=t^3+t+2*w := by
    obtain ⟨w,hw⟩ := h8
    rw [show (16:ℕ)=8*2 by decide,pow_mul,hw]
    refine ⟨(630*t^8-220*t^7-3136*t^6+1268*t^5+4900*t^4-2000*t^3-2400*t^2+738*t+175)+2*w*(t^8+w),?_⟩
    linear_combination (t^7-t^6+9*t^5-10*t^4+54*t^3-65*t^2+273*t-350)*hf
  obtain ⟨w32,hw32⟩ : ∃ w, t^32=t^6+t^2+2*w := by
    rw [show (32:ℕ)=16*2 by decide,pow_mul,hw16]
    refine ⟨(t^4)+2*w16*(t^3+t+w16),?_⟩
    linear_combination (0)*hf
  obtain ⟨w64,hw64⟩ : ∃ w, t^64=t^7+t^5+t+2*w := by
    rw [show (64:ℕ)=32*2 by decide,pow_mul,hw32]
    refine ⟨(28*t^8-6*t^7-112*t^6+32*t^5+158*t^4-53*t^3-72*t^2+20*t+5)+2*w32*(t^6+t^2+w32),?_⟩
    linear_combination (t^3-t^2+9*t-10)*hf
  obtain ⟨w128,hw128⟩ : ∃ w, t^128=t^5+t^3+t+2*w := by
    rw [show (128:ℕ)=64*2 by decide,pow_mul,hw64]
    refine ⟨(196*t^8-50*t^7-874*t^6+292*t^5+1288*t^4-471*t^3-606*t^2+178*t+43)+2*w64*(t^7+t^5+t+w64),?_⟩
    linear_combination (t^5-t^4+11*t^3-12*t^2+73*t-86)*hf
  obtain ⟨w256,hw256⟩ : ∃ w, t^256=t^8+t^7+t^6+t^4+1+2*w := by
    rw [show (256:ℕ)=128*2 by decide,pow_mul,hw128]
    refine ⟨(5*t^8-t^7-13*t^6+3*t^5+18*t^4-5*t^3-7*t^2+2*t)+2*w128*(t^5+t^3+t+w128),?_⟩
    linear_combination (t-1)*hf
  obtain ⟨w512,hw512⟩ : ∃ w, t^512=t+2*w := by
    rw [show (512:ℕ)=256*2 by decide,pow_mul,hw256]
    refine ⟨(706*t^8+810*t^7-2538*t^6-2750*t^5+2400*t^4+2404*t^3-320*t^2-394*t-47)+2*w256*(t^8+t^7+t^6+t^4+1+w256),?_⟩
    linear_combination (t^7+t^6+10*t^5+7*t^4+62*t^3+30*t^2+312*t+95)*hf
  exact ⟨w512,hw512⟩
end Fermat519.RealNine
end

section
namespace Fermat519.RealNine
variable {R : Type*} [CommRing R]
def e0 (x : R) : R := x^8-8*x^6+19*x^4-12*x^2+2
theorem e0_unit {x : R} (h : g x = 0) : IsUnit (e0 x) := by
  apply IsUnit.of_mul_eq_one (-2*x^8-2*x^7+15*x^6+13*x^5-35*x^4-25*x^3+24*x^2+13*x+2)
  unfold g at h
  unfold e0
  linear_combination (-2*x^7+15*x^5-31*x^3-x^2+11*x+3) * h

def e1 (x : R) : R := x^4-5*x^2+6
theorem e1_unit {x : R} (h : g x = 0) : IsUnit (e1 x) := by
  apply IsUnit.of_mul_eq_one (x^7-5*x^5+5*x^3+x^2-x)
  unfold g at h
  unfold e1
  linear_combination (x^2-x-1) * h

def e2 (x : R) : R := -x^8-x^7+7*x^6+5*x^5-15*x^4-5*x^3+10*x^2-x+1
theorem e2_unit {x : R} (h : g x = 0) : IsUnit (e2 x) := by
  apply IsUnit.of_mul_eq_one (x^8-x^7-8*x^6+8*x^5+20*x^4-17*x^3-15*x^2+6*x+2)
  unfold g at h
  unfold e2
  linear_combination (-x^7+x^6+7*x^5-8*x^4-12*x^3+14*x^2-x+1) * h

def e3 (x : R) : R := x^2-x
theorem e3_unit {x : R} (h : g x = 0) : IsUnit (e3 x) := by
  apply IsUnit.of_mul_eq_one (2*x^8+3*x^7-14*x^6-20*x^5+29*x^4+38*x^3-17*x^2-17*x+3)
  unfold g at h
  unfold e3
  linear_combination (2*x-1) * h

def e4 (x : R) : R := x^6-6*x^4-x^3+9*x^2+3*x
theorem e4_unit {x : R} (h : g x = 0) : IsUnit (e4 x) := by
  apply IsUnit.of_mul_eq_one (-x^8+8*x^6+x^5-20*x^4-4*x^3+18*x^2+3*x-4)
  unfold g at h
  unfold e4
  linear_combination (-x^5+x^4+5*x^3-2*x^2-7*x-1) * h

def e5 (x : R) : R := -x^7+8*x^5-19*x^3+12*x+2
theorem e5_unit {x : R} (h : g x = 0) : IsUnit (e5 x) := by
  apply IsUnit.of_mul_eq_one (2*x^8+x^7-17*x^6-7*x^5+47*x^4+14*x^3-45*x^2-6*x+10)
  unfold g at h
  unfold e5
  linear_combination (-2*x^6+x^5+16*x^4-7*x^3-37*x^2+13*x+19) * h

def e6 (x : R) : R := x^7-x^6-7*x^5+6*x^4+14*x^3-9*x^2-7*x+4
theorem e6_unit {x : R} (h : g x = 0) : IsUnit (e6 x) := by
  apply IsUnit.of_mul_eq_one (-x^8-x^7+8*x^6+6*x^5-19*x^4-11*x^3+12*x^2+7*x+1)
  unfold g at h
  unfold e6
  linear_combination (-x^6+x^5+7*x^4-7*x^3-10*x^2+6*x+3) * h

def e7 (x : R) : R := x^8+x^7-7*x^6-6*x^5+15*x^4+10*x^3-10*x^2-3*x+3
theorem e7_unit {x : R} (h : g x = 0) : IsUnit (e7 x) := by
  apply IsUnit.of_mul_eq_one (-x^8-x^7+9*x^6+5*x^5-26*x^4-4*x^3+24*x^2-4*x-1)
  unfold g at h
  unfold e7
  linear_combination (-x^7-x^6+8*x^5+4*x^4-19*x^3-x^2+11*x-4) * h

def e8 (x : R) : R := -x^8+8*x^6-20*x^4+x^3+16*x^2-3*x
theorem e8_unit {x : R} (h : g x = 0) : IsUnit (e8 x) := by
  apply IsUnit.of_mul_eq_one (-x^6-x^5+4*x^4+4*x^3-2*x^2-x+1)
  unfold g at h
  unfold e8
  linear_combination (x^5-4*x^3-x^2+2*x-1) * h

def u23 (x : R) : R := -x^7+7*x^5-14*x^3+6*x+1
theorem u23_unit {x : R} (h : g x = 0) : IsUnit (u23 x) := by
  apply IsUnit.of_mul_eq_one (2*x^8+2*x^7-16*x^6-13*x^5+43*x^4+25*x^3-44*x^2-14*x+13)
  unfold g at h
  unfold u23
  linear_combination (-2*x^6+14*x^4-x^3-28*x^2+4*x+12) * h

def u45 (x : R) : R := -x^5-x^4+5*x^3+4*x^2-5*x-1
theorem u45_unit {x : R} (h : g x = 0) : IsUnit (u45 x) := by
  apply IsUnit.of_mul_eq_one (-2*x^8-x^7+16*x^6+7*x^5-42*x^4-15*x^3+41*x^2+9*x-11)
  unfold g at h
  unfold u45
  linear_combination (2*x^4+x^3-10*x^2-4*x+10) * h

def u67 (x : R) : R := x^7+x^6-6*x^5-5*x^4+9*x^3+6*x^2
theorem u67_unit {x : R} (h : g x = 0) : IsUnit (u67 x) := by
  apply IsUnit.of_mul_eq_one (x^8+x^7-9*x^6-7*x^5+27*x^4+14*x^3-29*x^2-7*x+8)
  unfold g at h
  unfold u67
  linear_combination (x^6+x^5-7*x^4-5*x^3+13*x^2+5*x-1) * h

def u89 (x : R) : R := -x^7+7*x^5-14*x^3-x^2+7*x+3
theorem u89_unit {x : R} (h : g x = 0) : IsUnit (u89 x) := by
  apply IsUnit.of_mul_eq_one (x^7-6*x^5-x^4+10*x^3+3*x^2-3*x)
  unfold g at h
  unfold u89
  linear_combination (-x^5+x^4+4*x^3-2*x^2-4*x-1) * h

def cand (x : R) (i j k l : Bool) : R :=
  (if i then u23 x else 1) * (if j then u45 x else 1) * (if k then u67 x else 1) * (if l then u89 x else 1)
def basisVal (x : R) (i : Fin 9) : R := ![e0 x,e1 x,e2 x,e3 x,e4 x,e5 x,e6 x,e7 x,e8 x] i
theorem basisVal_unit {x : R} (h : g x = 0) (i : Fin 9) : IsUnit (basisVal x i) := by
  fin_cases i
  · exact e0_unit h
  · exact e1_unit h
  · exact e2_unit h
  · exact e3_unit h
  · exact e4_unit h
  · exact e5_unit h
  · exact e6_unit h
  · exact e7_unit h
  · exact e8_unit h
end Fermat519.RealNine
end
