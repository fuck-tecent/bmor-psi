import Conjectures.Goldbach.Anon16Fermat5p19.Cluster007
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster005
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster003

section
namespace F519Half.COverlap
open Polynomial CLocalTwo F519Profile
open LocalTwo (B)

theorem norm_error (G t e : Integral) (r : ℕ) (h : G = t+2^r*e) :
    ∃ W : B[X], G.norm = t.norm + 2^r*W := by
  rw [←map_ofNat affine 2,←map_pow] at h
  have hre : G.re = t.re+2^r*e.re := by
    rw [h]
    change t.re + (2^r*e.re+(X^19+5^18)*0*e.im) = _
    simp only [mul_zero,zero_mul,add_zero]
  have him : G.im = t.im+2^r*e.im := by
    rw [h]
    change t.im + (2^r*e.im+0*e.re+(-1953125)*0*e.im) = _
    simp only [mul_zero,zero_mul,add_zero]
  refine ⟨2*t.re*e.re - 1953125*(t.re*e.im+t.im*e.re) - 2*(X^19+5^18)*t.im*e.im + 2^r*e.norm,?_⟩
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

end F519Half.COverlap
end

section
noncomputable section
namespace F519Half.CPole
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
    (he : z^2+1953125*(up t)^10*z=up t+5^18*(up t)^20) :
    ∃ l : B, up l=z ∧ l^2+1953125*t^10*l=t+5^18*t^20 := by
  rcases unit_or_den z with ⟨l,hl⟩|⟨n,hn,a,ha,heq⟩
  · refine ⟨l,hl,upInj ?_⟩
    simpa only [map_add,map_pow,map_mul,map_ofNat,hl] using he
  · have hu : a^2+1953125*t^10*a*2^n=(t+5^18*t^20)*(2^n)^2 := by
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

theorem pole_parameters (h : ¬∃ a : B, up a=x) (hy : y^2+1953125*y=x^19+5^18) :
    ∃ t l w : B, down t=0 ∧ x*up t=1 ∧ y=up l*x^10 ∧
      l^2+1953125*t^10*l=t+5^18*t^20 ∧ down l=0 ∧ down w=0 ∧ t=l*w ∧
      ∃ k : ℕ, 0<k ∧ ∃ e : B, down e ≠ 0 ∧ l=2^k*e := by
  obtain ⟨t,ht,hx⟩ := inv_parameter h
  have ht0 : t ≠ 0 := by intro hh;rw [hh,map_zero,mul_zero] at hx;exact zero_ne_one hx
  have he : (y*(up t)^10)^2 + 1953125*(up t)^10*(y*(up t)^10)=up t+5^18*(up t)^20 := by
    have h0 : x^19*(up t)^20=up t := by rw [pow_succ (up t) 19,←mul_assoc,←mul_pow,hx,one_pow,one_mul]
    linear_combination (up t)^20*hy+h0
  obtain ⟨l,hl,heq⟩ := integral_root he
  have hd := congrArg down heq
  simp only [map_add,map_mul,map_pow,ht,zero_pow (by decide : 10 ≠ 0),zero_pow (by decide : 20 ≠ 0),
    mul_zero,zero_mul,add_zero] at hd
  have hl0 : down l=0 := by by_contra hh; exact pow_ne_zero 2 hh hd
  obtain ⟨c,hc⟩ := (unitLC (b:=1+5^18*t^19) (by rw [map_add,map_one,map_mul,map_pow,
    map_pow,ht,zero_pow (by decide),mul_zero,add_zero];exact one_ne_zero)).exists_right_inv
  let w := (l+1953125*t^10)*c
  have hw : down w=0 := by
    rw [show w=(l+1953125*t^10)*c by rfl,map_mul,map_add,map_mul,map_pow,ht,hl0,
      zero_pow (by decide),mul_zero,add_zero,zero_mul]
  have htw : t=l*w := by
    unfold w
    linear_combination -c*heq-t*hc
  have hn : l ≠ 0 := by intro h0;apply ht0;rw [htw,h0,zero_mul]
  refine ⟨t,l,w,ht,hx,?_,heq,hl0,hw,htw,max_order hn hl0⟩
  rw [hl,mul_assoc,←mul_pow,mul_comm (up t),hx,one_pow,mul_one]

end F519Half.CPole
end
end

section
noncomputable section
namespace F519Half.CPole
open Polynomial GoodTwo F519Profile
open LocalTwo (B up down)
open COverlap (unitLC)

def base : B[X] := X^19+5^18

def err (t w : B) : B[X] :=
  5^18*C w*X*(1+C t*X+(C t*X)^2+(C t*X)^3+(C t*X)^4+(C t*X)^5+(C t*X)^6+(C t*X)^7+(C t*X)^8) +
  (5^18*C w*(C t)^9-1953125)*X^10*(1+C t*X+(C t*X)^2+(C t*X)^3+(C t*X)^4+(C t*X)^5+(C t*X)^6+(C t*X)^7+(C t*X)^8+(C t*X)^9)

def raw (t l w : B) := base + C l*err t w

variable {t l w : B}

theorem cover (htw : t=l*w) (he : l^2+1953125*t^10*l=t+5^18*t^20) :
    (1-C t*X)*raw t l w = X^19+5^18-1953125*C l*X^10-(C l)^2*X^20 := by
  have he' := congrArg (C : B →+* B[X]) he
  simp only [map_pow,map_add,map_mul,map_ofNat] at he'
  have ht : C t=C l*C w := by rw [htw,map_mul]
  unfold raw err base
  rw [ht] at he' ⊢
  linear_combination X^20*he'

theorem err_reduction (ht : down t=0) (hw : down w=0) :
    (err t w).map down = (X:K[X])^10 := by
  simp only [err,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_ofNat,map_C,map_X,ht,hw,map_zero,mul_zero,zero_mul,
    zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 5 ≠ 0),zero_pow (by decide : 6 ≠ 0),zero_pow (by decide : 7 ≠ 0),zero_pow (by decide : 8 ≠ 0),zero_pow (by decide : 9 ≠ 0),add_zero,mul_one]
  rw [←map_ofNat (C : K →+* K[X]) 1953125,show (1953125:K)=1 by decide,map_one]
  have hn : (-1 : K[X]) = 1 := by
    rw [←map_one (C : K →+* K[X]),←map_neg,show (-1:K)=1 by decide]
  rw [zero_sub,hn,one_mul,zero_add]

theorem base_coeff : base.coeff 19 = 1 := by
  rw [base,coeff_add,coeff_X_pow_self,←map_ofNat (C : B →+* B[X]) 5,←map_pow,coeff_C]
  norm_num

theorem raw_degree (t l w : B) : (raw t l w).natDegree ≤ 19 := by
  unfold raw base err
  compute_degree

theorem err_top (ht : down t=0) (hw : down w=0) : down ((err t w).coeff 19)=0 := by
  rw [← coeff_map,err_reduction ht hw,coeff_X_pow];decide

theorem normal (ht : down t=0) (hw : down w=0)
    {k : ℕ} {e : B} (he : down e ≠ 0) (hl : l=2^k*e) :
    ∃ c : B, IsUnit c ∧ (C c*raw t l w).Monic ∧
      (C c*raw t l w).natDegree=19 ∧ Perturb down k 19 9 (C c*raw t l w) base := by
  have hq := err_top ht hw
  have hu : down (1+l*(err t w).coeff 19)=1 := by rw [map_add,map_mul,hq,mul_zero,add_zero,map_one]
  obtain ⟨c,hc⟩ := (unitLC (by rw [hu];exact one_ne_zero)).exists_left_inv
  have hc1 : down c=1 := by
    have h := congrArg down hc
    rwa [map_mul,hu,mul_one,map_one] at h
  have hcu := unitLC (by rw [hc1];exact one_ne_zero)
  have hm : (C c*raw t l w).coeff 19 = 1 := by
    rw [coeff_C_mul,raw,coeff_add,coeff_C_mul,base_coeff,hc]
  have hd : (C c*raw t l w).natDegree ≤ 19 := by
    rw [natDegree_C_mul hcu.ne_zero];exact raw_degree _ _ _
  refine ⟨c,hcu,monic_of_natDegree_le_of_coeff_eq_one 19 hd hm,?_,?_⟩
  · exact hd.antisymm (le_natDegree_of_ne_zero (by rw [hm];exact one_ne_zero))
  let E := C e*C c*(err t w-C ((err t w).coeff 19)*base)
  have her : E.map down = X^10 := by
    have h1 : down e=1 := (by decide : ∀ x : K, x ≠ 0 → x = 1) _ he
    rw [show E=C e*C c*(err t w-C ((err t w).coeff 19)*base) by rfl,Polynomial.map_mul,
      Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_mul,map_C,map_C,map_C,h1,hc1,hq,
      map_zero,map_one,zero_mul,sub_zero,one_mul,one_mul,err_reduction ht hw]
  refine ⟨E,?_,by rw [her];exact pow_ne_zero _ X_ne_zero,by rw [her,natDegree_X_pow]⟩
  have heq := congrArg (C : B →+* B[X]) hc
  rw [hl] at heq
  simp only [map_mul,map_add,map_pow,map_one,map_ofNat] at heq
  unfold E raw
  rw [hl,map_mul,map_pow,map_ofNat]
  linear_combination base*heq

end F519Half.CPole
end
end
