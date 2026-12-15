import Conjectures.Goldbach.Anon16Fermat5p13.A087
import Conjectures.Goldbach.Anon16Fermat5p13.A007

/- Adapted from Anon16Fermat5p11.Part093 by bangbangcow. -/
noncomputable section
namespace F513Half.CPole
open Polynomial GoodTwo F513Profile
open LocalTwo (B up down)
open COverlap (unitLC)

def base : B[X] := X^13+5^12

def err (t w : B) : B[X] :=
  5^12*C w*X*(1+C t*X+(C t*X)^2+(C t*X)^3+(C t*X)^4+(C t*X)^5) +
  (5^12*C w*(C t)^6-15625)*X^7*(1+C t*X+(C t*X)^2+(C t*X)^3+(C t*X)^4+(C t*X)^5+(C t*X)^6)

def raw (t l w : B) := base + C l*err t w

variable {t l w : B}

theorem cover (htw : t=l*w) (he : l^2+15625*t^7*l=t+5^12*t^14) :
    (1-C t*X)*raw t l w = X^13+5^12-15625*C l*X^7-(C l)^2*X^14 := by
  have he' := congrArg (C : B →+* B[X]) he
  simp only [map_pow,map_add,map_mul,map_ofNat] at he'
  have ht : C t=C l*C w := by rw [htw,map_mul]
  unfold raw err base
  rw [ht] at he' ⊢
  linear_combination X^14*he'

theorem err_reduction (ht : down t=0) (hw : down w=0) :
    (err t w).map down = (X:K[X])^7 := by
  simp only [err,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_ofNat,map_C,map_X,ht,hw,map_zero,mul_zero,zero_mul,
    zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 5 ≠ 0),zero_pow (by decide : 6 ≠ 0),add_zero,mul_one]
  rw [←map_ofNat (C : K →+* K[X]) 15625,show (15625:K)=1 by decide,map_one]
  have hn : (-1 : K[X]) = 1 := by
    rw [←map_one (C : K →+* K[X]),←map_neg,show (-1:K)=1 by decide]
  rw [zero_sub,hn,one_mul,zero_add]

theorem base_coeff : base.coeff 13 = 1 := by
  rw [base,coeff_add,coeff_X_pow_self,←map_ofNat (C : B →+* B[X]) 5,←map_pow,coeff_C]
  norm_num

theorem raw_degree (t l w : B) : (raw t l w).natDegree ≤ 13 := by
  unfold raw base err
  compute_degree

theorem err_top (ht : down t=0) (hw : down w=0) : down ((err t w).coeff 13)=0 := by
  rw [← coeff_map,err_reduction ht hw,coeff_X_pow];decide

theorem normal (ht : down t=0) (hw : down w=0)
    {k : ℕ} {e : B} (he : down e ≠ 0) (hl : l=2^k*e) :
    ∃ c : B, IsUnit c ∧ (C c*raw t l w).Monic ∧
      (C c*raw t l w).natDegree=13 ∧ Perturb down k 13 6 (C c*raw t l w) base := by
  have hq := err_top ht hw
  have hu : down (1+l*(err t w).coeff 13)=1 := by rw [map_add,map_mul,hq,mul_zero,add_zero,map_one]
  obtain ⟨c,hc⟩ := (unitLC (by rw [hu];exact one_ne_zero)).exists_left_inv
  have hc1 : down c=1 := by
    have h := congrArg down hc
    rwa [map_mul,hu,mul_one,map_one] at h
  have hcu := unitLC (by rw [hc1];exact one_ne_zero)
  have hm : (C c*raw t l w).coeff 13 = 1 := by
    rw [coeff_C_mul,raw,coeff_add,coeff_C_mul,base_coeff,hc]
  have hd : (C c*raw t l w).natDegree ≤ 13 := by
    rw [natDegree_C_mul hcu.ne_zero];exact raw_degree _ _ _
  refine ⟨c,hcu,monic_of_natDegree_le_of_coeff_eq_one 13 hd hm,?_,?_⟩
  · exact hd.antisymm (le_natDegree_of_ne_zero (by rw [hm];exact one_ne_zero))
  let E := C e*C c*(err t w-C ((err t w).coeff 13)*base)
  have her : E.map down = X^7 := by
    have h1 : down e=1 := (by decide : ∀ x : K, x ≠ 0 → x = 1) _ he
    rw [show E=C e*C c*(err t w-C ((err t w).coeff 13)*base) by rfl,Polynomial.map_mul,
      Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_mul,map_C,map_C,map_C,h1,hc1,hq,
      map_zero,map_one,zero_mul,sub_zero,one_mul,one_mul,err_reduction ht hw]
  refine ⟨E,?_,by rw [her];exact pow_ne_zero _ X_ne_zero,by rw [her,natDegree_X_pow]⟩
  have heq := congrArg (C : B →+* B[X]) hc
  rw [hl] at heq
  simp only [map_mul,map_add,map_pow,map_one,map_ofNat] at heq
  unfold E raw
  rw [hl,map_mul,map_pow,map_ofNat]
  linear_combination base*heq

end F513Half.CPole
