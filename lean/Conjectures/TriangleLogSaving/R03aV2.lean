import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals

/- R03a-v2: horizontal edge domination. Compare DLMF 5.4 for the
   Gamma norm formulas, derived here directly via Euler reflection. -/
namespace Edge03
open Complex
open scoped ComplexConjugate
noncomputable section

def axis (s : ℝ) : ℂ := 1/2 + (s:ℂ)*I

theorem half (s : ℝ) : ‖Gamma (axis s)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * s) := by
  have hc : 1 - axis s = conj (axis s) := by
    have h2 : conj (2:ℂ) = 2 := by
      rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]
    simp [axis,h2]
    ring
  have hs : (Real.pi:ℂ)*axis s = ((Real.pi*s:ℝ):ℂ)*I + (Real.pi:ℂ)/2 := by
    unfold axis
    push_cast
    ring
  have e := Gamma_mul_Gamma_one_sub (axis s)
  rw [hc, Gamma_conj, hs, Complex.sin_add_pi_div_two, Complex.cos_mul_I, ← ofReal_cosh] at e
  have q := congrArg norm e
  rw [norm_mul, norm_conj, norm_div, ← sq, norm_real, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (Real.cosh_pos _).le] at q
  exact q


theorem vertical {r : ℝ} (hr : 0 < r) :
    ‖Gamma (1-(r:ℂ)*I)‖^2 = Real.pi * r / Real.sinh (Real.pi * r) := by
  let w := (r:ℂ)*I
  have hw : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') I_ne_zero
  have ew : w+1 = conj (1 - (r:ℂ)*I) := by simp [w,add_comm]
  have ne : ‖w‖ = r := by simp [w,Real.norm_of_nonneg hr.le]
  have q : (Real.pi:ℂ) * w = ((Real.pi*r:ℝ):ℂ)*I := by simp [w,mul_assoc]
  have hs : 0 < Real.sinh (Real.pi*r) := by
    rw [Real.sinh_eq]
    have := Real.exp_lt_exp.mpr (show -(Real.pi*r) < Real.pi*r by
      linarith [mul_pos Real.pi_pos hr])
    linarith
  have e := Gamma_mul_Gamma_one_sub w
  rw [q,sin_mul_I,←ofReal_sinh] at e
  have e' := congrArg norm e
  rw [norm_mul,norm_div,norm_mul,norm_I,mul_one,norm_real,norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,Real.norm_of_nonneg hs.le] at e'
  have f := congrArg norm (Gamma_add_one w hw)
  rw [ew,Gamma_conj,norm_conj,norm_mul,ne] at f
  change ‖Gamma (1-w)‖ = r*‖Gamma w‖ at f
  change ‖Gamma (1-w)‖^2 = _
  rw [sq,f] 
  linear_combination r * e' + (-r * ‖Gamma w‖) * f

def chi (s : ℂ) : ℂ := (Real.pi:ℂ)^(s-1/2)*Gamma ((1-s)/2)/Gamma (s/2)

theorem inv_chi (s : ℂ) : chi (1-s) = (chi s)⁻¹ := by
  unfold chi
  rw [show 1-s-1/2= -(s-1/2) by ring,cpow_neg,sub_sub_cancel]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem conj_chi (s : ℂ) : chi (conj s) = conj (chi s) := by
  have h2 : conj (2:ℂ) = 2 := by
    rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  have ha : (Real.pi:ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  have q := cpow_conj (Real.pi:ℂ) (s-1/2) ha
  rw [conj_ofReal,map_sub,map_div₀,map_one,h2] at q
  unfold chi
  rw [map_div₀,map_mul,←q,←Gamma_conj,←Gamma_conj,map_div₀,map_div₀,map_sub,map_one,h2]

theorem denominator (r : ℝ) :
    (1/4+r^2)* ‖Gamma (-1/2+(r:ℂ)*I)‖^2 = Real.pi / Real.cosh (Real.pi*r) := by
  let w := -1/2+(r:ℂ)*I
  have hw : w ≠ 0 := by
    intro h
    have q := congrArg re h
    norm_num [w] at q
  have hn : ‖w‖^2 = 1/4+r^2 := by
    have q := Complex.sq_norm_sub_sq_re w
    have re' : w.re = -1/2 := by simp [w]
    have im' : w.im = r := by simp [w]
    rw [re',im'] at q
    linarith
  have hz := half r
  rw [show axis r = w+1 by unfold axis w; ring,Gamma_add_one w hw,norm_mul,mul_pow,hn] at hz
  exact hz

theorem stable {r : ℝ} (hr : 0 < r) :
    (r/Real.pi)^3 ≤ ‖chi (-1 + ((2*r:ℝ):ℂ)*I)‖^2 := by
  have hc := Real.cosh_pos (Real.pi*r)
  have hs : 0 < Real.sinh (Real.pi*r) := by
    rw [Real.sinh_eq]
    have := Real.exp_lt_exp.mpr (show -(Real.pi*r) < Real.pi*r by
      linarith [mul_pos Real.pi_pos hr])
    linarith
  have hc' : Real.sinh (Real.pi*r) ≤ Real.cosh (Real.pi*r) := by
    rw [Real.sinh_eq,Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi*r))]
  have eq : (Real.pi ^ ((-3/2):ℝ)) ^ 2 = (Real.pi ^ 3)⁻¹ := by
    rw [←Real.rpow_mul_natCast Real.pi_pos.le,show (-3/2:ℝ)*(↑(2:ℕ))= -(↑(3:ℕ):ℝ) by norm_num,
      Real.rpow_neg Real.pi_pos.le,Real.rpow_natCast]
  have den := denominator r
  have dn : ‖Gamma (-1/2+(r:ℂ)*I)‖^2 = (Real.pi / Real.cosh (Real.pi*r))/(1/4+r^2) :=
    (eq_div_iff (by positivity : (1/4+r^2:ℝ) ≠ 0)).mpr (by rw [mul_comm];exact den)
  unfold chi
  rw [norm_div,norm_mul,norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    show (-1+((2*r:ℝ):ℂ)*I-1/2).re= -3/2 by norm_num,
    show (1-(-1+((2*r:ℝ):ℂ)*I))/2=1-(r:ℂ)*I by push_cast;ring,
    show (-1+((2*r:ℝ):ℂ)*I)/2= -1/2+(r:ℂ)*I by push_cast;ring,
    div_pow,div_pow,mul_pow,eq,vertical hr,dn]
  field_simp
  rw [mul_comm r Real.pi, le_div_iff₀ hs]
  nlinarith only [mul_le_mul_of_nonneg_right hc' (sq_nonneg r),hc]

end
end Edge03

namespace Edge03
open Complex
open scoped ComplexConjugate
noncomputable section

theorem window {t : ℝ} (ht : 1000000 ≤ t) :
    let K := ⌊Real.sqrt ((t+2*Real.sqrt t)/(2*Real.pi))⌋₊
    300 ≤ K ∧ (K:ℝ)^2 ≤ t/Real.pi := by
  intro K
  have hp : 0 < t := by linarith
  have hpi := Real.pi_pos
  have hh : 2*Real.sqrt t ≤ t := by
    nlinarith [Real.sq_sqrt hp.le,sq_nonneg (Real.sqrt t-2)]
  constructor
  · unfold K
    rw [Nat.le_floor_iff (by positivity),Real.le_sqrt (by positivity) (by positivity),
      le_div_iff₀ (by positivity)]
    norm_num
    linarith only [ht,Real.sqrt_nonneg t, Real.pi_lt_four]
  · have b : (K:ℝ) ≤ Real.sqrt ((t+2*Real.sqrt t)/(2*Real.pi)) :=
      Nat.floor_le (by positivity)
    refine (pow_le_pow_left₀ (by positivity) b 2).trans ?_
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    linarith

theorem large {x : ℝ} {K : ℕ} (hK : 300 ≤ K) (hx : 0 < x)
    (hk : (K:ℝ)^2 ≤ x/Real.pi) : 100*(K:ℝ)^2 ≤ ‖chi (-1 + (x:ℂ)*I)‖ := by
  have k : (300:ℝ) ≤ K := by exact_mod_cast hK
  have a := stable (show 0 < x/2 by positivity)
  rw [show 2*(x/2)=x by ring] at a
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have b : (K:ℝ)^2 / 2 ≤ x/2/Real.pi := by rw [div_right_comm x];linarith
  refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) b 3).trans a)
  have s : 80000 ≤ (K:ℝ)^2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right s (show 0 ≤ (K:ℝ)^4 by positivity)]

theorem branch {z : ℂ} {K : ℕ} (hK : 300 ≤ K) (hx : 0 < z.re)
    (hk : (K:ℝ)^2 ≤ z.re/Real.pi) (hz : |z.im| = 3/2) :
    let s := 1/2+I*z
    (z.im = 3/2 ∧ 100*(K:ℝ)^2 ≤ ‖chi s‖) ∨
    (z.im = -(3/2) ∧ 100*(K:ℝ)^2 ≤ ‖(chi s)⁻¹‖) := by
  intro s
  have m := large hK hx hk
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3/2)).mp hz with p|n
  · left
    refine ⟨p,?_⟩
    have hs : s = -1 + (z.re:ℂ)*I := by
      apply Complex.ext <;> simp [s,p]; ring
    rw [hs]
    exact m
  · right
    refine ⟨n,?_⟩
    have hs : 1-s = conj (-1 + (z.re:ℂ)*I) := by
      apply Complex.ext <;> simp [s,n]; ring
    rw [←inv_chi,hs,conj_chi,norm_conj]
    exact m

theorem root {a : ℂ} (h : a ≠ 0) : ∃ u : ℂ, u ≠ 0 ∧ u^2 = a := by
  have eq := cpow_nat_inv_pow a (show (2:ℕ) ≠ 0 by decide)
  refine ⟨_,?_,eq⟩
  intro z
  exact h (by rw [←eq,z];norm_num)

theorem unit_large {K : ℕ} {u : ℂ} (hk : 300 ≤ K) (hu : 100*(K:ℝ)^2 ≤ ‖u^2‖) :
    ‖u‖^2 ≥ 100*(K:ℝ)^2 ∧ 100 ≤ ‖u‖ := by
  rw [norm_pow] at hu
  have hK : (300:ℝ) ≤ K := by exact_mod_cast hk
  exact ⟨hu,by nlinarith [norm_nonneg u]⟩
end
end Edge03

namespace Edge03
open Finset
noncomputable section

def series (a : ℕ → ℂ) (s : ℂ) (K : ℕ) :=
  ∑ n ∈ Icc 1 K, a n * (n:ℂ)^s

theorem slow (a : ℕ → ℂ) {s : ℂ} (hs : s.re = -2)
    (K : ℕ) (hk : 1 ≤ K) (ha : ∀ n ∈ Icc 1 K, ‖a n‖ ≤ 1) :
    ‖series a s K - a 1‖ ≤ 2/3 - 1 / ((K:ℝ)+1/2) := by
  induction K, hk using Nat.le_induction with
  | base => norm_num [series]
  | succ k hk ih =>
      have ih' := ih (fun n hn => ha n (mem_Icc.mpr
        ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans (Nat.le_succ _)⟩))
      have hp : 0 < (k:ℝ) := by exact_mod_cast hk
      have b : ‖a (k+1)*(↑(k+1:ℕ):ℂ)^s‖ ≤ 1 / ((k:ℝ)+1/2) - 1/((k:ℝ)+1+1/2) := by
        rw [norm_mul,Nat.cast_add,Nat.cast_one,←Complex.ofReal_natCast,
          ←Complex.ofReal_one,←Complex.ofReal_add,
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),hs,Real.rpow_neg (by positivity),
          Real.rpow_two]
        have han := ha (k+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
        refine (mul_le_of_le_one_left (by positivity) han).trans ?_
        field_simp
        linarith
      unfold series at ih' ⊢
      rw [sum_Icc_succ_top (by omega : 1 ≤ k+1), add_sub_right_comm, show ((k+1:ℕ):ℝ)=(k:ℝ)+1 by simp]
      refine (norm_add_le _ _).trans ?_
      have b' := add_le_add ih' b
      linarith only [b']

theorem fast (a : ℕ → ℂ) {s : ℂ} (hs : s.re = 1)
    (K : ℕ) (ha : ∀ n ∈ Icc 1 K, ‖a n‖ ≤ 1) :
    ‖series a s K‖ ≤ (K:ℝ)^2 := by
  unfold series
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Icc 1 K, (K:ℝ) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨lo,hi⟩ := mem_Icc.mp hn
      have hn' : 0 < (n:ℝ) := by exact_mod_cast lo
      rw [norm_mul,←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hn',
        hs,Real.rpow_one]
      exact (mul_le_of_le_one_left hn'.le (ha _ hn)).trans (Nat.cast_le.mpr hi)
    _ ≤ _ := by simp [Nat.card_Icc,sq]

theorem finish (S T u a c : ℂ) (ha : ‖a‖ = 1) (hc : ‖c‖ ≤ 1)
    (hs : ‖S-a‖ ≤ 2/3) (ht : ‖T‖*100 ≤ ‖u‖^2) (hu : 100 ≤ ‖u‖) :
    ‖(u*S + T/u + c)/(u*a)-1‖ ≤ 4/5 ∧ ‖u*a‖/5 ≤ ‖u*S + T/u + c‖ := by
  let F := u*S + T/u + c
  let M := u*a
  have hm : ‖M‖ = ‖u‖ := by simp only [M,norm_mul,ha,mul_one]
  have hp : 0 < ‖u‖ := by linarith
  have hm' : 0 < ‖M‖ := hm.symm ▸ hp
  have hq : ‖T/u‖ ≤ ‖u‖ / 100 := by
    rw [norm_div,div_le_iff₀ hp]
    linarith
  have bound : ‖F-M‖ ≤ 4/5 * ‖M‖ := by
    rw [show F-M = (u*(S-a)+T/u)+c by unfold F M;ring,hm]
    refine (norm_add_le _ _).trans (le_trans (add_le_add (norm_add_le _ _) hc) ?_)
    rw [norm_mul]
    linarith only [mul_le_mul_of_nonneg_left hs hp.le,hq,hu]
  change ‖F/M-1‖ ≤ 4/5 ∧ ‖M‖/5 ≤ ‖F‖
  constructor
  · rw [←div_self (norm_pos_iff.mp hm'),←sub_div,norm_div,div_le_iff₀ hm']
    exact bound
  · have hb : ‖M‖ ≤ ‖F-M‖ + ‖F‖ := by
      rw [norm_sub_rev]
      simpa using norm_add_le (M-F) F
    linarith

end
end Edge03

open Edge03

theorem Conjectures.TriangleLogSaving.R03aV2 : (∃ T : ℝ, 10000 ≤ T ∧ ∀ t : ℝ, T ≤ t →
let b := t+2*Real.sqrt t
let K := ⌊Real.sqrt (b/(2*Real.pi))⌋₊
let J := Finset.Icc 1 K
∀ (a : ℕ → ℂ) (z c : ℂ), ‖a 1‖ = 1 → (∀ n ∈ J, ‖a n‖ ≤ 1) →
t ≤ z.re → z.re ≤ b → |z.im| = 3/2 → ‖c‖ ≤ 1 →
let s : ℂ := 1/2+Complex.I*z
let χ := (Real.pi:ℂ)^(s-1/2)*Complex.Gamma ((1-s)/2)/Complex.Gamma (s/2)
(∃ u : ℂ, u ≠ 0 ∧ u^2 = χ) ∧
∀ u : ℂ, u ≠ 0 → u^2 = χ →
let F := u*(∑ n ∈ J, star (a n)*(n:ℂ)^(-1/2+Complex.I*z)) +
  (∑ n ∈ J, a n*(n:ℂ)^(-1/2-Complex.I*z))/u+c
let M := if 0 < z.im then u*star (a 1) else a 1/u
‖F/M-1‖ ≤ 4/5 ∧ ‖M‖/5 ≤ ‖F‖) := by
  refine ⟨1000000, by norm_num, ?_⟩
  intro t ht b K J a z c h1 ha hx _hxb hz hc s χ
  have hk : 300 ≤ K := (window ht).1
  have hk' : 1 ≤ K := by omega
  have hpos : 0 < (K:ℝ) := by exact_mod_cast hk'
  have hh : (K:ℝ)^2 ≤ z.re/Real.pi := (window ht).2.trans
    (div_le_div_of_nonneg_right hx Real.pi_pos.le)
  have cases := branch hk (by linarith : 0 < z.re) hh hz
  change (z.im = 3/2 ∧ 100*(K:ℝ)^2 ≤ ‖χ‖) ∨
    (z.im = -(3/2) ∧ 100*(K:ℝ)^2 ≤ ‖χ⁻¹‖) at cases
  have ne : χ ≠ 0 := by
    intro eq
    rw [eq, inv_zero,norm_zero] at cases
    have : 0 < 100*(K:ℝ)^2 := by positivity
    exact cases.elim (fun p => not_lt_of_ge p.2 this) (fun p => not_lt_of_ge p.2 this)
  refine ⟨root ne, ?_⟩
  intro u _hu hu F M
  let ap := fun n => star (a n)
  let sp := -1/2 + Complex.I*z
  let sm := -1/2 - Complex.I*z
  have ha' (n : ℕ) (hn : n ∈ J) : ‖ap n‖ ≤ 1 := by
    rw [show ap n = star (a n) by rfl,norm_star]
    exact ha _ hn
  have h1' : ‖ap 1‖ = 1 := by rw [show ap 1 = star (a 1) by rfl,norm_star,h1]
  have ht' : 0 ≤ 1 / ((K:ℝ)+1/2) := by positivity
  rcases cases with ⟨p,hp⟩|⟨n,hn⟩
  · have ru := unit_large hk (u:=u) (hu.symm ▸ hp)
    have sp' : sp.re = -2 := by norm_num [sp,p]
    have sm' : sm.re = 1 := by norm_num [sm,p]
    have slow' := (slow ap sp' K hk' ha').trans (sub_le_self _ ht')
    have fast' := fast a sm' K ha
    have bnd : ‖series a sm K‖*100 ≤ ‖u‖^2 := by linarith only [fast',ru.1]
    have eq : M = u * ap 1 := by
      unfold M
      rw [ite_eq_left (by linarith : 0 < z.im)]
    rw [eq]
    exact finish _ _ _ _ _ h1' hc slow' bnd ru.2
  · have ru := unit_large hk (u:=u⁻¹) (by rw [inv_pow,hu];exact hn)
    have sm' : sm.re = -2 := by norm_num [sm,n]
    have sp' : sp.re = 1 := by norm_num [sp,n]
    have slow' := (slow a sm' K hk' ha).trans (sub_le_self _ ht')
    have fast' := fast ap sp' K ha'
    have bnd : ‖series ap sp K‖*100 ≤ ‖u⁻¹‖^2 := by linarith only [fast',ru.1]
    have eq : M = u⁻¹ * a 1 := by
      unfold M
      rw [ite_eq_right (by linarith : ¬0 < z.im),div_eq_mul_inv,mul_comm]
    have f : F = u⁻¹ * series a sm K + series ap sp K / u⁻¹ + c := by
      change u * series ap sp K + series a sm K / u + c = _
      rw [div_eq_mul_inv,div_eq_mul_inv,inv_inv]
      ring
    rw [eq,f]
    exact finish _ _ _ _ _ h1 hc slow' bnd ru.2
