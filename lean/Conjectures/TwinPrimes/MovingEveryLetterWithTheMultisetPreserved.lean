import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma

/- For each multiset, equal degrees of adjacent words and a sorted
cyclic shift give a simultaneous injection by Hall's theorem. At the midpoint
a random ordering gives a reflected binary walk. Ties are bounded by a
two-coordinate count. A short grid and an exponential moment control all
moving windows, even when the alphabet is arbitrarily large. The continuous
limit follows from product bounds for binomial ratios, Wallis' product
and a dominated Riemann sum. -/

noncomputable section
namespace MW
open Finset Filter
open scoped Topology

open Real
def mass (n j : ℕ) : ℝ := ((2*n).choose (n+j) : ℝ)/2^(2*n)

lemma wall (n : ℕ) : Wallis.W n * (2*(n:ℝ)+1) * mass n 0 ^ 2 = 1 := by
  have hf := Nat.add_choose_mul_factorial_mul_factorial n n
  rw [← two_mul] at hf
  have hj : ((2*n).choose n : ℝ) * (n.factorial:ℝ) * (n.factorial:ℝ) =
      ((2*n).factorial:ℝ) := by exact_mod_cast hf
  rw [Wallis.W_eq_factorial_ratio, mass, Nat.add_zero,show 4*n=2*n*2 by omega,pow_mul]
  have hn : 0 < ((2*n).factorial : ℝ) := by positivity
  field_simp
  rw [← hj]
  ring

lemma peak : Tendsto (fun n : ℕ => sqrt (2*n)*mass n 0) atTop (𝓝 (sqrt (2/π))) := by
  have hu : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0:ℝ)<2))
  have hd := (tendsto_const_nhds (x := (1:ℝ))).sub hu.inv_tendsto_atTop
  have ht := hd.div Wallis.tendsto_W_nhds_pi_div_two (by positivity)
  rw [sub_zero,show 1/(π/2) = 2/π by ring] at ht
  refine ht.sqrt.congr' (Eventually.of_forall fun n => ?_)
  have hw : Wallis.W n ≠ 0 := by
    intro he
    have h0 := wall n
    rw [he,zero_mul,zero_mul] at h0
    norm_num at h0
  have hq : 0 ≤ mass n 0 := by unfold mass; positivity
  have he : (1-(2*(n:ℝ)+1)⁻¹) / Wallis.W n = (sqrt (2*n) * mass n 0)^2 := by
    rw [mul_pow, sq_sqrt (by positivity)]
    field_simp
    linarith only [congrArg (fun t : ℝ => t*(2*(n:ℝ))) (wall n)]
  exact (congrArg sqrt he).trans (sqrt_sq (mul_nonneg (sqrt_nonneg _) hq))

def Z (n : ℕ) (t : ℝ) := ((2*n).choose n:ℝ)/((n:ℝ)+1)*(1-t)^(2*n)

lemma catlim (t : ℕ → ℝ) (ht : ∀ i, t i ∈ Set.Ico (1/2 : ℝ) 1) :
    Tendsto (fun n : ℕ => Z n (t n)*sqrt π*(n:ℝ)^(3/2:ℝ)/(2*(1-t n))^(2*n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (tendsto_const_nhds (x := (1:ℝ))).sub h1.inv_tendsto_atTop
  have h3 := (peak.mul_const (sqrt π/sqrt 2)).mul h2
  rw [sub_zero,mul_one,sqrt_div (by norm_num),
    show sqrt 2 / sqrt π * (sqrt π / sqrt 2) = 1 by field_simp] at h3
  refine h3.congr' (Eventually.of_forall fun n => ?_)
  change sqrt (2*n)*mass n 0*(sqrt π/sqrt 2)*(1-((n:ℝ)+1)⁻¹) = _
  have hp : 0 < 1-t n := sub_pos.mpr (ht n).2
  have hn : (n:ℝ)^(3/2:ℝ) = n*sqrt n := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add_of_nonneg (by positivity)
      (by norm_num) (by norm_num),Real.rpow_one,Real.sqrt_eq_rpow]
  dsimp only [Z]
  rw [hn,mass, Nat.add_zero, sqrt_mul (by norm_num),mul_pow]
  field_simp
  ring

end MW

namespace MW
open Finset Filter
open scoped Topology

open Real intervalIntegral
def bell (x : ℝ) := exp (-x^2/2)
def cdf (u : ℝ) := ∫ x in (0:ℝ)..u, bell x
lemma cBell : Continuous bell := by unfold bell; fun_prop
lemma cCDF : Continuous cdf := by
  exact continuous_primitive (fun a b => cBell.intervalIntegrable a b) 0
lemma dBell : AntitoneOn bell (Set.Ici 0) := by
  intro x hx y _ h
  apply exp_le_exp.mpr
  linarith only [pow_le_pow_left₀ (show 0 ≤ x from hx) h 2]

lemma cell {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    (y-x)*bell y ≤ cdf y - cdf x ∧ cdf y - cdf x ≤ (y-x)*bell x := by
  have h0 := cBell.intervalIntegrable x y (μ := MeasureTheory.volume)
  have hj : cdf x + (∫ z in x..y,bell z) = cdf y :=
    integral_add_adjacent_intervals (cBell.intervalIntegrable 0 x) h0
  have h1 := integral_mono_on h (intervalIntegrable_const (c:=bell y)) h0
    (fun z hz => dBell (hx.trans hz.1) (hx.trans h) hz.2)
  have h2 := integral_mono_on h h0 (intervalIntegrable_const (c:=bell x))
    (fun z hz => dBell hx (hx.trans hz.1) hz.1)
  rw [integral_const,smul_eq_mul] at h1 h2
  constructor <;> linarith only [h1,h2,hj]

def stepSum (d : ℕ) (t : ℝ) := t * ∑ j ∈ range d, bell (j*t)
lemma estSum (d : ℕ) {t : ℝ} (h : 0 ≤ t) :
    cdf (d*t) ≤ stepSum d t ∧ stepSum d t ≤ cdf (d*t)+t*(1-bell (d*t)) := by
  induction d with
  | zero => simp [stepSum,cdf,bell]
  | succ n ih =>
    have hh := cell (show 0 ≤ (n:ℝ)*t by positivity)
      (show (n:ℝ)*t ≤ (↑n+1)*t by linarith)
    unfold stepSum at *
    rw [sum_range_succ,Nat.cast_succ]
    constructor <;> linarith only [hh.1,hh.2,ih.1,ih.2]

lemma stepLim {d : ℕ → ℕ} {t : ℕ → ℝ} {x : ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 ≤ t n)
    (hd : Tendsto (fun n => (d n:ℝ)*t n) atTop (𝓝 x)) :
    Tendsto (fun n => stepSum (d n) (t n)) atTop (𝓝 (cdf x)) := by
  have h1 := (cCDF.tendsto x).comp hd
  have h2 := h1.add (ht.mul ((tendsto_const_nhds (x := (1:ℝ))).sub
    ((cBell.tendsto x).comp hd)))
  rw [zero_mul,add_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
    (hp.mono fun n hn => (estSum (d n) hn).1)
    (hp.mono fun n hn => (estSum (d n) hn).2)

end MW

namespace MW
open Finset Filter
open scoped Topology

open Real
lemma rat (n j : ℕ) (h : j ≤ n) :
    mass n (j+1) * ((n:ℝ)+j+1) = mass n j * ((n:ℝ)-j) := by
  have hq := Nat.choose_succ_right_eq (2*n) (n+j)
  rw [show 2*n-(n+j)=n-j by omega] at hq
  have ht := congrArg (fun n : ℕ => (n:ℝ)) hq
  push_cast [Nat.cast_sub h] at ht
  unfold mass
  rw [← Nat.add_assoc]
  simpa only [div_mul_eq_mul_div] using congrArg (fun x : ℝ => x/2^(2*n)) ht

lemma ratio_lower (n j : ℕ) {m : ℝ} (hm : 0 < m) (hu : m ≤ (n:ℝ)-j) :
    exp (-((2:ℝ)*j+1)/m) * ((n:ℝ)+j+1) ≤ (n:ℝ)-j := by
  have hn : 0 < (n:ℝ)-j := hm.trans_le hu
  have ht := add_one_le_exp (((2:ℝ)*j+1)/m)
  have hf := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2*j+1 by positivity) hm hu
  rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_right (show (2*(j:ℝ)+1)/((n:ℝ)-j)+1 ≤
    exp ((2*j+1)/m) by linarith only [ht,hf]) hn.le,div_mul_cancel₀ (2*(j:ℝ)+1) hn.ne']

lemma ratio_upper (n j : ℕ) {m : ℝ} (hu : (n:ℝ)+j+1 ≤ m) :
    (n:ℝ)-j ≤ exp (-((2:ℝ)*j+1)/m) * ((n:ℝ)+j+1) := by
  have hn : 0 < (n:ℝ)+j+1 := by positivity
  have ht := add_one_le_exp (-((2:ℝ)*j+1)/m)
  have hf := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2*j+1 by positivity) hn hu
  rw [neg_div] at ht ⊢
  linarith only [mul_le_mul_of_nonneg_right (show -((2*(j:ℝ)+1)/((n:ℝ)+j+1))+1 ≤
    exp (-((2*j+1)/m)) by linarith only [ht,hf]) hn.le,div_mul_cancel₀ (2*(j:ℝ)+1) hn.ne']

def approx (n j : ℕ) (m : ℝ) := mass n 0 * exp (-(j:ℝ)^2/m)
lemma stepApprox (n j : ℕ) (m : ℝ) :
    approx n (j+1) m = approx n j m * exp (-(2*(j:ℝ)+1)/m) := by
  unfold approx
  rw [mul_assoc,← exp_add, Nat.cast_add, Nat.cast_one]
  ring_nf

lemma brackets (n j : ℕ) {u v : ℝ} (hu : 0 < u) (hl : u ≤ (n:ℝ)-j)
    (hv : (n:ℝ)+j ≤ v) :
    approx n j u ≤ mass n j ∧ mass n j ≤ approx n j v := by
  induction j with
  | zero => simp [approx]
  | succ j ih =>
    rw [Nat.cast_succ] at hl hv
    specialize ih (by linarith) (by linarith)
    have hr := rat n j (by exact_mod_cast (show (j:ℝ) ≤ n by linarith))
    have hm : 0 ≤ mass n j := by unfold mass; positivity
    have hd : 0 < (n:ℝ)+j+1 := by positivity
    rw [stepApprox,stepApprox]
    constructor
    · apply le_of_mul_le_mul_right _ hd
      rw [hr, mul_assoc]
      exact mul_le_mul ih.1 (ratio_lower n j hu (by linarith)) (by positivity) hm
    · apply le_of_mul_le_mul_right _ hd
      rw [hr, mul_assoc (approx n j v)]
      exact mul_le_mul ih.2 (ratio_upper n j (m:=v) (by linarith)) (by linarith)
        (hm.trans ih.2)

end MW

namespace MW
open Finset Filter
open scoped Topology

open Real
def mesh (n : ℝ) := 2 / sqrt (2*n)
def rate (d : ℕ → ℕ) (x : ℝ) := Tendsto (fun n => (d n:ℝ)*mesh n) atTop (𝓝 x)
def scale (m : ℕ → ℝ) := Tendsto (fun n => m n/(n:ℝ)) atTop (𝓝 1)
variable {d : ℕ → ℕ} {m : ℕ → ℝ} {x : ℝ}

lemma mesh_small : Tendsto (fun n : ℕ => mesh n) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
      (show (0:ℝ) < 2 by norm_num)))

lemma rate.succ (hd : rate d x) : rate (fun n => d n+1) x := by
  unfold rate at *
  simpa only [Nat.cast_succ,add_mul,one_mul,add_zero] using hd.add mesh_small

lemma rate.small (hd : rate d x) : Tendsto (fun n => (d n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  unfold rate at hd
  have ht := (hd.mul mesh_small).div_const 2
  rw [mul_zero,zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold mesh
  have hp : 0 < (n:ℝ) := by positivity
  field_simp
  rw [sq_sqrt (by positivity)]
  ring

lemma rate.lower (hd : rate d x) : scale (fun n => (n:ℝ)-d n) := by
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub hd.small
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [sub_div, div_self (by positivity)]

lemma rate.upper (hd : rate d x) : scale (fun n => (n:ℝ)+d n) := by
  have hh := (tendsto_const_nhds (x := (1:ℝ))).add hd.small
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [add_div,div_self (by positivity)]

lemma scale.pos (hm : scale m) : ∀ᶠ n in atTop, 0 < m n := by
  unfold scale at hm
  filter_upwards [hm.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0:ℕ)] with n h hn
  have hv : 0 < (m n)/(n:ℝ) := h
  exact pos_of_mul_pos_left (show 0 < m n * (n:ℝ)⁻¹ by simpa [div_eq_mul_inv] using hv)
    (by positivity)

lemma scale.change (hm : scale m) :
    Tendsto (fun n => sqrt (2*m n)/sqrt (2*n)) atTop (𝓝 1) := by
  have hp := hm.pos
  unfold scale at hm
  have ht := hm.sqrt
  rw [sqrt_one] at ht
  refine ht.congr' ?_
  filter_upwards [hp] with n hn
  rw [← sqrt_div (by positivity)]
  congr 1
  field_simp

lemma scale.mesh_lim (hm : scale m) :
    Tendsto (fun n => mesh (m n)) atTop (𝓝 0) := by
  have hh := mesh_small.div hm.change one_ne_zero
  rw [zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hm.pos] with n hn hp
  dsimp [mesh]
  field_simp

lemma scale.mesh_rate (hm : scale m) (hd : rate d x) :
    Tendsto (fun n => (d n:ℝ)*mesh (m n)) atTop (𝓝 x) := by
  unfold rate at hd
  have hh := hd.div hm.change one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hm.pos] with n hn hp
  dsimp [mesh]
  field_simp

lemma approx_bell (n j : ℕ) {m : ℝ} (hm : 0 < m) :
    approx n j m = mass n 0 * bell (j*mesh m) := by
  unfold approx bell mesh
  congr 2
  field_simp
  rw [sq_sqrt (by positivity)]
  ring

lemma scale.riemann (hm : scale m) (hd : rate d x) :
    Tendsto (fun n => 2 * ∑ j ∈ range (d n), approx n j (m n)) atTop
      (𝓝 (sqrt (2/π) * cdf x)) := by
  have hu := stepLim hm.mesh_lim (Eventually.of_forall (fun n => by unfold mesh; positivity))
    (hm.mesh_rate hd)
  have ht := (peak.mul hm.change).mul hu
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hm.pos] with n hn hp
  dsimp only [stepSum]
  simp_rw [approx_bell n _ hp]
  rw [← mul_sum]
  unfold mesh
  field_simp

lemma scale.local_mass (hm : scale m) (hd : rate d x) :
    Tendsto (fun n => (2*(d n:ℝ)) * approx n (d n) (m n)) atTop
      (𝓝 (sqrt (2/π) * (x*bell x))) := by
  have hu := (cBell.tendsto x).comp (hm.mesh_rate hd)
  unfold rate at hd
  refine (peak.mul (hd.mul hu)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hm.pos] with n hn hp
  dsimp only [Function.comp_apply]
  rw [approx_bell n _ hp]
  unfold mesh
  field_simp

end MW

namespace MW
open Finset Filter
open scoped Topology

open Real
def F (x : ℝ) := sqrt (2/π) * (cdf x - x*bell x)
lemma Fcont : Continuous F :=
  continuous_const.mul (cCDF.sub (continuous_id'.mul cBell))
lemma Fzero : F 0 = 0 := by simp [F,cdf]
variable {d : ℕ → ℕ} {x : ℝ}
lemma sumL (hd : rate d x) :
    Tendsto (fun n => 2 * ∑ j ∈ range (d n), mass n j) atTop (𝓝 (sqrt (2/π) * cdf x)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hd.lower.riemann hd) (hd.upper.riemann hd) ?_ ?_
  · filter_upwards [hd.lower.pos] with n hn
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro j hj
    have hj' : (j:ℝ) ≤ d n := by exact_mod_cast (mem_range.mp hj).le
    exact (brackets n j (v:=(n:ℝ)+d n) hn (by linarith) (by linarith)).1
  · filter_upwards [hd.lower.pos] with n hn
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro j hj
    have hj' : (j:ℝ) ≤ d n := by exact_mod_cast (mem_range.mp hj).le
    exact (brackets n j (v:=(n:ℝ)+d n) hn (by linarith) (by linarith)).2

lemma localL (hd : rate d x) :
    Tendsto (fun n => 2*(d n:ℝ)*mass n (d n)) atTop (𝓝 (sqrt (2/π) * (x*bell x))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hd.lower.local_mass hd) (hd.upper.local_mass hd) ?_ ?_
  · filter_upwards [hd.lower.pos] with n hn
    exact mul_le_mul_of_nonneg_left (brackets n (d n) (v:=(n:ℝ)+d n) hn le_rfl le_rfl).1
      (by positivity)
  · filter_upwards [hd.lower.pos] with n hn
    exact mul_le_mul_of_nonneg_left (brackets n (d n) (v:=(n:ℝ)+d n) hn le_rfl le_rfl).2
      (by positivity)

lemma smallL (d : ℕ → ℕ) : Tendsto (fun n => mass n (d n)) atTop (𝓝 0) := by
  have hh := (peak.mul mesh_small).div_const 2
  rw [mul_zero,zero_div] at hh
  have ht : Tendsto (fun n => mass n 0) atTop (𝓝 0) := by
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    unfold mesh
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => by unfold mass; positivity) (fun n => ?_)
  unfold mass
  rw [Nat.add_zero]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_centralBinom _ _) (by positivity)

def walkP (n d : ℕ) :=
  2 * (∑ j ∈ range (d+1), mass n j) - mass n 0 - (2*(d:ℝ)+1)*mass n (d+1)
lemma walkLimit (hd : rate d x) :
    Tendsto (fun n => walkP n (d n)) atTop (𝓝 (F x)) := by
  have hu := ((sumL hd.succ).sub (smallL (fun _ => 0))).sub
    ((localL hd.succ).sub (smallL (fun n => d n+1)))
  rw [sub_zero,sub_zero,← mul_sub] at hu
  refine hu.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [walkP]
  rw [Nat.cast_add,Nat.cast_one]
  ring

end MW

namespace MW
open Finset

open scoped Classical
abbrev Path (k : ℕ) := Fin k → Bool
variable {k l r : ℕ}
def occ (w : Path k) (u : ℕ) : ℕ :=
  ∑ i : Fin k, if (i.val < u ↔ w i = true) then 1 else 0
def stays (l : ℕ) (w : Path k) := ∀ u ≤ k, occ w u ≤ l
def walks (k l : ℕ) : Finset (Path k) := univ.filter (stays l)
def slice (k l r : ℕ) : ℕ := ((walks k l).filter (fun w => occ w k = r)).card
def headB (v : Bool) (w : Path k) : Path (k+1) := Fin.cons v w

lemma dual (w : Path k) : occ w 0 + occ w k = k := by
  unfold occ
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i : Fin k, 1 := by
      refine sum_congr rfl fun i _ => ?_
      cases w i <;> simp [i.isLt]
    _ = k := by simp
lemma range_occ (w : Path k) (u : ℕ) : occ w u ≤ k := by
  calc
    _ ≤ ∑ _i : Fin k, 1 := by
      unfold occ
      exact sum_le_sum fun _ _ => by split <;> decide
    _ = k := by simp
lemma prepend (b : Bool) (w : Path k) (u : ℕ) :
    occ (headB b w) (u+1) = b.toNat + occ w u := by
  unfold occ headB
  rw [Fin.sum_univ_succ]
  cases b <;> simp [Fin.cons_zero,Fin.cons_succ, Bool.toNat]
lemma headRule (b : Bool) (w : Path k) :
    stays l (headB b w) ↔ occ (headB b w) 0 ≤ l ∧ ∀ u ≤ k, b.toNat+occ w u ≤ l := by
  constructor
  · intro h
    exact ⟨h _ (by omega),fun u hu => by rw [← prepend];exact h _ (by omega)⟩
  · rintro ⟨hh,ht⟩ (_|u) hu
    · exact hh
    rw [prepend]
    exact ht u (by omega)

lemma recurrence (hk : k ≤ l+r+1) :
    slice (k+1) (l+1) (r+1) = slice k l r + slice k (l+1) (r+1) := by
  have eqt (w : Path k) :
      (stays (l+1) (headB true w) ∧ occ (headB true w) (k+1) = r+1) ↔
      (stays l w ∧ occ w k = r) := by
    have hv := dual (headB true w)
    rw [prepend] at hv
    rw [headRule,prepend]
    simp only [Bool.toNat_true]
    simp only [Bool.toNat_true] at hv
    constructor
    · rintro ⟨⟨_,h⟩,he⟩
      exact ⟨fun u hu => by have := h u hu; omega,by omega⟩
    · rintro ⟨h,he⟩
      exact ⟨⟨by omega,fun u hu => by have := h u hu; omega⟩,by omega⟩
  have eqf (w : Path k) :
      (stays (l+1) (headB false w) ∧ occ (headB false w) (k+1) = r+1) ↔
      (stays (l+1) w ∧ occ w k = r+1) := by
    have hv := dual (headB false w)
    rw [prepend] at hv
    rw [headRule,prepend]
    simp only [Bool.toNat_false,zero_add] at hv ⊢
    constructor
    · exact fun h => ⟨h.1.2,h.2⟩
    · exact fun h => ⟨⟨by have := h.2;omega,h.1⟩,h.2⟩
  unfold headB at eqt eqf
  unfold slice walks
  simp only [filter_filter,card_eq_sum_ones,sum_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp,
    Fintype.sum_prod_type,Fintype.sum_bool]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro w _
    simp only [Fin.consEquiv_apply,eqt]
  · apply sum_congr rfl
    intro w _
    simp only [Fin.consEquiv_apply,eqf]

end MW

namespace MW
open Finset

open scoped Classical
variable {k l r : ℕ}
lemma slice0 (hk : k ≤ l) : slice k l 0 = 1 := by
  have ht : ((walks k l).filter (fun w => occ w k = 0)) = {fun _ => false} := by
    ext w
    simp only [walks,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨_,he⟩
      funext i
      cases hv : w i with
      | false => rfl
      | true =>
        unfold occ at he
        have ha := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp he i (mem_univ _)
        simp [hv,i.isLt] at ha
    · rintro rfl
      refine ⟨fun u _ => (range_occ _ _).trans hk,?_⟩
      unfold occ
      exact sum_eq_zero fun i _ => by simp [i.isLt]
  unfold slice
  rw [ht,card_singleton]

lemma number (hk : k ≤ l+r+1) (hr : r ≤ l) :
    slice k l r + Nat.choose k (l+1) = Nat.choose k r := by
  induction k generalizing l r with
  | zero =>
    cases r with
    | zero => simp [slice0]
    | succ r =>
      have he : slice 0 l (r+1) = 0 := by
        refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun w _ h => ?_)
        have := range_occ w 0
        omega
      rw [he,Nat.choose_eq_zero_of_lt (by omega),Nat.choose_eq_zero_of_lt (by omega)]
  | succ k ih =>
    by_cases hh : k+1=l+r+1
    · have he : slice (k+1) l r = 0 := by
        refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun w hw hw' => ?_)
        have hp := (mem_filter.mp hw).2 0 (Nat.zero_le _)
        have := dual w
        omega
      rw [he,zero_add]
      exact Nat.choose_symm_of_eq_add (by omega)
    cases r with
    | zero => rw [slice0 (by omega),Nat.choose_eq_zero_of_lt (by omega),add_zero];rfl
    | succ r =>
      cases l with
      | zero => omega
      | succ l =>
        rw [recurrence (by omega),Nat.choose_succ_succ,Nat.choose_succ_succ]
        have h0 := ih (l:=l) (r:=r) (by omega) (by omega)
        have h1 := ih (l:=l+1) (r:=r+1) (by omega) hr
        rw [add_add_add_comm, h0, h1]

lemma walk_card (k l : ℕ) :
    (walks k l).card = ∑ r ∈ Ico (k-l) (l+1), slice k l r := by
  unfold slice
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
  intro w hw
  have h := (mem_filter.mp hw).2
  have h0 := h 0 (Nat.zero_le _)
  have h1 := h k le_rfl
  have := dual w
  exact mem_Ico.mpr ⟨by omega,by omega⟩

end MW

namespace MW
open Finset Filter
open scoped Topology

def walk (k l : ℕ) := ((walks k l).card:ℝ)/2^k
lemma firstHalf (n d : ℕ) (hd : d ≤ n) :
    (∑ r ∈ range d, ((2*n).choose (n-d+r) : ℝ)/2^(2*n)) =
      ∑ r ∈ range d, mass n (r+1) := by
  refine sum_bij' (fun r _ => d-1-r) (fun r _ => d-1-r) ?_ ?_ ?_ ?_ ?_
  · intro r hr; simp only [mem_range] at hr ⊢; omega
  · intro r hr; simp only [mem_range] at hr ⊢; omega
  · intro r hr; rw [mem_range] at hr; omega
  · intro r hr; rw [mem_range] at hr; omega
  intro r hr
  rw [mem_range] at hr
  unfold mass
  rw [Nat.choose_symm_of_eq_add (show 2*n = n-d+r + (n+(d-1-r+1)) by omega)]

lemma evenWalk (n d : ℕ) (hd : d ≤ n) : walk (2*n) (n+d) = walkP n d := by
  unfold walk
  rw [walk_card, Nat.cast_sum, Finset.sum_div]
  have h0 : (2*n)-(n+d)=n-d := by omega
  rw [h0]
  calc
    _ = ∑ r ∈ Ico (n-d) (n+d+1),
        (((2*n).choose r:ℝ)/2^(2*n) - mass n (d+1)) := by
      refine sum_congr rfl fun r hr => ?_
      have hh := mem_Ico.mp hr
      have ht := number (k:=2*n) (l:=n+d) (r:=r) (by omega) (by omega)
      have he : (slice (2*n) (n+d) r:ℝ) + ((2*n).choose (n+d+1):ℝ) =
          ((2*n).choose r:ℝ) := by exact_mod_cast ht
      rw [← he,add_div,mass,← Nat.add_assoc]
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Ico,
        sum_Ico_eq_sum_range, show n+d+1-(n-d)=d+(d+1) by omega,
        sum_range_add, firstHalf n d hd]
      have hh : (∑ r ∈ range (d+1), ((2*n).choose (n-d+(d+r)):ℝ)/2^(2*n)) =
          ∑ r ∈ range (d+1),mass n r := by
        refine sum_congr rfl fun r _ => ?_
        rw [show n-d+(d+r)=n+r by omega];rfl
      rw [hh,walkP,sum_range_succ']
      push_cast
      ring

lemma walk_count (n : ℕ) : (walks (2*n) n).card * (n+1) = (2*n).choose n := by
  rw [walk_card,show 2*n-n=n by omega,show Finset.Ico n (n+1) = {n} by ext i; simp,sum_singleton]
  have h0 := number (k:=2*n) (l:=n) (r:=n) (by omega) le_rfl
  have h1 := Nat.choose_succ_right_eq (2*n) n
  rw [show 2*n-n=n by omega] at h1
  nlinarith

end MW

namespace MW
open Finset Filter
open scoped Topology

open Real
open scoped Classical
lemma step_prob (k l : ℕ) :
    walk (k+1) l ≤ walk k l ∧ walk k l ≤ walk (k+1) (l+1) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => Bool)
  let s := (univ : Finset Bool) ×ˢ walks k l
  have h : ((s.map e.toEmbedding).card : ℝ) = 2*((walks k l).card:ℝ) := by
    simp [s]
  have hl : walks (k+1) l ⊆ s.map e.toEmbedding := by
    intro f hf
    obtain ⟨⟨b,w⟩,rfl⟩ := e.surjective f
    have ht := (headRule b w).mp (mem_filter.mp hf).2
    refine mem_map.mpr ⟨(b,w),mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,rfl⟩
    intro u hu
    exact (Nat.le_add_left _ _).trans (ht.2 u hu)
  have hu : s.map e.toEmbedding ⊆ walks (k+1) (l+1) := by
    intro f hf
    obtain ⟨⟨b,w⟩,hw,rfl⟩ := mem_map.mp hf
    have h0 : stays l w := (mem_filter.mp (mem_product.mp hw).2).2
    refine mem_filter.mpr ⟨mem_univ _,(headRule b w).mpr ⟨?_,?_⟩⟩
    · have h1 := dual (headB b w)
      rw [prepend] at h1
      have h2 := dual w
      have h3 := h0 0 (Nat.zero_le _)
      omega
    · intro u hu
      have h1 : b.toNat ≤ 1 := by cases b <;> decide
      have h2 := h0 u hu
      omega
  have h1 : ((walks (k+1) l).card : ℝ) ≤ (s.map e.toEmbedding).card :=
    by exact_mod_cast card_le_card hl
  have h2 : ((s.map e.toEmbedding).card : ℝ) ≤ (walks (k+1) (l+1)).card :=
    by exact_mod_cast card_le_card hu
  rw [h] at h1 h2
  unfold walk
  rw [pow_succ]
  constructor <;> field_simp <;> linarith

lemma half_top : Tendsto (fun n : ℕ => n/2) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (2*b)] with n hn
  omega
def depth (x : ℝ) (n : ℕ) := ⌊x*sqrt (2*n)/2⌋₊
def threshold (x : ℝ) (k : ℕ) := k/2 + depth x (k/2)
lemma dRate {x : ℝ} (hx : 0 ≤ x) : rate (depth x) x := by
  have hh := (tendsto_const_nhds (x:=x)).sub mesh_small
  rw [sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : 0 < sqrt (2*n) := by positivity
    change x - 2/sqrt (2*n) ≤ (depth x n:ℝ)*(2/sqrt (2*n))
    field_simp
    unfold depth
    linarith only [Nat.lt_floor_add_one (x*sqrt (2*n)/2)]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change (depth x n:ℝ)*(2/sqrt (2*n)) ≤ x
    field_simp
    unfold depth
    linarith only [Nat.floor_le (show 0 ≤ x*sqrt (2*n)/2 by positivity)]

lemma trackLim {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun k => walk (2*(k/2)) (threshold x k)) atTop (𝓝 (F x)) := by
  have hh := dRate hx
  have hu : Tendsto (fun n => walk (2*n) (n+depth x n)) atTop (𝓝 (F x)) := by
    refine (walkLimit hh).congr' ?_
    filter_upwards [hh.lower.pos] with n hn
    have hd : depth x n ≤ n := by
      exact_mod_cast (show (depth x n:ℝ) ≤ n from (sub_pos.mp hn).le)
    exact (evenWalk n (depth x n) hd).symm
  exact hu.comp half_top

lemma track {x : ℝ} (k : ℕ) :
    walk k (threshold x k) ≤ walk (2*(k/2)) (threshold x k) ∧
    walk (2*(k/2)) (threshold x k) ≤ walk k (threshold x k+1) := by
  rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with h|h
  · rw [← h]
    refine ⟨le_rfl,div_le_div_of_nonneg_right ?_ (by positivity)⟩
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,fun u hu => ((mem_filter.mp hw).2 _ hu).trans (by omega)⟩
  · have hh := step_prob (2*(k/2)) (threshold x k)
    rwa [← h] at hh

end MW

namespace MW
open Finset

open scoped Classical
abbrev Word (k : ℕ) := Fin k → ℕ
variable {k J a u l m : ℕ}
def words (k J : ℕ) : Finset (Word k) := Fintype.piFinset fun _ : Fin k => range J
lemma inWords {w : Word k} : w ∈ words k J ↔ ∀ i, w i < J := by simp [words]
lemma size (k J : ℕ) : (words k J).card = J^k := by simp [words]
def count (w : Word k) (u a : ℕ) :=
  (univ.filter fun i => u ≤ w i ∧ w i < u+a).card
lemma bySum (w : Word k) (u a : ℕ) :
    count w u a = ∑ i, if u ≤ w i ∧ w i < u+a then 1 else 0 := by
  simp only [count,sum_boole,Nat.cast_id]
def good (J a l : ℕ) (w : Word k) := ∀ u, u+a ≤ J → count w u a ≤ l
def events (k J a l : ℕ) := (words k J).filter (good J a l)
lemma memE {w : Word k} : w ∈ events k J a l ↔ (∀ i, w i < J) ∧ good J a l w :=
  by rw [events,mem_filter,inWords]
lemma intervals (w : Word k) (u a m : ℕ) :
    count w u (a+m) = count w u a + count w (u+a) m := by
  simp only [bySum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> omega
lemma inside (w : Word k) {u v a b : ℕ} (h : u ≤ v) (ht : v+b ≤ u+a) :
    count w v b ≤ count w u a := by
  apply card_le_card
  intro i hi
  simp only [mem_filter,mem_univ,true_and] at hi ⊢
  omega
lemma total {w : Word k} (hw : ∀ i, w i < J) : count w 0 J = k := by
  simp [count,hw]
lemma avoids {w : Word k} (h : w ∈ events k (a+m) a l) (h0 : m ≤ a) (hk : k=2*l) :
    ∀ i, w i < m ∨ a ≤ w i := by
  obtain ⟨hw,hg⟩ := memE.mp h
  have h1 := hg 0 (by omega)
  have h2 := hg m (by omega)
  have h3 := total hw
  rw [show a+m=m+a by omega, intervals, zero_add] at h3
  have h4 := intervals w 0 m (a-m)
  rw [show m+(a-m)=a by omega,zero_add] at h4
  have he : count w m (a-m) = 0 := by omega
  have ht := card_eq_zero.mp he
  intro i
  by_contra hne
  have hn : i ∈ univ.filter (fun j => m ≤ w j ∧ w j < m+(a-m)) :=
    mem_filter.mpr ⟨mem_univ _,by omega⟩
  rw [ht] at hn
  exact notMem_empty _ hn

end MW

namespace MW
open Finset

open scoped Classical
variable {k a m l : ℕ} {v : Word k}
def code (a : ℕ) (v : Word k) (b : Path k) : Word k :=
  fun i => if b ((Tuple.sort v).symm i) then a+v i else v i

lemma decode (ha : m ≤ a) {v v' : Word k} (hv : v ∈ words k m)
    (hv' : v' ∈ words k m) {b b' : Path k} (he : code a v b = code a v' b') :
    v = v' ∧ b=b' := by
  have hh : v = v' := by
    funext i
    have ht := congrFun he i
    have h1 := inWords.mp hv i
    have h2 := inWords.mp hv' i
    unfold code at ht
    split_ifs at ht <;> omega
  subst v'
  refine ⟨rfl,?_⟩
  funext i
  have ht := congrFun he (Tuple.sort v i)
  have h1 := inWords.mp hv (Tuple.sort v i)
  simp only [code,Equiv.symm_apply_apply] at ht
  cases hb : b i <;> cases hb' : b' i <;> simp [hb,hb'] at ht ⊢ <;> omega

lemma encode {w : Word k} (hw : w ∈ words k (a+m))
    (hg : ∀ i, w i < m ∨ a ≤ w i) :
    ∃ v ∈ words k m, ∃ b, code a v b = w := by
  let v := fun i => if a ≤ w i then w i - a else w i
  have hv : v ∈ words k m := by
    refine inWords.mpr fun i => ?_
    have h1 := inWords.mp hw i
    have h2 := hg i
    unfold v
    split <;> omega
  refine ⟨v,hv,(fun i => decide (a ≤ w (Tuple.sort v i))),?_⟩
  funext i
  simp only [code,Equiv.apply_symm_apply,decide_eq_true_eq]
  dsimp only [v]
  split_ifs <;> omega

lemma code_word (hv : v ∈ words k m) (b : Path k) :
    code a v b ∈ words k (a+m) := by
  refine inWords.mpr fun i => ?_
  have h1 := inWords.mp hv i
  unfold code
  split <;> omega

lemma code_occ (ha : m ≤ a) (hv : v ∈ words k m) {u r : ℕ} (hu : u ≤ m)
    (he : ∀ i, v (Tuple.sort v i) < u ↔ i.val < r) (b : Path k) :
    count (code a v b) u a = occ b r := by
  rw [bySum,← Equiv.sum_comp (Tuple.sort v)]
  refine sum_congr rfl fun i _ => ?_
  have h1 := inWords.mp hv (Tuple.sort v i)
  have h2 := he i
  simp only [code, Equiv.symm_apply_apply]
  by_cases hi : i.val < r
  · have h3 := h2.mpr hi
    cases b i <;> simp [hi] <;> omega
  · have h3 := mt h2.mp hi
    cases b i <;> simp [hi] <;> omega

lemma cutExists (v : Word k) (u : ℕ) :
    ∃ r ≤ k, ∀ i, v (Tuple.sort v i) < u ↔ i.val < r := by
  let S := univ.filter fun i => u ≤ v (Tuple.sort v i)
  by_cases hs : S.Nonempty
  · let j := S.min' hs
    have hj : u ≤ v (Tuple.sort v j) := (mem_filter.mp (S.min'_mem hs)).2
    refine ⟨j.val,j.isLt.le,fun i => ?_⟩
    constructor
    · intro h
      by_contra hn
      have h1 : j ≤ i := Fin.le_def.mpr (by omega)
      exact h.not_ge (hj.trans (Tuple.monotone_sort v h1))
    · intro h
      by_contra hn
      have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _, le_of_not_gt hn⟩
      exact (not_le_of_gt (show i < j from h)) (S.min'_le _ hi)
  · refine ⟨k,le_rfl,fun i => ⟨fun _ => i.isLt,fun _ => ?_⟩⟩
    exact lt_of_not_ge (fun hh => hs ⟨i,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)

lemma walk_good (ha : m ≤ a) (hv : v ∈ words k m) {b : Path k} (hb : b ∈ walks k l) :
    code a v b ∈ events k (a+m) a l := by
  refine mem_filter.mpr ⟨code_word hv b,fun u hu => ?_⟩
  obtain ⟨r,hr,hh⟩ := cutExists v u
  rw [code_occ ha hv (by omega) hh]
  exact (mem_filter.mp hb).2 r hr

lemma good_walk (ha : m ≤ a) (hv : v ∈ words k m) (hi : Function.Injective v)
    {b : Path k} (hb : code a v b ∈ events k (a+m) a l) : b ∈ walks k l := by
  have hm : StrictMono (v ∘ Tuple.sort v) :=
    (Tuple.monotone_sort v).strictMono_of_injective (hi.comp (Tuple.sort v).injective)
  refine mem_filter.mpr ⟨mem_univ _,fun r hr => ?_⟩
  have hu : ∃ u ≤ m, ∀ i, v (Tuple.sort v i) < u ↔ i.val < r := by
    rcases hr.eq_or_lt with h|h
    · subst r
      exact ⟨m,le_rfl,fun i => iff_of_true (inWords.mp hv _) i.isLt⟩
    · let j : Fin k := ⟨r,h⟩
      exact ⟨_,(inWords.mp hv (Tuple.sort v j)).le,fun i => hm.lt_iff_lt⟩
  obtain ⟨u,hu,he⟩ := hu
  rw [← code_occ ha hv hu he]
  exact (mem_filter.mp hb).2 u (by omega)

end MW

namespace MW
open Finset

open scoped Classical
variable {k m : ℕ}
def repeated (k m : ℕ) := (words k m).filter (fun v => ¬ Function.Injective v)

lemma tie_cost (k m : ℕ) : (repeated k m).card*m ≤ k^2*m^k := by
  by_cases hk : k = 0
  · subst k
    simp [repeated, show ∀ w : Word 0, Function.Injective w from fun _ => Function.injective_of_subsingleton _]
  let _ : NeZero k := ⟨hk⟩
  have hp : ∀ w : Word k, ∃ i j : Fin k, i ≠ j ∧ w i = w j ∨ Function.Injective w := by
    intro w
    by_cases ht : Function.Injective w
    · exact ⟨Classical.arbitrary _,Classical.arbitrary _,Or.inr ht⟩
    · unfold Function.Injective at ht
      push Not at ht
      obtain ⟨i,j,hi,hj⟩ := ht
      exact ⟨i,j,Or.inl ⟨hj,hi⟩⟩
  choose i j h using hp
  let enc := fun q : Word k × ℕ =>
    ((i q.1,j q.1),Function.update q.1 (j q.1) q.2)
  have hh {w : Word k} (hw : w ∈ repeated k m) :
      i w ≠ j w ∧ w (i w) = w (j w) :=
    (h w).resolve_right (mem_filter.mp hw).2
  have maps : Set.MapsTo enc (↑(repeated k m ×ˢ range m))
      (↑((univ : Finset (Fin k × Fin k)) ×ˢ words k m)) := by
    rintro ⟨w,b⟩ hwb
    obtain ⟨hw,hb⟩ := mem_product.mp hwb
    refine mem_product.mpr ⟨mem_univ _,inWords.mpr fun t => ?_⟩
    have ht := inWords.mp (mem_filter.mp hw).1 t
    simp only [enc,Function.update_apply]
    split
    · exact mem_range.mp hb
    · exact ht
  have inj : Set.InjOn enc (↑(repeated k m ×ˢ range m)) := by
    rintro ⟨w,b⟩ hw ⟨v,c⟩ hv he
    have h1 := hh (mem_product.mp hw).1
    have h2 := hh (mem_product.mp hv).1
    dsimp only at h1 h2
    simp only [enc, Prod.mk.injEq] at he
    obtain ⟨⟨hi,hj⟩,hu⟩ := he
    rw [← hj] at hu
    have hb : b = c := by simpa using congrFun hu (j w)
    have ht (x : Fin k) (hx : x ≠ j w) : w x = v x := by
      simpa [Function.update_of_ne hx] using congrFun hu x
    have hwv : w = v := by
      funext x
      by_cases hx : x=j w
      · rw [hx, ← h1.2, ht _ h1.1,hi,hj,h2.2]
      exact ht _ hx
    exact Prod.ext hwv hb
  have he := card_le_card_of_injOn enc maps inj
  simpa [size,sq] using he

end MW

namespace MW
open Finset

open scoped Classical
variable {k a m l : ℕ}
def codes (k a m : ℕ) (S : Finset (Path k)) :=
  ((words k m) ×ˢ S).image (fun p => code a p.1 p.2)

lemma code_size (ha : m ≤ a) (S : Finset (Path k)) : (codes k a m S).card = m^k*S.card := by
  unfold codes
  rw [card_image_of_injOn,card_product,size]
  rintro ⟨v,b⟩ h ⟨v',b'⟩ h' he
  have ht := decode ha (mem_product.mp h).1 (mem_product.mp h').1 he
  exact Prod.ext ht.1 ht.2

lemma bounds (ha : m ≤ a) (k l : ℕ) :
    m^k*(walks k l).card ≤ (events k (a+m) a l).card ∧
    (events k (a+m) a l).card ≤ m^k*(walks k l).card + (repeated k m).card*2^k +
      (if k=2*l then 0 else ((a+m)^k - (2*m)^k)) := by
  let R := (repeated k m ×ˢ (univ : Finset (Path k))).image (fun p => code a p.1 p.2)
  let D := words k (a+m) \ codes k a m univ
  let E := events k (a+m) a l
  have hs : (univ : Finset (Path k)).card = 2^k := by
    simp [Path]
  have hd : codes k a m univ ⊆ words k (a+m) := by
    intro w hw
    obtain ⟨⟨v,b⟩,h,rfl⟩ := mem_image.mp hw
    exact code_word (mem_product.mp h).1 b
  have hu : (E ∩ D).card ≤ (if k=2*l then 0 else ((a+m)^k-(2*m)^k)) := by
    by_cases hh : k=2*l
    · rw [ite_eq_left hh]
      apply le_of_eq
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨h1,h2⟩ := mem_inter.mp hw
      obtain ⟨v,hv,b,he⟩ := encode (mem_filter.mp h1).1 (avoids h1 ha hh)
      exact (mem_sdiff.mp h2).2 (mem_image.mpr
        ⟨(v,b),mem_product.mpr ⟨hv,mem_univ _⟩,he⟩)
    rw [ite_eq_right hh]
    have hD : D.card = (a+m)^k - (2*m)^k := by
      unfold D
      rw [card_sdiff_of_subset hd,size,code_size ha,hs,mul_pow,mul_comm (2^k)]
    exact (card_le_card inter_subset_right).trans_eq hD
  have hc : E ⊆ codes k a m (walks k l) ∪ R ∪ (E ∩ D) := by
    intro w hw
    by_cases hh : w ∈ codes k a m univ
    · obtain ⟨⟨v,b⟩,hvb,rfl⟩ := mem_image.mp hh
      have hv := (mem_product.mp hvb).1
      apply mem_union_left
      by_cases hi : Function.Injective v
      · exact mem_union_left _ (mem_image.mpr ⟨(v,b),mem_product.mpr
          ⟨hv,good_walk ha hv hi hw⟩,rfl⟩)
      exact mem_union_right _ (mem_image.mpr ⟨(v,b),mem_product.mpr
        ⟨mem_filter.mpr ⟨hv,hi⟩,mem_univ _⟩,rfl⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨(mem_filter.mp hw).1,hh⟩⟩)
  have hr : R.card ≤ (repeated k m).card*2^k := by
    unfold R
    exact card_image_le.trans_eq (by rw [card_product,hs])
  constructor
  · rw [← code_size ha]
    apply card_le_card
    intro w hw
    obtain ⟨⟨v,b⟩,hvb,rfl⟩ := mem_image.mp hw
    exact walk_good ha (mem_product.mp hvb).1 (mem_product.mp hvb).2
  · exact (card_le_card hc).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add (code_size ha _).le hr)) hu))

end MW

namespace MW
open Finset Filter
open scoped Topology

open scoped Classical
variable {k J a m l : ℕ}
def frac (k J : ℕ) (S : Finset (Word k)) := (S.card:ℝ)/(J:ℝ)^k
def prob (k J a l : ℕ) := frac k J (events k J a l)
def weight (k J m : ℕ) := (2*(m:ℝ)/J)^k

lemma budget (k : ℕ) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1-x^k ≤ k*(1-x) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1 (n:=n)) (sub_nonneg.mpr h1)]

lemma lowerE (ha : m ≤ a) (he : J=a+m) (k l : ℕ) :
    weight k J m * walk k l ≤ prob k J a l := by
  have heq : weight k J m * walk k l =
      (m:ℝ)^k*(walks k l).card/J^k := by
    unfold weight walk
    rw [div_pow,mul_pow]
    rw [div_mul_div_comm, mul_comm ((J:ℝ)^k),mul_assoc,mul_div_mul_left _ _ (by positivity)]
  rw [heq]
  unfold prob frac
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [he]
  exact_mod_cast (bounds ha k l).1

lemma upperE (ha : m ≤ a) (he : J=a+m) (hm : 0 < m) (k l : ℕ) :
    prob k J a l ≤ weight k J m*walk k l+(k:ℝ)^2/m+
      (if k=2*l then 0 else 1-weight k J m) := by
  have hj : 0 < J := by omega
  have hp : ((2:ℝ)*m)^k ≤ (J:ℝ)^k := pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast (show 2*m ≤ J by omega)) k
  have hq : (2*m)^k ≤ J^k := by exact_mod_cast hp
  have h1 : ((events k J a l).card:ℝ) ≤
      (m:ℝ)^k*(walks k l).card+(repeated k m).card*(2:ℝ)^k+
      (if k=2*l then 0 else (J:ℝ)^k-((2:ℝ)*m)^k) := by
    have ht := (bounds ha k l).2
    rw [← he] at ht
    have hu := (Nat.cast_le (α:=ℝ)).mpr ht
    split <;> rename_i hh
    · rw [ite_eq_left hh] at ht
      exact_mod_cast ht
    · rw [ite_eq_right hh] at ht
      rw [ite_eq_right hh] at hu
      push_cast [Nat.cast_sub hq] at hu
      exact hu
  have h2 : ((repeated k m).card:ℝ)*m ≤ (k:ℝ)^2*(m:ℝ)^k := by exact_mod_cast tie_cost k m
  have h3 : (repeated k m).card*(2:ℝ)^k ≤ (k:ℝ)^2/m * J^k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ)<m)]
    rw [mul_pow] at hp
    linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (k:ℝ)),
      mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ 2^k by positivity)]
  field_simp at h3
  unfold prob frac walk weight
  rw [div_pow, mul_pow, div_le_iff₀ (by positivity : (0:ℝ)<(J:ℝ)^k)]
  rw [mul_pow] at h1
  split <;> rename_i hh
  · rw [ite_eq_left hh] at h1
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ m by positivity),
      h3]
  · rw [ite_eq_right hh] at h1
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ m by positivity),
      h3]

end MW

namespace MW
open Finset Filter
open scoped Topology

open scoped Classical
def ceilA (t : ℝ) (J : ℕ) := ⌊t*J⌋₊+1
def room (t : ℝ) (J : ℕ) := J - ceilA t J

variable {t : ℝ}
lemma aRange (ht : t ∈ Set.Ico (1/2:ℝ) 1) (J : ℕ) :
    t*J < (ceilA t J:ℝ) ∧ (ceilA t J:ℝ) ≤ t*J+1 ∧ room t J ≤ ceilA t J := by
  have ht' : 0 ≤ t := by linarith [ht.1]
  have h1 : t*J < (ceilA t J:ℝ) := by
    rw [ceilA,Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  have h2 : (ceilA t J:ℝ) ≤ t*J+1 := by
    rw [ceilA,Nat.cast_succ]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  refine ⟨h1,h2,?_⟩
  have hh : J ≤ ceilA t J + ceilA t J := by
    exact_mod_cast (show (J:ℝ) ≤ ceilA t J + (ceilA t J : ℝ) by
      linarith only [h1,mul_le_mul_of_nonneg_right ht.1 (show (0:ℝ) ≤ J by positivity)])
  unfold room
  omega

lemma room_top (ht : t ∈ Set.Ico (1/2:ℝ) 1) : Tendsto (room t) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hp : 0 < 1-t := sub_pos.mpr ht.2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (((b:ℝ)+1)/(1-t)))] with J hj
  have h1 := ((div_le_iff₀ hp).mp hj)
  have hh : b+ceilA t J ≤ J := by
    exact_mod_cast (show (b:ℝ)+ceilA t J ≤ J by linarith only [h1,(aRange ht J).2.1])
  unfold room
  omega

lemma scaled_room (ht : t ∈ Set.Ico (1/2:ℝ) 1) (k : ℕ) :
    Tendsto (fun J => weight k J (room t J)) atTop (𝓝 ((2*(1-t))^k)) := by
  suffices h : Tendsto (fun J => 2*(room t J:ℝ)/J) atTop (𝓝 (2*(1-t))) from h.pow _
  have hh := (tendsto_const_nhds (x:=2*(1-t))).sub
    ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hh
  have h0 : ∀ᶠ J in atTop, (room t J:ℝ) = J - (ceilA t J : ℝ) := by
    filter_upwards [(room_top ht).eventually (eventually_gt_atTop 0)] with J hj
    unfold room at *
    rw [Nat.cast_sub (by omega)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [h0,eventually_gt_atTop (0:ℕ)] with J hj hp
    rw [hj]
    field_simp
    linarith only [(aRange ht J).2.1]
  · filter_upwards [h0,eventually_gt_atTop (0:ℕ)] with J hj hp
    rw [hj]
    field_simp
    linarith only [(aRange ht J).1]

lemma fixed (r : ℕ) (ht : t ∈ Set.Ico (1/2:ℝ) 1) :
    Tendsto (fun J => prob (2*r) J (ceilA t J) r) atTop (𝓝 (Z r t)) := by
  have hu := (scaled_room ht (2*r)).mul_const (walk (2*r) r)
  have hh : (2*(1-t))^(2*r) * walk (2*r) r = Z r t := by
    have h0 : ((walks (2*r) r).card : ℝ)*((r:ℝ)+1) = ((2*r).choose r:ℝ) :=
      by exact_mod_cast walk_count r
    rw [walk,Z,← h0,mul_pow]
    field_simp
  rw [hh] at hu
  have hd : Tendsto (fun J => ((↑(2*r):ℝ)^2)/(room t J:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (room_top ht))
  have hu' := hu.add hd
  rw [add_zero] at hu'
  have hp : ∀ᶠ J in atTop, 0 < room t J ∧ J = ceilA t J + room t J := by
    filter_upwards [(room_top ht).eventually (eventually_gt_atTop 0)] with J hj
    unfold room at *
    omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu hu' ?_ ?_
  · exact hp.mono fun J h => lowerE (aRange ht J).2.2 h.2 _ _
  · filter_upwards [hp] with J h
    have ha := upperE (aRange ht J).2.2 h.2 h.1 (2*r) r
    rw [ite_eq_left rfl,add_zero] at ha
    exact ha

end MW

namespace MW
open Finset Filter
open scoped Topology

open Real
open scoped Classical
variable {k J a u : ℕ}
def load (u a j : ℕ) (t : ℝ) := exp (t * if u ≤ j ∧ j < u+a then 1 else 0)

lemma basis {u a : ℕ} (hu : u+a ≤ J) (t : ℝ) :
    (∑ j ∈ range J, load u a j t) = (J:ℝ)+(exp t-1)*a := by
  have hi : ((range J).filter (fun j => u ≤ j ∧ j < u+a)) = Ico u (u+a) := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  calc
    _ = ∑ j ∈ range J, (1+(exp t-1)*(if u ≤ j ∧ j < u+a then 1 else 0)) := by
      refine sum_congr rfl fun i _ => ?_
      unfold load
      split <;> simp
    _ = _ := by
      rw [sum_add_distrib,← mul_sum, sum_boole,hi,Nat.card_Ico]
      simp

lemma mgf (k : ℕ) (hu : u+a ≤ J) (t : ℝ) :
    (∑ w ∈ words k J, exp (t * count w u a)) = ((J:ℝ)+(exp t-1)*a)^k := by
  calc
    _ = ∑ w ∈ words k J, ∏ i, load u a (w i) t := by
      refine sum_congr rfl fun w _ => ?_
      rw [bySum,Nat.cast_sum,mul_sum,Real.exp_sum]
      apply prod_congr rfl
      intro i _
      unfold load
      split <;> simp
    _ = (∑ j ∈ range J, load u a j t)^k :=
      (sum_pow' (range J) (fun j => load u a j t) k).symm
    _ = _ := by rw [basis hu]

def exceed (k J u a d : ℕ) (t : ℝ) :=
  (words k J).filter (fun w => t*d ≤ t*count w u a)
def cost (k J a d : ℕ) (t : ℝ) :=
  exp ((exp t-1)*((k:ℝ)*a/J)-t*d)

lemma bound1 (k d : ℕ) (hj : 0 < J) (hu : u+a ≤ J) (t : ℝ) :
    frac k J (exceed k J u a d t) ≤ cost k J a d t := by
  have hh : ((exceed k J u a d t).card:ℝ)*exp (t*d) ≤ ((J:ℝ)+(exp t-1)*a)^k := by
    rw [← mgf k hu t, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (s:=exceed k J u a d t)
      (g:=fun w => exp (t*count w u a)) (fun w hw => exp_le_exp.mpr (mem_filter.mp hw).2)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le)
  have hn : 0 ≤ (J:ℝ)+(exp t-1)*a := by
    rw [← basis hu]
    exact sum_nonneg fun _ _ => (exp_pos _).le
  have hb : (J:ℝ)+(exp t-1)*a ≤ exp ((exp t-1)*a/J)*J := by
    have hp : (0:ℝ)<J := by positivity
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp ((exp t-1)*a/J)) hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at ht
    linarith
  have hs := hh.trans (pow_le_pow_left₀ hn hb k)
  rw [mul_pow,← Real.exp_nat_mul, show (k:ℝ)*((exp t-1)*a/J) =
    (exp t-1)*((k:ℝ)*a/J) by ring] at hs
  unfold frac cost
  rw [exp_sub, div_le_div_iff₀ (by positivity) (by positivity)]
  exact hs

end MW

namespace MW
open Finset Filter
open scoped Topology

open Real
open scoped Classical
variable {k J g L : ℕ} {t : ℝ}
def bad (k J g d : ℕ) (t : ℝ) := (words k J).filter
  (fun w => ∃ u, u+g ≤ J ∧ t*d ≤ t*count w u g)
def wid (g L : ℕ) (t : ℝ) := if 0<t then g+L else g-L
def posn (J g L j : ℕ) (t : ℝ) :=
  min (if 0<t then j*L else j*L+L) (J-wid g L t)
def stride (k J : ℕ) := J/k+1
lemma fits (hg : g+L ≤ J) (j : ℕ) (t : ℝ) :
    posn J g L j t + wid g L t ≤ J := by
  unfold posn wid
  split_ifs <;> omega

lemma cover (hg : g+L ≤ J) (hL : J < k*L) (h0 : 0<L) (d : ℕ) (t : ℝ) :
    bad k J g d t ⊆ (range k).biUnion
      (fun j => exceed k J (posn J g L j t) (wid g L t) d t) := by
  intro w hw
  obtain ⟨hw,u,hu,he⟩ := mem_filter.mp hw
  let j := u/L
  have hj : j<k := (Nat.div_lt_iff_lt_mul h0).mpr (by omega)
  have hl : j*L ≤ u := Nat.div_mul_le_self _ _
  have hr : u < j*L+L := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul h0).mp (Nat.lt_succ_self _)
  refine mem_biUnion.mpr ⟨j, mem_range.mpr hj,mem_filter.mpr ⟨hw,he.trans ?_⟩⟩
  by_cases ht : 0 < t
  · apply mul_le_mul_of_nonneg_left _ ht.le
    apply Nat.cast_le.mpr
    apply inside w <;> unfold posn wid <;> rw [ite_eq_left ht,ite_eq_left ht] <;> omega
  · apply mul_le_mul_of_nonpos_left _ (le_of_not_gt ht)
    apply Nat.cast_le.mpr
    by_cases hd : L≤g
    · apply inside w <;> unfold posn wid <;> rw [ite_eq_right ht,ite_eq_right ht] <;> omega
    · simp [wid,ht,Nat.sub_eq_zero_of_le (le_of_not_ge hd),count,
        show ∀ x y : ℕ, ¬ (y ≤ x ∧ x < y) by omega]

lemma coverBound (hk : 0 < k) (hj : 0 < J) (hg : g+stride k J ≤ J) (d : ℕ) (t : ℝ) :
    frac k J (bad k J g d t) ≤ k * cost k J (wid g (stride k J) t) d t := by
  have ht : J < k * stride k J := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  let v j := exceed k J (posn J g (stride k J) j t) (wid g (stride k J) t) d t
  have hb : (bad k J g d t).card ≤ ∑ j ∈ range k, (v j).card :=
    (card_le_card (cover hg ht (Nat.succ_pos _) d t)).trans card_biUnion_le
  calc
    _ ≤ (↑(∑ j ∈ range k, (v j).card):ℝ)/J^k :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity)
    _ = ∑ j ∈ range k, frac k J (v j) := by rw [Nat.cast_sum,sum_div]; rfl
    _ ≤ ∑ _j ∈ range k, cost k J (wid g (stride k J) t) d t :=
      sum_le_sum fun j _ => bound1 k d hj (fits hg j t) t
    _ = _ := by simp

end MW

namespace MW
open Finset Filter
open scoped Topology

open scoped Classical
variable {k J a b g d : ℕ} {t : ℝ}
lemma plusBad {A B C : Finset (Word k)} (h : ∀ w ∈ A, w ∉ C → w ∈ B) :
    frac k J A ≤ frac k J B + frac k J C := by
  have hh : A ⊆ B ∪ C := by
    intro w hw
    by_cases hc : w ∈ C
    · exact mem_union_right _ hc
    exact mem_union_left _ (h _ hw hc)
  unfold frac
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hh).trans
    (card_union_le _ _))) (by positivity)

def mid (J : ℕ) := J-J/2
def gap (J a : ℕ) := mid J-a

lemma shiftUp (ha : a ≤ J) (ht : 0<t) (k d : ℕ) :
    prob k J a (k/2) ≤ prob k J (mid J) (k/2+d) + frac k J (bad k J (gap J a) d t) := by
  apply plusBad
  intro w hw he
  obtain ⟨hw,h⟩ := memE.mp hw
  refine memE.mpr ⟨hw, fun u hu => ?_⟩
  by_cases hab : a ≤ mid J
  · have hn : count w u (gap J a) ≤ d := by
      by_contra! hh
      exact he (mem_filter.mpr ⟨inWords.mpr hw, u, by unfold gap; omega,
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh.le) ht.le⟩)
    have hx : gap J a + a = mid J := by unfold gap; omega
    have hs := h (u+gap J a) (by omega)
    rw [← hx,intervals]
    omega
  · have hv := h (min u (J-a)) (by omega)
    exact (inside w (v:=u) (b:=mid J) (u:=min u (J-a)) (a:=a)
      (by omega) (by omega)).trans (by omega)

lemma shiftDown (hg : 0 < gap J a) (hm : gap J a ≤ J/2) (ht : t<0) (k d : ℕ) :
    prob k J (mid J) (k/2+d+1) ≤ prob k J a (k/2) + frac k J (bad k J (gap J a) d t) := by
  apply plusBad
  intro w hw he
  obtain ⟨hw,h⟩ := memE.mp hw
  refine memE.mpr ⟨hw, fun u hu => ?_⟩
  have hn : ∀ v, v + gap J a ≤ J → d < count w v (gap J a) := by
    intro v hv
    by_contra! hh
    exact he (mem_filter.mpr ⟨inWords.mpr hw,v,hv,
      mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hh) ht.le⟩)
  have hx : a+gap J a = mid J := by unfold gap at *; omega
  by_cases hu' : u+mid J ≤ J
  · have heq := h u hu'
    rw [← hx,intervals] at heq
    have hh := hn (u+a) (by omega)
    omega
  · have hv : u-gap J a + gap J a = u := by unfold mid at *; omega
    have heq := h (u-gap J a) (by omega)
    rw [← hx,add_comm a, intervals,hv] at heq
    have hh := hn (u-gap J a) (by omega)
    omega

end MW

namespace MW
open Finset Filter
open scoped Topology

open Real
variable {J a : ℕ → ℕ} {c : ℝ}
def fast (J : ℕ → ℕ) := Tendsto (fun k : ℕ => (J k:ℝ)/(k:ℝ)^2) atTop atTop
def edge (J a : ℕ → ℕ) (c : ℝ) :=
  Tendsto (fun k : ℕ => sqrt k*(1/2-(a k:ℝ)/J k)) atTop (𝓝 c)

lemma rootTop : Tendsto (fun k : ℕ => sqrt k) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
lemma invRoot : Tendsto (fun k : ℕ => 1 / sqrt k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop rootTop
lemma fast.big (hf : fast J) : ∀ᶠ k in atTop, 2 ≤ k ∧ k < J k := by
  unfold fast at hf
  filter_upwards [eventually_ge_atTop 2, hf.eventually (eventually_gt_atTop 1)] with k hk h
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp := (lt_div_iff₀ (show (0:ℝ)<(k:ℝ)^2 by positivity)).mp h
  refine ⟨hk, Nat.cast_lt (α:=ℝ) |>.mp ?_⟩
  nlinarith

lemma fast.small (hf : fast J) : Tendsto (fun k : ℕ => (k:ℝ)^2/J k) atTop (𝓝 0) := by
  unfold fast at hf
  exact hf.inv_tendsto_atTop.congr fun n => inv_div _ _

lemma fast.lin (hf : fast J) : Tendsto (fun k : ℕ => (k:ℝ)/J k) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf.small
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hf.big] with k hk
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk.1
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

lemma fast.rad (hf : fast J) : Tendsto (fun k : ℕ => sqrt k/J k) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf.lin
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hf.big] with k hk
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk.1
  exact div_le_div_of_nonneg_right (by nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)]) (by positivity)

lemma fast.collision (hf : fast J) :
    Tendsto (fun k : ℕ => (k:ℝ)^2/↑(J k/2)) atTop (𝓝 0) := by
  have h := hf.small.const_mul 3
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hf.big] with k hk
  have hj : 0 < J k := by omega
  have hm : 0 < J k/2 := by omega
  have he : (J k:ℝ) ≤ 3*↑(J k/2) := by exact_mod_cast (show J k ≤ 3*(J k/2) by omega)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (k:ℝ))]

lemma wt (k J : ℕ) (hj : 0 < J) :
    1 - (k:ℝ)/J ≤ weight k J (J/2) ∧ weight k J (J/2) ≤ 1 := by
  have h1 : (2:ℝ)*↑(J/2) ≤ J := by exact_mod_cast (show 2*(J/2) ≤ J by omega)
  have h2 : (J:ℝ) ≤ 2*↑(J/2)+1 := by exact_mod_cast (show J ≤ 2*(J/2)+1 by omega)
  have h3 : (2:ℝ)*↑(J/2)/J ≤ 1 := (div_le_one (by positivity)).mpr h1
  refine ⟨?_,pow_le_one₀ (by positivity) h3⟩
  have h4 : 1-(2:ℝ)*↑(J/2)/J ≤ 1/J := by field_simp; linarith
  have h5 := (budget k _ (by positivity) h3).trans
    (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg k))
  unfold weight
  rw [← mul_div_assoc, mul_one] at h5
  linarith

lemma fast.weightLim (hf : fast J) :
    Tendsto (fun k : ℕ => weight k (J k) (J k/2)) atTop (𝓝 1) := by
  have h := hf.lin.const_sub 1
  rw [sub_zero] at h
  have hh := hf.big.mono fun k hk => wt k (J k) (by omega)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (hh.mono fun _ v => v.1) (hh.mono fun _ v => v.2)

end MW

namespace MW
open Finset Filter
open scoped Topology

open Real
variable {J a : ℕ → ℕ} {c : ℝ}
def q (k J b : ℕ) : ℝ := sqrt k*b/J
lemma fast.half (hf : fast J) :
    Tendsto (fun k : ℕ => sqrt k*((mid (J k):ℝ)/J k-1/2)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf.rad ?_ ?_
  · filter_upwards [hf.big] with k hk
    have hj : 0 < J k := by omega
    have he : (J k:ℝ) ≤ 2*mid (J k) := by
      exact_mod_cast (show J k ≤ 2*mid (J k) by unfold mid; omega)
    apply mul_nonneg (by positivity)
    field_simp
    linarith
  · filter_upwards [hf.big] with k hk
    have hj : 0 < J k := by omega
    have he : 2*(mid (J k):ℝ) ≤ J k+1 := by
      exact_mod_cast (show 2*mid (J k) ≤ J k+1 by unfold mid; omega)
    rw [div_eq_mul_one_div (sqrt _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    field_simp
    linarith

lemma fast.glim (hf : fast J) (hc : edge J a c) :
    Tendsto (fun k => q k (J k) (gap (J k) (a k))) atTop (𝓝 (max c 0)) := by
  unfold edge at hc
  have hl := (hc.add hf.half).max (tendsto_const_nhds (x:=(0:ℝ)))
  rw [add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [hf.big] with k hk
  have hj : 0 < J k := by omega
  change max (sqrt k*(1/2-(a k:ℝ)/J k)+sqrt k*((mid (J k):ℝ)/J k-1/2)) 0 = _
  rw [show sqrt k*(1/2-(a k:ℝ)/J k)+sqrt k*((mid (J k):ℝ)/J k-1/2) =
    sqrt k*((mid (J k):ℝ)-a k)/J k by ring]
  unfold q gap
  by_cases ha : a k ≤ mid (J k)
  · rw [Nat.cast_sub ha, max_eq_left]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr ha))) (by positivity)
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge ha),Nat.cast_zero,mul_zero,zero_div,max_eq_right]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge ha)))) (by positivity)

lemma fast.slim (hf : fast J) :
    Tendsto (fun k => q k (J k) (stride k (J k))) atTop (𝓝 0) := by
  have hl := invRoot.add hf.rad
  rw [zero_add] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => by unfold q; positivity) ?_
  filter_upwards [hf.big] with k hk
  have hk0 : 0<k := by omega
  have hj : 0<J k := by omega
  have hh : (k:ℝ)*↑(J k/k) ≤ J k := by exact_mod_cast Nat.mul_div_le (J k) k
  unfold q stride
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_div]
  apply add_le_add_left
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,
    Real.mul_self_sqrt (by positivity),one_mul]
  exact hh

lemma qmono {x y : ℕ} (k J : ℕ) (h : x≤y) : q k J x ≤ q k J y :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h)
    (by positivity)) (by positivity)
lemma qadd (k J x y : ℕ) : q k J (x+y) = q k J x + q k J y := by
  rw [q,q,q,Nat.cast_add,mul_add,add_div]
lemma fast.wlim (hf : fast J) (hc : edge J a c) (t : ℝ) :
    Tendsto (fun k => q k (J k) (wid (gap (J k) (a k)) (stride k (J k)) t))
      atTop (𝓝 (max c 0)) := by
  have hl := (hf.glim hc).sub hf.slim
  have hr := (hf.glim hc).add hf.slim
  rw [sub_zero] at hl
  rw [add_zero] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · refine Eventually.of_forall fun k => (sub_le_iff_le_add.mpr ?_)
    rw [← qadd]
    apply qmono
    unfold wid
    split <;> omega
  · refine Eventually.of_forall fun k => ?_
    rw [← qadd]
    apply qmono
    unfold wid
    split <;> omega

end MW

namespace MW
open Finset Filter
open scoped Topology

open Real
lemma tilt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x≠y) :
    ∃ t : ℝ, (x < y → 0<t) ∧ (y<x → t<0) ∧ (exp t-1)*x-t*y < 0 := by
  let v := (y+1)/(x+1)
  have hv : 0<v := by unfold v; positivity
  have he : v*(x+1) = y+1 := div_mul_cancel₀ _ (by positivity)
  have hn : v-1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at he
    apply hne
    linarith
  refine ⟨log v,fun h => log_pos (by unfold v; rw [lt_div_iff₀ (by positivity)]; linarith),
    fun h => log_neg hv (by unfold v; rw [div_lt_iff₀ (by positivity)]; linarith),?_⟩
  rw [exp_log hv,sub_neg]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (one_sub_inv_le_log_of_pos hv) hy)
  rw [show 1-v⁻¹=(v-1)/v by field_simp,div_mul_eq_mul_div,lt_div_iff₀ hv]
  have hd : y-x*v = v-1 := by linarith
  nlinarith only [show 0 < (v-1)*(y-x*v) by rw [hd]; exact mul_self_pos.mpr hn]

lemma expDecay {δ : ℝ} (hd : 0<δ) :
    Tendsto (fun k : ℕ => (k:ℝ)*exp (-(δ*sqrt k))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (rootTop.const_mul_atTop hd)).div_const (δ^2)
  rw [zero_div] at h
  refine h.congr fun k => ?_
  simp only [Function.comp_apply,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

lemma evenScale : Tendsto (fun k : ℕ => 2*(↑(k/2):ℝ)/k) atTop (𝓝 1) := by
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh := hl.const_sub 1
  rw [sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have h : (k:ℝ) ≤ 2*↑(k/2)+1 := by exact_mod_cast (show k ≤ 2*(k/2)+1 by omega)
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 2*(k/2) ≤ k by omega)

lemma dlim {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun k : ℕ => (depth x (k/2):ℝ)/sqrt k) atTop (𝓝 (x/2)) := by
  have he := evenScale.sqrt
  rw [sqrt_one] at he
  have hr := dRate hx
  unfold rate at hr
  have hh := ((hr.comp half_top).mul he).div_const 2
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have h : 0<k/2 := by omega
  simp only [Function.comp_apply,mesh,Real.sqrt_div (by positivity : (0:ℝ) ≤ 2*↑(k/2))]
  field_simp

end MW

namespace MW
open Finset Filter
open scoped Topology

open Real
variable {J a : ℕ → ℕ} {c x t : ℝ}
lemma fast.short (hf : fast J) (hc : edge J a c) :
    ∀ᶠ k in atTop, gap (J k) (a k) + stride k (J k) ≤ J k/2 := by
  have h := ((hf.glim hc).add hf.slim).div_atTop rootTop
  filter_upwards [hf.big,h.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with k hk hh
  have h0 : 0 < J k := by omega
  have h1 : 0 < k := by omega
  change (q k _ _ + q k _ _) / sqrt k < 1/2 at hh
  rw [← qadd,q,div_right_comm,mul_div_cancel_left₀ _ (by positivity)] at hh
  have hh' : 2*(gap (J k) (a k) + stride k (J k)) < J k := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at hh
    exact_mod_cast hh
  omega

lemma fast.gpos (hf : fast J) (hc : edge J a c) (h : 0 < max c 0) :
    ∀ᶠ k in atTop, 0 < gap (J k) (a k) := by
  filter_upwards [(hf.glim hc).eventually (lt_mem_nhds h)] with k hk
  by_contra! hh
  simp [q,Nat.eq_zero_of_le_zero hh] at hk

def risk (J a : ℕ → ℕ) (x t : ℝ) (k : ℕ) :=
  frac k (J k) (bad k (J k) (gap (J k) (a k)) (depth x (k/2)) t)

lemma fast.tail (hf : fast J) (hc : edge J a c) (hx : 0 ≤ x)
    (ht : (exp t-1)*max c 0 - t*(x/2) < 0) :
    Tendsto (risk J a x t) atTop (𝓝 0) := by
  obtain ⟨y,hy,hy'⟩ := exists_between ht
  have h := ((hf.wlim hc t).const_mul (exp t-1)).sub ((dlim hx).const_mul t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (expDecay (neg_pos.mpr hy')) (Eventually.of_forall fun _ => by unfold risk frac; positivity) ?_
  filter_upwards [hf.big,hf.short hc,h.eventually (gt_mem_nhds hy)] with k hk hg he
  have hk0 : 0<k := by omega
  have hj : 0<J k := by omega
  let z := wid (gap (J k) (a k)) (stride k (J k)) t
  let D := depth x (k/2)
  refine (coverBound (g:=gap (J k) (a k)) hk0 hj (by omega) D t).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
  change (exp t-1)*q k (J k) z - t*((D:ℝ)/sqrt k) < y at he
  have hu := mul_le_mul_of_nonneg_right he.le (Real.sqrt_nonneg k)
  rw [sub_mul,mul_assoc t,div_mul_cancel₀ _ (by positivity),mul_assoc,q,div_mul_eq_mul_div,
    mul_right_comm (sqrt k),mul_self_sqrt (by positivity)] at hu
  rw [neg_mul,neg_neg]
  exact hu

end MW

namespace MW
open Finset Filter
open scoped Topology

open Real
variable {J a : ℕ → ℕ} {c x z : ℝ}
lemma fast.lt (hf : fast J) (hc : edge J a c) (ha : ∀ k, a k ≤ J k)
    (hx : 2*max c 0 < x) (hz : F x < z) :
    ∀ᶠ k in atTop, prob k (J k) (a k) (k/2) < z := by
  have hn : 0 ≤ max c 0 := le_max_right _ _
  have h0 : 0 ≤ x := by linarith
  have h1 : max c 0 < x/2 := by linarith
  obtain ⟨t,ht,_,ht'⟩ := tilt hn (half_pos (by linarith : 0 < x)).le h1.ne
  have hl := (((trackLim h0).add hf.collision).add (hf.weightLim.const_sub 1)).add (hf.tail hc h0 ht')
  rw [sub_self,add_zero,add_zero,add_zero] at hl
  filter_upwards [hf.big,hl.eventually (gt_mem_nhds hz)] with k hk hh
  have hj : 0 < J k := by omega
  refine lt_of_le_of_lt (shiftUp (ha k) (ht h1) k (depth x (k/2))) ?_
  apply lt_of_le_of_lt _ hh
  refine add_le_add_left ?_ _
  refine (upperE (a:=mid (J k)) (m:=J k/2) (by unfold mid; omega)
    (by unfold mid; omega) (by omega) k (threshold x k)).trans ?_
  have hw := (wt k (J k) hj).2
  refine add_le_add (add_le_add_left ?_ _) ?_
  · exact (mul_le_of_le_one_left (by unfold walk; positivity) hw).trans (track (x:=x) k).1
  · split <;> linarith

lemma fast.gt (hf : fast J) (hc : edge J a c) (h0 : 0 < x)
    (hx : x < 2*max c 0) (hz : z < F x) :
    ∀ᶠ k in atTop, z < prob k (J k) (a k) (k/2) := by
  have hn : 0 < max c 0 := by linarith
  have h1 : x/2 < max c 0 := by linarith
  obtain ⟨t,_,ht,ht'⟩ := tilt hn.le (half_pos h0).le h1.ne'
  have hl := (hf.weightLim.mul (trackLim h0.le)).sub (hf.tail hc h0.le ht')
  rw [one_mul,sub_zero] at hl
  filter_upwards [hf.short hc,hf.gpos hc hn,hl.eventually (lt_mem_nhds hz)] with k hg hp hh
  apply lt_of_lt_of_le hh
  apply sub_le_iff_le_add.mpr
  have h := shiftDown hp (by omega) (ht h1) k (depth x (k/2))
  refine le_trans ?_ h
  exact (mul_le_mul_of_nonneg_left (track (x:=x) k).2 (by unfold weight; positivity)).trans
    (lowerE (a:=mid (J k)) (by unfold mid; omega) (by unfold mid; omega)
      k (threshold x k+1))

lemma central (hf : fast J) (hc : edge J a c) (ha : ∀ k, a k ≤ J k) :
    Tendsto (fun k => prob k (J k) (a k) (k/2)) atTop (𝓝 (F (2*max c 0))) := by
  let r := 2*max c 0
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (le_max_right _ _)
  have h : Tendsto F (𝓝 r) (𝓝 (F r)) := Fcont.continuousAt
  apply tendsto_order.mpr
  constructor
  · intro z hz
    rcases hr.eq_or_lt with he|hp
    · change z < F r at hz
      rw [← he,Fzero] at hz
      exact Eventually.of_forall fun _ => hz.trans_le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h (lt_mem_nhds hz))
    obtain ⟨x,hx,hx'⟩ := exists_between (max_lt hl hp)
    exact hf.gt hc (lt_of_le_of_lt (le_max_right _ _) hx) hx'
      (hs (show x ∈ Set.Ioo l u from ⟨lt_of_le_of_lt (le_max_left _ _) hx,hx'.trans hu⟩))
  · intro z hz
    obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h (gt_mem_nhds hz))
    obtain ⟨x,hx,hx'⟩ := exists_between hu
    exact hf.lt hc ha hx (hs (show x ∈ Set.Ioo l u from ⟨hl.trans hx,hx'⟩))

end MW

namespace MW
open Finset

open scoped Classical
variable {k J a : ℕ}
abbrev Seq (k J : ℕ) := Fin k → Fin J
def vals (x : Seq k J) : Word k := fun i => (x i).val
def fit (k J a : ℕ) (x : Seq k J) := good J a (k/2) (vals x)
def pool (k J a : ℕ) := univ.filter (fit k J a)
def move (a : ℕ) (x y : Seq k J) :=
  (∃ e : Equiv.Perm (Fin k), y = x ∘ e) ∧ ∀ i, a ≤ Nat.dist (x i).val (y i).val

lemma inPool {x : Seq k J} : x ∈ pool k J a ↔ fit k J a x := by simp [pool]
lemma sizePool (k J a : ℕ) : (pool k J a).card = (events k J a (k/2)).card := by
  refine card_bij (fun x _ => vals x) ?_ ?_ ?_
  · intro x hx
    exact memE.mpr ⟨fun i => (x i).isLt,inPool.mp hx⟩
  · intro x _ y _ h
    exact funext fun i => Fin.ext (congrFun h i)
  · intro w hw
    obtain ⟨h,hg⟩ := memE.mp hw
    exact ⟨fun i => ⟨w i,h i⟩,inPool.mpr hg,rfl⟩

lemma cnt_perm (x : Seq k J) (e : Equiv.Perm (Fin k)) (u a : ℕ) :
    count (vals (x ∘ e)) u a = count (vals x) u a := by
  unfold count
  apply card_equiv e
  intro i
  exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
    fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩

lemma necessary {x y : Seq k J} (h : move a x y) : x ∈ pool k J a := by
  obtain ⟨⟨e,rfl⟩,hd⟩ := h
  refine inPool.mpr fun u _ => ?_
  let s (z : Seq k J) := univ.filter fun i => u ≤ (z i).val ∧ (z i).val < u+a
  have dis : Disjoint (s x) (s (x ∘ e)) := by
    apply disjoint_left.mpr
    intro i hi hj
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hj).2
    have h3 := hd i
    unfold Nat.dist at h3
    omega
  have hx : (s x ∪ s (x ∘ e)).card ≤ k := by simpa using card_le_univ (s x ∪ s (x ∘ e))
  rw [card_union_of_disjoint dis] at hx
  change count (vals x) u a + count (vals (x ∘ e)) u a ≤ k at hx
  rw [cnt_perm] at hx
  omega

lemma sep {x : Seq k J} (h : fit k J a x) (hs : Monotone x) (ha : a ≤ J)
    (i j : Fin k) (hij : i.val+k/2 ≤ j.val) :
    a ≤ Nat.dist (x i).val (x j).val := by
  by_contra! hd
  unfold Nat.dist at hd
  let u := min (x i).val (J-a)
  have hu := h u (by unfold u; omega)
  have hh : Icc i j ⊆ univ.filter (fun l => u ≤ (x l).val ∧ (x l).val < u+a) := by
    intro l hl
    obtain ⟨hi,hj⟩ := mem_Icc.mp hl
    have hh1 : (x i).val ≤ (x l).val := hs hi
    have hh2 : (x l).val ≤ (x j).val := hs hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold u
    omega
  have hv := (card_le_card hh).trans hu
  rw [Fin.card_Icc] at hv
  omega

lemma hasMove (hk : 1≤k) (ha : a ≤ J) {x : Seq k J} (h : x ∈ pool k J a) :
    ∃ y, move a x y := by
  let : NeZero k := ⟨by omega⟩
  let e := Tuple.sort x
  let b : Fin k := ⟨k/2,by omega⟩
  let r := Equiv.addRight b
  let p := (e.symm.trans r).trans e
  have hf : fit k J a (x ∘ e) := by
    intro u hu
    rw [cnt_perm]
    exact inPool.mp h u hu
  have hs : Monotone (x ∘ e) := Tuple.monotone_sort _
  refine ⟨x ∘ p,⟨p,rfl⟩,fun i => ?_⟩
  obtain ⟨l,rfl⟩ := e.surjective i
  have hp : p (e l) = e (l+b) := by
    change e (e.symm (e l)+b) = _
    rw [e.symm_apply_apply]
  rw [Function.comp_apply,hp]
  by_cases hu : k ≤ l.val+b.val
  · rw [Nat.dist_comm]
    exact sep hf hs ha (l+b) l (by rw [Fin.val_add_eq_ite,ite_eq_left hu]; rw [show b.val = k/2 from rfl] at hu ⊢; omega)
  · exact sep hf hs ha l (l+b) (by rw [Fin.val_add_eq_ite,ite_eq_right hu])

end MW

namespace MW
open Finset

open scoped Classical
lemma regular {α : Type} [DecidableEq α] (N : α → Finset α) (D : Finset α)
    (hne : ∀ x ∈ D, (N x).Nonempty)
    (hs : ∀ x y, y ∈ N x → x ∈ N y)
    (hd : ∀ x y, y ∈ N x → (N x).card = (N y).card) :
    ∃ f : α → α, Set.InjOn f D ∧ ∀ x ∈ D, f x ∈ N x := by
  let t (x : ↥D) := N x.val
  have hc : ∀ s : Finset (↥D), s.card ≤ (s.biUnion t).card := by
    intro s
    let b := s.biUnion t
    let w (x : ↥D) (y : α) := if y ∈ t x then (1:ℝ)/(N y).card else 0
    have row (x : ↥D) (hx : x ∈ s) : ∑ y ∈ b, w x y = 1 := by
      have he : b.filter (fun y => y ∈ t x) = t x := by
        ext y
        exact ⟨fun h => (mem_filter.mp h).2,
          fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,h⟩,h⟩⟩
      unfold w
      rw [← sum_filter,he]
      have hp : (0:ℝ) < (N x.val).card := by exact_mod_cast card_pos.mpr (hne x.val x.property)
      calc
        _ = ∑ _y ∈ t x, (1:ℝ)/(N x.val).card :=
          sum_congr rfl fun y hy => by rw [hd _ y hy]
        _ = _ := by rw [sum_const,nsmul_eq_mul]; exact mul_one_div_cancel hp.ne'
    have col (y : α) (hy : y ∈ b) : ∑ x ∈ s, w x y ≤ 1 := by
      let A := s.filter (fun x => y ∈ t x)
      have ha : A.image Subtype.val ⊆ N y := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact hs _ _ (mem_filter.mp hx).2
      have hh := card_le_card ha
      rw [card_image_of_injective _ Subtype.val_injective] at hh
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp hy
      have hp : 0 < ((N y).card:ℝ) := by
        exact_mod_cast card_pos.mpr (show (N y).Nonempty from ⟨x.val,hs _ _ hx⟩)
      unfold w
      rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_one hp]
      exact Nat.cast_le.mpr hh
    have h : (s.card:ℝ) ≤ b.card := by
      calc
        _ = ∑ x ∈ s, ∑ y ∈ b, w x y := by rw [sum_congr rfl row]; simp
        _ = ∑ y ∈ b, ∑ x ∈ s, w x y := sum_comm
        _ ≤ ∑ _y ∈ b, (1:ℝ) := sum_le_sum col
        _ = _ := by simp
    exact Nat.cast_le.mp h
  obtain ⟨g,hg,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hc
  refine ⟨fun x => if h : x ∈ D then g ⟨x,h⟩ else x,?_,?_⟩
  · intro x hx y hy h
    change x ∈ D at hx
    change y ∈ D at hy
    simp only [dite_eq_left hx,dite_eq_left hy] at h
    exact congrArg Subtype.val (hg h)
  · intro x hx
    simp only [dite_eq_left hx]
    exact hm ⟨x,hx⟩

end MW

namespace MW
open Finset

open scoped Classical
variable {k J a : ℕ} {x y : Seq k J}
lemma move.symm (h : move a x y) : move a y x := by
  obtain ⟨⟨e,rfl⟩,hh⟩ := h
  refine ⟨⟨e.symm,funext fun i => ?_⟩, fun i => ?_⟩
  · simp
  · rw [Nat.dist_comm]
    exact hh i

lemma move.ren (h : move a x y) (e : Equiv.Perm (Fin k)) :
    move a (x ∘ e) (y ∘ e) := by
  obtain ⟨⟨f,rfl⟩,hh⟩ := h
  refine ⟨⟨(e.trans f).trans e.symm,funext fun i => ?_⟩,fun i => hh (e i)⟩
  simp

def N (a : ℕ) (x : Seq k J) := univ.filter (move a x)
lemma memN : y ∈ N a x ↔ move a x y := by simp [N]
lemma same {x y : Seq k J} (h : move a x y) : (N a x).card = (N a y).card := by
  obtain ⟨e,rfl⟩ := h.1
  apply card_equiv (e.symm.arrowCongr (Equiv.refl (Fin J)))
  intro z
  rw [memN,memN]
  change move a x z ↔ move a (x ∘ e) (z ∘ e)
  refine ⟨fun f => f.ren e,fun f => ?_⟩
  simpa [Function.comp_assoc] using f.ren e.symm

lemma matching (hk : 1≤k) (ha : a ≤ J) :
    ∃ f : Seq k J → Seq k J, Set.InjOn f (pool k J a) ∧ ∀ x ∈ pool k J a, move a x (f x) := by
  have hne (x : Seq k J) (hx : x ∈ pool k J a) : (N a x).Nonempty := by
    obtain ⟨y,h⟩ := hasMove hk ha hx
    exact ⟨y,memN.mpr h⟩
  obtain ⟨f,hf,hh⟩ := regular (N a) (pool k J a) hne
    (fun _ _ h => memN.mpr (memN.mp h).symm) (fun _ _ h => same (memN.mp h))
  exact ⟨f,hf,fun x hx => memN.mp (hh x hx)⟩

end MW

namespace MW
open Finset

open scoped Classical
variable {k J : ℕ} {n : Fin J → ℕ}
def hist (x : Seq k J) (j : Fin J) := (univ.filter fun i => x i=j).card
def fiber (k : ℕ) (n : Fin J → ℕ) := (univ : Finset (Seq k J)).filter (fun x => hist x=n)
abbrev Blocks (n : Fin J → ℕ) := Σ j : Fin J, Fin (n j)
abbrev Pieces (n : Fin J → ℕ) (x : Seq k J) :=
  ∀ j : Fin J, Fin (n j) ≃ {i // x i=j}
abbrev Supply (k : ℕ) (n : Fin J → ℕ) := Σ x : ↥(fiber k n), Pieces n x.val

def paint (e : Blocks n ≃ Fin k) : Seq k J := fun i => (e.symm i).1
def splitPieces (e : Blocks n ≃ Fin k) : Pieces n (paint e) := fun j =>
  Equiv.ofBijective
    (fun r => ⟨e ⟨j,r⟩,by simp [paint]⟩)
    ⟨by
      intro r s h
      have h' : (⟨j,r⟩ : Blocks n) = ⟨j,s⟩ := e.injective (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj h').2,
    by
      rintro ⟨i,hi⟩
      obtain ⟨⟨l,r⟩,rfl⟩ := e.surjective i
      have h : l=j := by simpa [paint] using hi
      subst l
      exact ⟨r,rfl⟩⟩

def whole (p : Supply k n) : Blocks n ≃ Fin k :=
  (Equiv.sigmaCongrRight p.2).trans (Equiv.sigmaFiberEquiv p.1.val)
lemma getPaint (p : Supply k n) : paint (whole p) = p.1.val := by
  funext i
  rfl
lemma countPiece (x : Seq k J) (h : Pieces n x) : hist x = n := by
  funext j
  have he := Fintype.card_congr (h j).symm
  rw [Fintype.card_subtype,Fintype.card_fin] at he
  exact he

lemma wholeBij : Function.Bijective (whole (n:=n) (k:=k)) := by
  constructor
  · rintro ⟨x,p⟩ ⟨y,q⟩ h
    have he := congrArg paint h
    rw [getPaint,getPaint] at he
    have hxy : x=y := Subtype.ext he
    subst y
    have hpq : p=q := by
      funext j
      apply Equiv.ext
      intro r
      exact Subtype.ext (congrArg (fun f : Blocks n ≃ Fin k => f ⟨j,r⟩) h)
    rw [hpq]
  · intro e
    have hx : paint e ∈ fiber k n :=
      mem_filter.mpr ⟨mem_univ _,countPiece _ (splitPieces e)⟩
    refine ⟨⟨⟨paint e,hx⟩,splitPieces e⟩,?_⟩
    apply Equiv.ext
    rintro ⟨j,r⟩
    rfl

lemma multi (hk : (∑ j, n j) = k) :
    (fiber k n).card = k.factorial/(∏ i, (n i).factorial) := by
  have he := Fintype.card_congr (Equiv.ofBijective (whole (n:=n) (k:=k)) wholeBij)
  have ht : Fintype.card (Blocks n) = k := by simp [Blocks,hk]
  have ht' : Fintype.card (Blocks n) = Fintype.card (Fin k) := by rw [ht,Fintype.card_fin]
  rw [Fintype.card_equiv (Fintype.equivOfCardEq ht'),ht] at he
  have hb (x : ↥(fiber k n)) : Fintype.card (Pieces n x.val) = ∏ j, (n j).factorial := by
    unfold Pieces
    rw [Fintype.card_pi]
    apply prod_congr rfl
    intro j _
    have hx := (mem_filter.mp x.property).2
    have hh : Fintype.card (Fin (n j)) = Fintype.card {i // x.val i=j} := by
      rw [Fintype.card_subtype,Fintype.card_fin]
      exact (congrFun hx j).symm
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hh),Fintype.card_fin]
  unfold Supply at he
  rw [Fintype.card_sigma,sum_congr rfl (fun x _ => hb x),sum_const,
    card_univ,Fintype.card_coe,smul_eq_mul] at he
  rw [← he, Nat.mul_div_cancel _ (prod_pos fun i _ => Nat.factorial_pos (n i))]

end MW

namespace MW
open Finset

open scoped Classical
variable {k J : ℕ}
def ok (k J a : ℕ) :=
  (Fintype.piFinset (fun _ : Fin J => range (k+1))).filter fun n =>
    (∑ i, n i)=k ∧ ∀ u : ℕ, u+a ≤ J →
      (∑ i : Fin J, if u ≤ i.val ∧ i.val < u+a then n i else 0) ≤ k/2
lemma histw (x : Seq k J) (u a : ℕ) :
    (∑ i : Fin J, if u ≤ i.val ∧ i.val < u+a then hist x i else 0) =
    count (vals x) u a := by
  rw [← sum_filter]
  unfold hist
  rw [sum_card_fiberwise_eq_card_filter]
  unfold count
  congr 1
  ext i
  simp [vals]
  exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,h⟩,fun h => (mem_filter.mp h).2⟩
lemma inOk (x : Seq k J) (a : ℕ) : hist x ∈ ok k J a ↔ x ∈ pool k J a := by
  have hb : hist x ∈ Fintype.piFinset (fun _ : Fin J => range (k+1)) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (by simpa [hist] using card_le_univ (univ.filter fun l => x l=i))
  have ht : ∑ i, hist x i = k := by
    unfold hist
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  rw [ok,mem_filter,inPool]
  simp only [hb,ht,true_and,histw]
  rfl
lemma enumeratePool (k J a : ℕ) :
    (pool k J a).card = ∑ n ∈ ok k J a, k.factorial/(∏ i, (n i).factorial) := by
  have he : pool k J a = univ.filter (fun x : Seq k J => hist x ∈ ok k J a) := by
    ext x
    rw [mem_filter,inOk]
    simp
  rw [he,← sum_card_fiberwise_eq_card_filter]
  exact sum_congr rfl fun n hn => multi (mem_filter.mp hn).2.1

end MW

theorem Conjectures.TwinPrimes.MovingEveryLetterWithTheMultisetPreserved :
    (by
  classical
  exact
    let good := fun (k J a : ℕ) (x : Fin k → Fin J) => ∀ u : ℕ, u+a ≤ J →
     (Finset.univ.filter (fun i => u ≤ (x i).val ∧ (x i).val < u+a)).card ≤ k/2
    let W := fun k J a => Finset.univ.filter (good k J a)
    let p := fun k J a => ((W k J a).card:ℝ)/(J:ℝ)^k
    let adm := fun {k J : ℕ} (a : ℕ) (D : Finset (Fin k → Fin J)) (f : (Fin k → Fin J) → (Fin k → Fin J)) =>
     Set.InjOn f D ∧ ∀ x ∈ D, (∃ e : Equiv.Perm (Fin k), f x=x ∘ e) ∧ ∀ i, a ≤ Nat.dist (x i).val (f x i).val
    (∀ k J a : ℕ, 1 ≤ k → 1 ≤ J → a ≤ J →
     let C := Fintype.piFinset (fun _ : Fin J => Finset.range (k+1))
     let B := C.filter fun n => (∑ i, n i)=k ∧ ∀ u : ℕ, u+a ≤ J →
      (∑ i : Fin J, if u ≤ i.val ∧ i.val < u+a then n i else 0) ≤ k/2
     (∃ f, adm a (W k J a) f) ∧ (∀ D f, adm a D f → D ⊆ W k J a) ∧
     (W k J a).card=(∑ n ∈ B, k.factorial/(∏ i, (n i).factorial))) ∧
    (∀ (J a : ℕ → ℕ) (c : ℝ), (∀ k, 0 < J k ∧ a k ≤ J k) →
     Filter.Tendsto (fun k : ℕ => (J k:ℝ)/(k:ℝ)^2) Filter.atTop Filter.atTop →
     Filter.Tendsto (fun k : ℕ => Real.sqrt k*(1/2-(a k:ℝ)/J k)) Filter.atTop (nhds c) →
     let F := (∫ x in (0:ℝ)..(2*c), Real.exp (-x^2/2)) - 2*c*Real.exp (-2*c^2)
     Filter.Tendsto (fun k => p k (J k) (a k)) Filter.atTop (nhds (if 0 < c then Real.sqrt (2/Real.pi)*F else 0))) ∧
    let Z := fun (r : ℕ) (t : ℝ) => (Nat.choose (2*r) r:ℝ)/((r:ℝ)+1)*(1-t)^(2*r)
    (∀ r : ℕ, 1 ≤ r → ∀ t ∈ Set.Ico (1/2:ℝ) 1, Filter.Tendsto (fun J : ℕ => p (2*r) J (⌊t*J⌋₊+1)) Filter.atTop (nhds (Z r t))) ∧
    ∀ t : ℕ → ℝ, (∀ i, t i ∈ Set.Ico (1/2:ℝ) 1) →
    Filter.Tendsto (fun r : ℕ => Z r (t r)*Real.sqrt Real.pi*(r:ℝ)^(3/2:ℝ)/(2*(1-t r))^(2*r)) Filter.atTop (nhds 1)) := by
  classical
  intro good W p adm
  have pp (k J a : ℕ) : MW.prob k J a (k/2) = p k J a := by
    unfold MW.prob MW.frac
    rw [← MW.sizePool]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro k J a hk _ ha C B
    refine ⟨MW.matching hk ha,?_,MW.enumeratePool k J a⟩
    intro D f hf x hx
    exact MW.necessary (hf.2 x hx)
  · intro J a c ha hf hc F
    have hh := MW.central (J:=J) (a:=a) (c:=c) hf hc (fun k => (ha k).2)
    have he : MW.F (2*max c 0) = if 0<c then Real.sqrt (2/Real.pi)*F else 0 := by
      by_cases hp : 0 < c
      · rw [ite_eq_left hp,max_eq_left hp.le]
        unfold MW.F MW.bell
        rw [show -(2*c)^2/2 = -2*c^2 by ring]
        rfl
      · rw [ite_eq_right hp,max_eq_right (le_of_not_gt hp),mul_zero,MW.Fzero]
    rw [he] at hh
    exact hh.congr fun k => pp _ _ _
  · intro Z
    refine ⟨?_,MW.catlim⟩
    intro r _ t ht
    exact (MW.fixed r ht).congr fun J => by
      have h := pp (2*r) J (MW.ceilA t J)
      rw [show 2*r/2=r by omega] at h
      exact h
