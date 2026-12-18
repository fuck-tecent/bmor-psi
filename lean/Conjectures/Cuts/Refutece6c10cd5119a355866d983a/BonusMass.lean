import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.FeeBonus
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SNecessary

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open OAI.NumberTheory.Beal.Cyclic
open scoped Matrix BigOperators Classical
open Finset
open Step672 (mass mass_nonneg deposit deposit_nonneg metric size metric_det size_pos)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
inductive Tier where
  | sq
  | cb
  | hi

namespace Tier
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def bound : Tier → ℕ | .sq => 2 | .cb => 3 | .hi => 5
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def rate : Tier → ℝ | .sq => 16/3 | .cb => 9/2 | .hi => 25/6
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def save : Tier → ℝ | .sq => 0.30 | .cb => 0.48 | .hi => 0.57
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def cost : Tier → ℝ | .sq => 1.313 | .cb => 0.86 | .hi => 0.63
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def window (b : Tier) (n : ℕ) : ℝ := b.rate * √(n:ℝ)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def depth : Tier → ℕ → ℝ
  | .sq, _ => 1/2
  | .cb, e => if 3≤e then 2/3 else 1/2
  | .hi, e => if 5≤e then 4/5 else if 3≤e then 2/3 else 1/2

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def feeRatio : Tier → ℕ → ℝ
  | .sq,_ => 1
  | .cb,e => if 3≤e then 1 else 32/27
  | .hi,e => if 5≤e then 1 else if 3≤e then 27/25 else 32/25

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def charge : Tier → ℕ → ℕ → ℝ
  | .sq,n,p => 1.313 * deposit n p
  | .cb,n,p => 0.4 * deposit n p + 0.92 * deposit (n/2) p
  | .hi,n,p => 0.32 * deposit n p + 0.24 * deposit (n/2) p + 0.76 * deposit (n/4) p

variable (b : Tier)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma two : 2 ≤ b.bound := by cases b <;> decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma charge_nonneg (n p : ℕ) : 0 ≤ b.charge n p := by
  have := deposit_nonneg n p
  have := deposit_nonneg (n/2) p
  have := deposit_nonneg (n/4) p
  cases b <;> simp only [charge] <;> positivity

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma depth_bounds (e : ℕ) : 1/2 ≤ b.depth e ∧ b.depth e ≤ 1 := by
  cases b <;> simp only [depth] <;> (try split_ifs) <;> norm_num

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma depth_le {e : ℕ} (he : 2 ≤ e) : (e:ℝ)*b.depth e ≤ e-1 := by
  have he' : (2:ℝ) ≤ e := by exact_mod_cast he
  have h3 : 3≤e → (3:ℝ) ≤ e := by exact_mod_cast (fun h => h : 3≤e → 3≤e)
  have h5 : 5≤e → (5:ℝ) ≤ e := by exact_mod_cast (fun h => h : 5≤e → 5≤e)
  cases b <;> simp only [depth] <;> (try split_ifs) <;>
    first | linarith | linarith [h5 (by omega)] | linarith [h3 (by omega)]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma rate_bounds : 4 ≤ b.rate ∧ b.rate ≤ 16/3 := by cases b <;> norm_num [rate]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma window_bounds {n : ℕ} (hn : 10 ≤ n) :
    6 ≤ b.window n ∧ b.window n ≤ 2*n := by
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have s : 3 ≤ √(n:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have m := sq_sqrt (show (0:ℝ)≤n by positivity)
  have t := mul_le_mul_of_nonneg_right b.rate_bounds.1 (sqrt_nonneg (n:ℝ))
  have u := mul_le_mul_of_nonneg_right b.rate_bounds.2 (sqrt_nonneg (n:ℝ))
  unfold window
  constructor <;> nlinarith

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma window_gt {n : ℕ} (hn : 10 ≤ n) : 1 < b.window n :=
  lt_of_lt_of_le (by norm_num) (b.window_bounds hn).1

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma fee_log (e n : ℕ) (hn : 10≤n) :
    log (b.window n * (b.depth e * (2-b.depth e))/4) =
    log (n:ℝ)/2 - log (b.feeRatio e) := by
  have eq : b.window n * (b.depth e * (2-b.depth e))/4 =
      √(n:ℝ)/b.feeRatio e := by
    cases b <;> simp only [depth,window,rate,feeRatio] <;> (try split_ifs) <;> ring
  have h : 0 < (n:ℝ) := by positivity
  have hf : 0<b.feeRatio e := by
    cases b <;> simp only [feeRatio] <;> (try split_ifs) <;> norm_num
  rw [eq,log_div (by positivity) hf.ne',log_sqrt h.le]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def active (p e i : ℕ) : Flag where
  mat := !![-(i:ℤ),1; -1,0]
  det := by simp [Matrix.det_fin_two]
  w := 2 * mass p e
  c := mass p e
  d := mass p e * depth b e
  w_nonneg := mul_nonneg (by norm_num) (mass_nonneg ..)
  c_nonneg := mass_nonneg ..
  d_le := mul_le_of_le_one_right (mass_nonneg ..) (by linarith [(depth_bounds b e).2])

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma two_layers (F : Flag) {u T : ℝ} (hT : 6 ≤ T) (ht : 1 < T)
    (hu : 1/2 ≤ u) (hv : u ≤ 1) (hw : F.w = 2*F.c)
    (hd : F.d = F.c*u) :
    2 * F.c ≤ F.psi (freq T ht) - F.w * log (T*(u*(2-u))/4) := by
  have hc := F.c_nonneg
  have ha : (3:ℝ)/4 ≤ u*(2-u) := by nlinarith
  have hu' : 0 < u := by linarith
  have hT' : 0 < T := by linarith
  have hu2 : 0 < 2-u := by linarith
  let ℓ := T*(u*(2-u))/4
  have hl : 1 ≤ ℓ := by unfold ℓ; nlinarith
  have hp : 0 < ℓ := by linarith
  have hd0 : 0 ≤ F.d := by rw [hd]; positivity
  have hdc : 0 ≤ 2*F.c-F.d := by linarith [F.d_le]
  have he : chosenW T (log ℓ) F.c F.d = 2*F.c := by
    have hsq : (chosenW T (log ℓ) F.c F.d)^2 = (2*F.c)^2 := by
      unfold chosenW
      rw [exp_half, exp_neg, exp_log hp, mul_pow, mul_pow, sq_sqrt (by positivity),
        sq_sqrt hT'.le, sq_sqrt (mul_nonneg hd0 hdc)]
      rw [hd]
      unfold ℓ
      field_simp
      ring
    nlinarith [chosenW_nonneg T (log ℓ) F.c F.d]
  have hg : 2*F.c/(T-1) ≤ Shape.score T (log ℓ) F.c F.d := by
    change _ ≤ 2 * (chosenW _ _ _ _ - F.c) / (T-1)
    rw [he]
    exact le_of_eq (by ring)
  have h := (Credible.chosen ht (log_nonneg hl) (hw.trans he.symm) hd0 hg).gain
  rw [mul_div_cancel₀ _ (sub_pos.mpr ht).ne'] at h
  exact h

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma scale {n : ℕ} (hn : 10≤n) :
    2*log (b.window n) - log ((n:ℝ)/2) -
      2*(eulerMascheroniConstant + log (2*π)) ≤ -2*b.save := by
  have ht : 0 < b.rate := by linarith [b.rate_bounds.1]
  unfold window
  rw [log_mul ht.ne' (by positivity), log_sqrt (by positivity),
    log_div (by positivity) (by norm_num)]
  cases b <;> simp only [rate,save]
  · linarith [Step672.log163,log_two_lt_d9,Step672.gamma_lower]
  · linarith [Step672.log92,log_two_lt_d9,Step672.gamma_lower]
  · have h : log (25/6) < 1.43 := by
      convert Step672.upper (25/6) 143 100 (by norm_num) (by norm_num) (by norm_num) using 1
      norm_num
    linarith [log_two_lt_d9,Step672.gamma_lower]
end Tier
end Next672
end

end

section

noncomputable section
namespace Next672
open Real Finset
open Step672 (mass)
namespace AP
variable (P : AP)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma enhanced_product :
    P.n.factorial * P.top^P.n * P.term 0 ≤ P.n^P.n * P.total := by
  have h : (∏ i ∈ range P.n, (i+1)*P.top) ≤
      ∏ i ∈ range P.n, P.n*P.term (i+1) := by
    refine prod_le_prod (fun i hi => ?_)
    have hi' := mem_range.mp hi
    unfold top term
    nlinarith [Nat.mul_le_mul_right P.a (show i+1 ≤ P.n from hi')]
  rw [prod_mul_distrib,prod_range_add_one_eq_factorial,prod_const,card_range,
      prod_mul_distrib,prod_const,card_range] at h
  rw [total,prod_range_succ',←mul_assoc]
  exact Nat.mul_le_mul_right _ h

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma enhanced_total :
    log P.n.factorial + (P.n:ℝ)*(P.ht-log P.n) + log (P.term 0) ≤ log P.total := by
  have hi : (P.n.factorial:ℝ)*(P.top:ℝ)^P.n*(P.term 0:ℝ) ≤ (P.n:ℝ)^P.n*P.total := by
    exact_mod_cast P.enhanced_product
  have := P.top_pos
  have := P.n_pos
  have := P.total_pos
  have := P.term_pos 0
  have hfact := Nat.factorial_pos P.n
  have hl := log_le_log (by positivity) hi
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow, log_pow] at hl
  unfold ht
  linarith

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma enhanced_mass :
    (P.n:ℝ) * (P.ht - log P.n) + log (P.term 0) ≤ ∑ p ∈ P.base, P.wt p := by
  have h : log P.total ≤
      (∑ p ∈ P.base, P.wt p) + log P.n.factorial := by
    rw [← log_primeFactors P.total_pos]
    refine le_trans ?_ (add_le_add le_rfl
      (log_primes_le (Nat.factorial_pos P.n) P.base))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hd : (P.total.factorization p:ℝ) ≤ (P.e p:ℝ) + P.n.factorial.factorization p := by
      exact_mod_cast P.delete_bound hp
    simpa only [wt,mass, add_mul] using mul_le_mul_of_nonneg_right hd (log_natCast_nonneg p)
  linarith only [h,P.enhanced_total]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def loadAt (i : ℕ) := ∑ p ∈ P.base, if P.idx p = i then P.wt p else 0

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma pay_zero : P.loadAt 0 ≤ log (P.term 0) := by
  apply le_trans _ (log_primes_le (P.term_pos 0) P.base)
  apply sum_le_sum
  intro p _
  split
  · next h => simp only [wt,e,h];exact le_rfl
  · exact Step672.mass_nonneg ..

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma load_sum (f : ℕ → ℝ) :
    (∑ i ∈ range (P.n+1), f i*P.loadAt i) = ∑ p ∈ P.base, f (P.idx p)*P.wt p := by
  simp only [loadAt,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (P.idx_le p)))]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma tail_mass : (P.n:ℝ)*(P.ht-log P.n) ≤ ∑ i ∈ range P.n, P.loadAt (i+1) := by
  have e := P.load_sum (fun _ => 1)
  simp only [one_mul] at e
  rw [sum_range_succ'] at e
  linarith only [P.enhanced_mass,P.pay_zero,e]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
theorem weighted_mass (hn : 10 ≤ P.n) :
    (1.2*P.n-0.02)*P.ht - (21/16)*P.n*log P.n ≤
      ∑ p ∈ P.base, (1+bonus P.n (P.idx p))*P.wt p := by
  have h : ∑ i ∈ range P.n, (5/16-bonus P.n (i+1))*P.loadAt (i+1) ≤
      ∑ i ∈ range P.n, (5/16-bonus P.n (i+1))*P.ht := by
    refine sum_le_sum ?_
    intro i hi
    have le := Nat.succ_le_of_lt (mem_range.mp hi)
    exact mul_le_mul_of_nonneg_left (P.wt_at _ le)
      (sub_nonneg.mpr (bonus_bounds P.n_pos le).2)
  have eq := P.load_sum (bonus P.n)
  rw [sum_range_succ'] at eq
  have l := bonus_sum _ hn
  rw [sum_range_succ'] at l
  have z : bonus P.n 0 = 0 := by simp [bonus,sag]
  rw [z,zero_mul,add_zero] at eq
  rw [z,add_zero] at l
  simp only [sub_mul,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,←sum_mul] at h
  simp only [add_mul,one_mul,sum_add_distrib]
  rw [←eq]
  linarith only [h,P.tail_mass,P.lower_mass,mul_le_mul_of_nonneg_right l P.ht_pos.le]

end AP
end Next672
end

end
