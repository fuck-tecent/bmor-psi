import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SFlags
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SLcmEst

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open Finset OAI.NumberTheory.Beal.Cyclic
open scoped Classical

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma deposits_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (m : ℕ) :
    ∑ p ∈ S, deposit m p ≤ Chebyshev.theta m := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  simp only [deposit,← Finset.sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hs,hl⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl,hS p hs⟩
  · exact fun p _ _ => log_natCast_nonneg p

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log4_upper : log 4 < 1.4 := by
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
  norm_num
  linarith [log_two_lt_d9]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma logn_lower {n : ℕ} (hn : 34 ≤ n) : 3.4 < log (n:ℝ) := by
  have h : (2:ℝ)^5 ≤ n := by norm_num; exact_mod_cast (show 32 ≤ n by omega)
  apply lt_of_lt_of_le _ (log_le_log (by norm_num) h)
  rw [log_pow]
  norm_num
  linarith [log_two_gt_d9]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma unique_target {z : Fin 2 → Gauss} (hz : z ≠ 0) {i j : ℕ}
    (hi : z 0 = -(i:Gauss)*z 1) (hj : z 0 = -(j:Gauss)*z 1) : i=j := by
  have hne : z 1 ≠ 0 := by
    intro h
    have h0 : z 0 = 0 := by rw [hi,h,mul_zero]
    apply hz
    funext x
    fin_cases x <;> simp [h,h0]
  exact_mod_cast (neg_injective (mul_right_cancel₀ hne (hi.symm.trans hj)))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma target_exists (z : Fin 2 → Gauss) (hz : z ≠ 0) (n : ℕ) :
    ∃ i ≤ n, ∀ j ≤ n, z 0 = -(j:Gauss)*z 1 → j = i := by
  by_cases h : ∃ i ≤ n, z 0 = -(i:Gauss)*z 1
  · obtain ⟨i,hi,hz'⟩ := h
    exact ⟨i,hi,fun j _ hj => unique_target hz hj hz'⟩
  · exact ⟨0,Nat.zero_le _,fun j hj hj' => (h ⟨j,hj,hj'⟩).elim⟩

namespace AP
variable (P : AP)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma sign_bound (b : Bool) {q : ℕ} (hw : P.IsPower q) (hq : 2 ≤ q)
    (z : Fin 2 → Gauss) (i : ℕ)
    (htgt : ∀ j ≤ P.n, z 0 = -(j:Gauss)*z 1 → j = i)
    (p : ℕ) (hp : p ∈ P.base) :
    P.wt p - deposit P.n p - 2*(if P.idx p = i then P.wt p else 0) ≤
      if (P.mark b p).cross z = 0 then -(P.mark b p).w/2 else (P.mark b p).w/2 := by
  have hw0 := P.wt_nonneg p
  have h0 := deposit_nonneg P.n p
  have hm : 0 ≤ (if P.idx p = i then P.wt p else 0) := by split <;> linarith
  by_cases h : 2 ≤ P.e p
  · have eq : P.mark b p = active b p (P.e p) (P.idx p) := ite_eq_left ⟨hp,h⟩
    rw [eq]
    by_cases hcr : (active b p (P.e p) (P.idx p)).cross z = 0
    · rw [ite_eq_left hcr]
      have he : P.idx p = i := by
        apply htgt _ (P.idx_le p)
        simp [active,Flag.cross,Flag.α] at hcr
        linear_combination -hcr
      rw [ite_eq_left he]
      change _ ≤ -(2*P.wt p)/2
      linarith
    · rw [ite_eq_right hcr]
      change _ ≤ (2*P.wt p)/2
      linarith
  · have he : P.e p = 1 := by have := P.e_pos hp; omega
    have hl : deposit P.n p = P.wt p := by
      have hp' : p ≤ P.n := P.primary_small hw hp (by omega)
      simp [deposit,hp',wt,he,mass]
    have hw' : (P.mark b p).w = 0 := by simp [mark,h,idle]
    simp only [hw',hl, neg_zero, zero_div, ite_self]
    linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma stable_lower (hL : 2*log P.n ≤ P.ht) :
    (P.n:ℝ) ≤ (P.n:ℝ)*(P.ht-log P.n) - Chebyshev.theta P.n - 2*P.ht := by
  have hn : (34:ℝ) ≤ P.n := by exact_mod_cast P.hn
  have h1 := Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ P.n by positivity)
  have h2 := mul_le_mul_of_nonneg_left hL (show 0 ≤ (P.n:ℝ)-2 by linarith)
  have h3 := mul_le_mul_of_nonneg_left (logn_lower P.hn).le (show 0 ≤ (P.n:ℝ)-4 by linarith)
  have h4 := mul_le_mul_of_nonneg_right log4_upper.le (show 0 ≤ (P.n:ℝ) by positivity)
  linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem balanced (b : Bool) {q : ℕ} (hw : P.IsPower q) (hq : 2 ≤ q) (hb : P.BigFactor) :
    Balanced (freq (limitT b P.n) (limit_gt b P.hn)) P.base (P.mark b) := by
  refine ⟨P.n, ?_, ?_⟩
  · simp only [Band.width, freq, one_div,inv_inv,inv_one]
    linarith [(limit_bounds b P.hn).2]
  intro z hz
  obtain ⟨i,hi,htgt⟩ := target_exists z hz P.n
  have hs := sum_le_sum (s:=P.base) (P.sign_bound b hw hq z i htgt)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum] at hs
  apply le_trans _ hs
  linarith only [P.lower_mass, deposits_le _ P.prime P.n, P.wt_at i hi,
    P.stable_lower (P.ht_ge_two hw hb hq)]

end AP
end Step672
end

end

section

noncomputable section
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open Finset OAI.NumberTheory.Beal.Cyclic

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def saving (b : Bool) : ℝ := if b then 0.48 else 0.30
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def smallCost (b : Bool) : ℝ := if b then 0.7 else 1

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma saving_ge (b : Bool) : 0 ≤ saving b := by cases b <;> norm_num [saving]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma scale_bound (b : Bool) {n : ℕ} (hn : 34 ≤ n) :
    2*log (limitT b n) - log ((n:ℝ)/2) -
      2*(eulerMascheroniConstant + log (2*π)) ≤ -2*saving b := by
  have ht : 0 < rate b := by linarith [(rate_bounds b).1]
  unfold limitT
  rw [log_mul ht.ne' (by positivity), log_sqrt (by positivity),
    log_div (by positivity) (by norm_num)]
  cases b
  · simp only [rate,saving,Bool.false_eq_true,ite_false]
    linarith [log163,log_two_lt_d9,gamma_lower]
  · simp only [rate,saving,ite_true]
    linarith [log92,log_two_lt_d9,gamma_lower]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma comparison_fee {T : ℝ} (ht : 1 < T) :
    (T-1)*(T/(T-1)*log T - log (T-1)) ≤ log T+1 := by
  have hp := sub_pos.mpr ht
  have ht' : 0 < T := by linarith
  have h := log_le_sub_one_of_pos (div_pos ht' hp)
  rw [log_div ht'.ne' hp.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne'] at h'
  rw [mul_sub, ← mul_assoc,mul_div_cancel₀ _ hp.ne']
  linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma rhs_estimate (b : Bool) {n : ℕ} (hn : 34 ≤ n) (L : ℝ) :
    let T := limitT b n
    let I := freq T (limit_gt b hn)
    I.width * (2*L - log ((n:ℝ)/2) + 2*I.len + 4*theta I) ≤
      2*((T-1)*(L-saving b) + log n + 1) := by
  let T := limitT b n
  let I := freq T (limit_gt b hn)
  have ht : 1 < T := limit_gt b hn
  have hle : log T ≤ log n :=
    log_le_log (by linarith) (limit_bounds b hn).2.le
  have hw : I.width = T-1 := by simp [I,Band.width,freq]
  have hl : I.len = log T := by simp [I,Band.len,freq]
  have hθ : 4 * theta I =
      2*(T/(T-1)*log T-log (T-1) - (eulerMascheroniConstant+log (2*π))) := by
    have hlog : log (2*π*exp 1) = log (2*π) + 1 := by
      rw [log_mul (by positivity) (by positivity), log_exp]
    simp only [theta,I,freq,one_div,inv_inv,hlog]
    ring
  change I.width * (2*L - _ + 2*I.len + 4*theta I) ≤ _
  rw [hw, hl, hθ]
  have h := mul_le_mul_of_nonneg_left (scale_bound b hn) (sub_pos.mpr ht).le
  unfold T at *
  linarith only [h, hle, comparison_fee ht]

namespace AP
variable (P : AP)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def cost (b : Bool) := ∑ p ∈ P.base, loss b P.n p

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma total_cost (b : Bool) : P.cost b ≤ log 4 * P.n := by
  have ht := Chebyshev.theta_le_log4_mul_x (show 0 ≤ (P.n:ℝ) by positivity)
  have hd := deposits_le _ P.prime P.n
  cases b
  · simpa only [cost,loss,Bool.false_eq_true,ite_false] using hd.trans ht
  have hl : ((P.n/2:ℕ):ℝ) ≤ (P.n:ℝ) := by exact_mod_cast (show P.n/2 ≤ P.n by omega)
  have hd' := (deposits_le _ P.prime (P.n/2)).trans (Chebyshev.theta_mono hl)
  simp only [cost,loss,ite_true,sum_add_distrib,←mul_sum]
  linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma small_cost (b : Bool) (hn : P.n ≤ 255) : P.cost b ≤ smallCost b * P.n := by
  have hd := (deposits_le _ P.prime P.n).trans (theta256 hn)
  cases b
  · simpa [cost,loss,smallCost] using hd
  have hd' := (deposits_le _ P.prime (P.n/2)).trans (theta256 (by omega))
  have hl : 2*((P.n/2:ℕ):ℝ) ≤ (P.n:ℝ) := by exact_mod_cast (show 2*(P.n/2) ≤ P.n by omega)
  simp only [cost,loss,smallCost,ite_true,sum_add_distrib,←mul_sum]
  linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem necessary (hsi : SpectralInequality)
    (b : Bool) {q : ℕ} (hw : P.IsPower q) (hq : 2 ≤ q) (hb : P.BigFactor)
    (ho : b = true → 3 ≤ q) :
    P.n * (P.ht - log P.n) - P.cost b ≤
    (limitT b P.n - 1)*(P.ht - saving b) + log P.n + 1 := by
  let I := freq (limitT b P.n) (limit_gt b P.hn)
  have hl := sum_le_sum (s:=P.base) (P.local_gain b hw hq ho)
  rw [← mul_sum, sum_sub_distrib] at hl
  have hh := frame_spectral hsi P.a P.d P.n P.hd (by have := P.hn; omega) P.cop
    I P.base (P.mark b) P.prime (P.mark_null b) (P.balanced b hw hq hb) (P.mark_fits b)
  rw [← P.cast_top] at hh
  have h := (hl.trans hh).trans (rhs_estimate b P.hn P.ht)
  exact le_trans (sub_le_sub P.lower_mass le_rfl) (le_of_mul_le_mul_left h (by norm_num))

end AP
end Step672
end

end
