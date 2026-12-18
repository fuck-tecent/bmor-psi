import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.BonusMass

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

open Step672 (Gauss focus FitsFocus Balanced target_exists deposits_le)
open Tier
namespace AP
variable (P : AP)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def idle : Flag where
  mat := !![(P.a:ℤ), P.d; -P.a.gcdB P.d, P.a.gcdA P.d]
  det := by
    have h := Nat.gcd_eq_gcd_ab P.a P.d
    rw [P.cop.gcd_eq_one, Nat.cast_one] at h
    simp [Matrix.det_fin_two,sub_eq_add_neg,h.symm]
  w := 0
  c := 0
  d := 0
  w_nonneg := le_rfl
  c_nonneg := le_rfl
  d_le := le_rfl

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def mark (b : Tier) (p : ℕ) : Flag :=
  if p ∈ P.base ∧ 2 ≤ P.e p then active b p (P.e p) (P.idx p) else P.idle

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma mark_null (b : Tier) (p : ℕ) (hp : p ∉ P.base) : (P.mark b p).Null := by
  simp [mark,hp,Flag.Null,idle]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def prim : Fin 2 → Gauss := ![(P.a:Gauss),(P.d:Gauss)]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma prim_smul :
    (fun i => (focus Gauss P.a P.d P.n i : Gauss)) = (P.n:Gauss) • P.prim := by
  funext i
  fin_cases i <;> simp [focus,prim]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma idle_fits (v : FinPlace Gauss) : P.idle.Fits v P.prim := by
  have h : P.prim = fun i => (1:Gauss)*P.idle.α i + (0:Gauss)*P.idle.β i := by
    funext i
    fin_cases i <;> simp [prim,idle,Flag.α]
  rw [h, Flag.Fits, Flag.slope, Flag.pivot_coords, Flag.cross_coords]
  simp [idle,JBound.zero]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma active_fits (b : Tier) (v : FinPlace Gauss) (hp : v.resPrime.val ∈ P.base)
    (he : 2 ≤ P.e v.resPrime.val) :
    (active b v.resPrime.val (P.e v.resPrime.val) (P.idx v.resPrime.val)).Fits v P.prim := by
  let p := v.resPrime.val
  let i := P.idx p
  let F := active b p (P.e p) i
  have hd : (P.d:Gauss) ≠ 0 := by exact_mod_cast P.hd.ne'
  have hpiv : F.pivot P.prim = P.d := by simp [F,active,Flag.pivot,Flag.β,prim]
  have hcr : F.cross P.prim = -(P.term i:Gauss) := by
    simp [F,active,Flag.cross,Flag.α,prim,term]
    ring
  have hsl : F.slope P.prim = -(P.term i:Gauss)/P.d := by rw [Flag.slope,hpiv,hcr]
  have hpl : 0 < log (p:ℝ) := log_pos (by exact_mod_cast (P.prime p hp).one_lt)
  let _inst : Fact p.Prime := ⟨P.prime p hp⟩
  have hval := ((JExact.natCast (p:=p) (P.term_pos i).ne').neg.div_loss
    (JExact.natCast (p:=p) P.hd.ne')).bound
  rw [padicValNat.eq_zero_of_not_dvd (P.not_dvd_step hp), Nat.cast_zero, sub_zero,
    ← Nat.factorization_def _ (P.prime p hp)] at hval
  change F.Fits v P.prim
  rw [Flag.Fits,hpiv,hsl,map_div₀,map_neg,map_natCast,map_natCast]
  refine ⟨hd, ?_⟩
  apply hval.mono
  · change (P.e p:ℝ)*log p/log p ≤ (P.e p:ℝ)
    rw [mul_div_cancel_right₀ _ hpl.ne']
  · change (P.e p:ℝ)*log p*depth b (P.e p)/log p ≤ (P.e p:ℝ)-1
    rw [mul_right_comm,mul_div_cancel_right₀ _ hpl.ne']
    exact depth_le b he

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma mark_fits (b : Tier) : FitsFocus P.a P.d P.n (P.mark b) := by
  intro v
  rw [P.prim_smul]
  apply Flag.Fits.smul _ (by exact_mod_cast P.n_pos.ne')
  unfold mark
  split
  · next h => exact P.active_fits b v h.1 h.2
  · exact P.idle_fits v

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma sign_bound (b : Tier) {q : ℕ} (hw : P.IsPower q) (hq : 2 ≤ q)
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

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma stable_lower (hn : 12 ≤ P.n) (hn' : P.n≤255) (hL : 2*log P.n ≤ P.ht) (h9 : 9 ≤ P.ht) :
    2*(P.n:ℝ) ≤ (P.n:ℝ)*(P.ht-log P.n) - Chebyshev.theta P.n - 2*P.ht := by
  have h : (12:ℝ) ≤ P.n := by exact_mod_cast hn
  have h1 := Step672.theta256 hn'
  have h2 := mul_le_mul_of_nonneg_left hL (show 0 ≤ (P.n:ℝ) by positivity)
  have h3 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ (P.n:ℝ)-4 by linarith)
  linarith

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem balanced (b : Tier) {q : ℕ} (hw : P.IsPower q) (hq : 2 ≤ q) (hb : P.BigFactor)
    (hn : 12≤P.n) (hn' : P.n≤255) (h9 : 9≤P.ht) :
    Balanced (freq (b.window P.n) (b.window_gt (by omega))) P.base (P.mark b) := by
  refine ⟨2*P.n, ?_, ?_⟩
  · simp only [Band.width, freq, one_div,inv_inv,inv_one]
    linarith [(window_bounds b (show 10≤P.n by omega)).2]
  intro z hz
  obtain ⟨i,hi,htgt⟩ := target_exists z hz P.n
  have hs := sum_le_sum (s:=P.base) (P.sign_bound b hw hq z i htgt)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum] at hs
  apply le_trans _ hs
  linarith only [P.lower_mass, deposits_le _ P.prime P.n, P.wt_at i hi,
    P.stable_lower hn hn' (P.ht_ge_two hw hb hq) h9]

end AP
end Next672
end

end

section

noncomputable section
namespace Next672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open OAI.NumberTheory.Beal.Cyclic
open scoped Matrix BigOperators Classical
open Finset
open Step672 (mass mass_nonneg deposit deposit_nonneg metric size metric_det size_pos)

open Tier

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma charge_total (b : Tier) (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : n≤255) : ∑ p ∈ S, b.charge n p ≤ b.cost*n := by
  have de (m : ℕ) (hm : m≤n) := (Step672.deposits_le S pr m).trans (Step672.theta256 (hm.trans hn))
  have h2 : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2)≤n by omega)
  have h4 : 4*((n/4:ℕ):ℝ) ≤ n := by exact_mod_cast (show 4*(n/4)≤n by omega)
  cases b <;> simp only [charge,cost,sum_add_distrib,←mul_sum] <;>
    linarith only [h2,h4,de n le_rfl,de (n/2) (by omega),de (n/4) (by omega)]

namespace AP
variable (P : AP)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma single_quarter {p q : ℕ} (hw : P.IsPower q) (hq : 5 ≤ q)
    (hn : 12 ≤ P.n) (hp : p ∈ P.base) (h : P.e p=1) : 4*p ≤ P.n := by
  by_contra! e
  have pp : 4 ≤ p := by omega
  have pr := P.prime _ hp
  have u : P.n < p^2 := by nlinarith
  have f : P.n.factorial.factorization p ≤ 3 := by
    rw [Nat.factorization_factorial pr (Nat.log_lt_of_lt_pow P.n_pos.ne' u),
      show Ico (1:ℕ) 2 = {1} by decide,sum_singleton,pow_one]
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pr.pos).mpr e)
  have := P.delete_bound hp
  have := P.vf_lower hw hp
  omega

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma idle_cost (b : Tier) {p q : ℕ} (hw : P.IsPower q) (hq : b.bound≤q)
    (hn : 12 ≤ P.n) (hp : p ∈ P.base) (h : P.e p=1) :
    (1+bonus P.n (P.idx p))*P.wt p ≤ b.charge P.n p := by
  have hz := log_natCast_nonneg p
  have pl := P.primary_small hw hp (by have := b.two; omega)
  have h₁ : deposit P.n p = log p := ite_eq_left pl
  have h₂ := mul_le_mul_of_nonneg_right (bonus_bounds P.n_pos (P.idx_le p)).2 hz
  rw [wt,h,mass,Nat.cast_one,one_mul]
  cases b
  · rw [charge,h₁]
    linarith
  · have le := P.single_small hw hp hq h
    have t : deposit (P.n/2) p = log p := ite_eq_left (by omega)
    rw [charge,h₁,t];linarith
  · have le := P.single_quarter hw hq hn hp h
    have t : deposit (P.n/2) p = log p := ite_eq_left (by omega)
    have v : deposit (P.n/4) p = log p := ite_eq_left (by omega)
    rw [charge,h₁,t,v];linarith

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma active_cost (b : Tier) {p q : ℕ} (hw : P.IsPower q) (hq : b.bound≤q)
    (hp : p ∈ P.base) (h : 2 ≤ P.e p) :
    P.wt p*log (b.feeRatio (P.e p)) ≤ b.charge P.n p := by
  have l := log_natCast_nonneg p
  by_cases ge : b.bound ≤ P.e p
  · have e : b.feeRatio (P.e p)=1 := by
      cases b <;> simp only [bound,feeRatio] at * <;> (try split_ifs) <;> rfl
    rw [e,log_one,mul_zero]
    exact b.charge_nonneg _ _
  have pl := P.primary_small hw hp (by omega)
  have t : deposit P.n p = log p := ite_eq_left pl
  have tv := deposit_nonneg (P.n/4) p
  have tu := deposit_nonneg (P.n/2) p
  cases b with
  | sq => exact False.elim (ge h)
  | cb =>
    have e : P.e p=2 := by simp only [bound] at ge;omega
    have u : log (32/27) ≤ 0.2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32/27)]
    rw [charge,t,wt,mass,e,show Tier.cb.feeRatio 2=32/27 by simp [feeRatio]]
    norm_num
    linarith only [mul_le_mul_of_nonneg_left u l,tu]
  | hi =>
    simp only [bound] at ge
    rw [charge,t,wt,mass,feeRatio,ite_eq_right ge]
    by_cases hp3 : 3 ≤ P.e p
    · have e : (P.e p:ℝ) ≤ 4 := by exact_mod_cast (show P.e p≤4 by omega)
      have u : log (27/25) ≤ 0.08 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<27/25)]
      rw [ite_eq_left hp3]
      linarith only [mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ P.e p*log p),
        mul_le_mul_of_nonneg_right e l,tu,tv]
    · have ee : P.e p=2 := by omega
      have le : 2*p≤P.n := by
        by_contra! a
        have := P.factorial_lt_two (P.prime p hp) a
        have := P.delete_bound hp
        have := P.vf_lower hw hp
        simp only [bound] at hq
        omega
      have t' : deposit (P.n/2) p = log p := ite_eq_left (by omega)
      have u : log (32/25) ≤ 0.28 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32/25)]
      rw [t',ite_eq_right hp3,ee]
      norm_num
      linarith only [mul_le_mul_of_nonneg_left u l,tv]

end AP
end Next672
end

end
