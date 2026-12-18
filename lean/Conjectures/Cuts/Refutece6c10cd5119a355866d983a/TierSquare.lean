import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.TierPoint
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.TierBig
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.FeeBonus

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
open Real Finset

namespace AP
variable (P : AP)

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 100000 in
lemma minimal_height {q r m z : ℕ} (hw : P.IsPower q) (hb : P.BigFactor)
    (h : r≤q) (hr : 1≤ r) (hm : m≤P.n) (hz : 1≤z)
    (count : r*((range z).filter Nat.Prime).card ≤ (r-1)*m) :
    (r:ℝ)*log z ≤ P.ht := by
  have l : (r:ℝ)*log P.n < P.ht :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (log_natCast_nonneg _))
      (P.ht_gt hw hb (by omega))
  have v : (Nat.primesLE (z-1)).card < P.base.card := by
    rw [primes_eq _ hz]
    by_contra! b
    have e := (Nat.mul_le_mul_left r b).trans (count.trans (Nat.mul_le_mul_left _ hm))
    have f : (r:ℝ)*P.base.card ≤ (↑(r-1):ℝ)*P.n := by exact_mod_cast e
    rw [Nat.cast_sub hr,Nat.cast_one] at f
    have u₁ := mul_le_mul_of_nonneg_right f P.ht_pos.le
    have u₂ := mul_lt_mul_of_pos_left l (show (0:ℝ)<P.n by exact_mod_cast P.n_pos)
    have u₃ := mul_le_mul_of_nonneg_left P.card_lower (Nat.cast_nonneg (α:=ℝ) r)
    linarith only [u₁,u₂,u₃]
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (log_natCast_nonneg _))
      (P.rank_ht hw hb (by omega) hz v)

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 100000 in
theorem tier_odd {q : ℕ} (hw : P.IsPower q) (hu : P.n≤37)
    (cases : (3≤q ∧ 29≤P.n) ∨ (5≤q ∧ 16≤P.n) ∨ (7≤q ∧ 14≤P.n) ∨
      (11≤q ∧ 13≤P.n) ∨ (13≤q ∧ 12≤P.n)) : False := by
  have hb := P.big_tier hw (by omega) (by omega) hu
  have h109 : (P.n:ℝ) ≤ 109 := by exact_mod_cast (show P.n≤109 by omega)
  have z37 : 3.60 < log 37 := by
    convert Step672.lower 37 18 5 (by norm_num) (by norm_num) (by norm_num) using 1
    norm_num
  have z41 : 3.70 < log 41 := by
    convert Step672.lower 41 37 10 (by norm_num) (by norm_num) (by norm_num) using 1
    norm_num
  rcases cases with ⟨h,m⟩|⟨h,m⟩|⟨h,m⟩|⟨h,m⟩|⟨h,m⟩
  · have z := P.minimal_height (z:=71) hw hb h (by decide) m (by decide) (by decide +kernel)
    have z71 : 4.26 < log 71 := by
      convert Step672.lower 71 213 50 (by norm_num) (by norm_num) (by norm_num) using 1
      norm_num
    norm_num at z
    have hl : 12.78 ≤ P.ht := by linarith
    apply P.room .cb hw h hb (by omega) (by omega) (by linarith)
    have v : log 29 ≤ 3.375 := by
      convert (Step672.upper 29 27 8 (by norm_num) (by norm_num) (by norm_num)).le using 1
      norm_num
    apply tier_point (m:=29) (s:=5.38) (u:=5.39) (by norm_num) (by exact_mod_cast m) h109
      _ _ _ _ _ _ v _ _ _ _ hl <;> norm_num [Tier.rate,Tier.save,Tier.cost]
  · have z := P.minimal_height (z:=41) hw hb h (by decide) m (by decide) (by decide +kernel)
    norm_num at z
    have hl : 18.5 ≤ P.ht := by linarith
    apply P.room .hi hw h hb (by omega) (by omega) (by linarith)
    have v : log 16 ≤ 2.78 := by
      rw [show (16:ℝ)=2^4 by norm_num,log_pow];norm_num;linarith [log_two_lt_d9]
    apply tier_point (m:=16) (s:=4) (u:=4) (by norm_num) (by exact_mod_cast m) h109
      _ _ _ _ _ _ v _ _ _ _ hl <;> norm_num [Tier.rate,Tier.save,Tier.cost]
  · have z := P.minimal_height (z:=41) hw hb h (by decide) m (by decide) (by decide +kernel)
    norm_num at z
    have hl : 25.9 ≤ P.ht := by linarith
    apply P.room .hi hw (by change 5≤q;omega) hb (by omega) (by omega) (by linarith)
    have v : log 14 ≤ 2.64 := by
      convert (Step672.upper 14 66 25 (by norm_num) (by norm_num) (by norm_num)).le using 1
      norm_num
    apply tier_point (m:=14) (s:=3.74) (u:=3.75) (by norm_num) (by exact_mod_cast m) h109
      _ _ _ _ _ _ v _ _ _ _ hl <;> norm_num [Tier.rate,Tier.save,Tier.cost]
  · have z := P.minimal_height (z:=37) hw hb h (by decide) m (by decide) (by decide +kernel)
    norm_num at z
    have hl : 39.6 ≤ P.ht := by linarith
    apply P.room .hi hw (by change 5≤q;omega) hb (by omega) (by omega) (by linarith)
    have v : log 13 ≤ 2.60 := by
      convert (Step672.upper 13 13 5 (by norm_num) (by norm_num) (by norm_num)).le using 1
      norm_num
    apply tier_point (m:=13) (s:=3.60) (u:=3.61) (by norm_num) (by exact_mod_cast m) h109
      _ _ _ _ _ _ v _ _ _ _ hl <;> norm_num [Tier.rate,Tier.save,Tier.cost]
  · have z := P.minimal_height (z:=37) hw hb h (by decide) m (by decide) (by decide +kernel)
    norm_num at z
    have hl : 46.8 ≤ P.ht := by linarith
    apply P.room .hi hw (by change 5≤q;omega) hb (by omega) (by omega) (by linarith)
    have v : log 12 ≤ 2.485 := by
      rw [show (12:ℝ)=3*2^2 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
      norm_num
      linarith [log_two_lt_d9,log_three_lt_d9]
    apply tier_point (m:=12) (s:=3.46) (u:=3.465) (by norm_num) (by exact_mod_cast m) h109
      _ _ _ _ _ _ v _ _ _ _ hl <;> norm_num [Tier.rate,Tier.save,Tier.cost]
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

open Step672 (frame_spectral)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma square_charge (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : 85 ≤ n) (hu : n≤102) :
    ∑ p ∈ S, Tier.sq.charge n p ≤ 1.171*n := by
  have test : ∀ i : Fin 103, 85 ≤ i.val → (primorial i.val)^7 ≤ 2^(9*i.val) :=
    by decide +kernel
  have hi := test ⟨n,by omega⟩ hn
  have h : (primorial n:ℝ)^7 ≤ (2:ℝ)^(9*n) := by exact_mod_cast hi
  have hp : 0 < (primorial n:ℝ) := by exact_mod_cast primorial_pos n
  have he := log_le_log (by positivity) h
  rw [log_pow, log_pow] at he
  push_cast at he
  have u := Step672.deposits_le S pr n
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at u
  simp only [Tier.charge,←mul_sum]
  linarith only [u,he,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) n),
    Nat.cast_nonneg (α:=ℝ) n]

namespace AP
variable (P : AP)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem square_necessary (hw : P.IsPower 2) (hn0 : 85 ≤ P.n)
    (hb : P.BigFactor) (hu : P.n ≤ 102) (h9 : 9 ≤ P.ht) :
    (1.2*P.n-0.02)*P.ht - (21/16)*P.n*log P.n - 1.171*P.n ≤
      (Tier.sq.window P.n - 1)*(P.ht-Tier.sq.save) + log P.n/2 + 2.68 := by
  let b := Tier.sq
  have hq : b.bound ≤ 2 := le_rfl
  have hn : 12 ≤ P.n := by omega
  let I := freq (b.window P.n) (b.window_gt (by omega))
  have hl := sum_le_sum (s:=P.base) (P.local_tier b hw hq hn)
  rw [← mul_sum, sum_sub_distrib] at hl
  have hh := frame_spectral (@Spectral.inequality) P.a P.d P.n P.hd (by omega) P.cop
    I P.base (P.mark b) P.prime (P.mark_null b)
      (P.balanced b hw (b.two.trans hq) hb hn (by omega) h9) (P.mark_fits b)
  rw [← P.cast_top] at hh
  have h := (hl.trans hh).trans (spec_right b hn P.ht)
  exact le_trans (sub_le_sub (P.weighted_mass (by omega))
    (square_charge _ P.prime hn0 hu)) (le_of_mul_le_mul_left h (by norm_num))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma log85 : log 85 < 4.4445 := by
  have u := Step672.upper 85 40 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at u
  linarith

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma tier_square_ht (hw : P.IsPower 2) (hb : P.BigFactor)
    (hn : 85≤P.n) (hu : P.n≤109) : 10.9 ≤ P.ht := by
  let A : Step672.AP := ⟨P.a,P.d,P.n,P.ha,P.hd,by omega,P.cop⟩
  have w : A.IsPower 2 := hw
  have b : A.BigFactor := hb
  have lo : (85:ℝ)≤A.n := by exact_mod_cast (show 85≤A.n from hn)
  have hi : A.n ≤255 := le_trans (show A.n≤109 from hu) (by decide)
  have e := A.rank_start (r:=42) w b (by decide) (by have : 85≤A.n := hn;omega)
  have p := A.rank_ht (z:=191) w b (by decide) (by decide)
    (by rw [show (Nat.primesLE (191-1)).card=42 by decide +kernel];exact e)
  have h : 10.5 ≤ A.ht := by
    have z := Step672.lower 191 21 4 (by norm_num) (by norm_num) (by norm_num)
    norm_num at p z
    linarith
  have e' := A.rank_next (r:=49) (m:=85) (by norm_num) lo hi (by norm_num) h
    (by norm_num) (by norm_num; linarith [log85])
  have p' := A.rank_ht (z:=229) w b (by decide) (by decide)
    (by rw [show (Nat.primesLE (229-1)).card=49 by decide +kernel];exact e')
  have h' : 10.8 ≤ A.ht := by
    have z := Step672.lower 229 27 5 (by norm_num) (by norm_num) (by norm_num)
    norm_num at p' z
    linarith
  have e'' := A.rank_next (r:=50) (m:=85) (by norm_num) lo hi (by norm_num) h'
    (by norm_num) (by norm_num;linarith [log85])
  have p'' := A.rank_ht (z:=233) w b (by decide) (by decide)
    (by rw [show (Nat.primesLE (233-1)).card=50 by decide +kernel];exact e'')
  have z := Step672.lower 233 109 20 (by norm_num) (by norm_num) (by norm_num)
  norm_num at p'' z
  change 10.9 ≤ A.ht
  linarith

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem tier_square (hw : P.IsPower 2) (hn : 85 ≤ P.n) (hu : P.n ≤ 109) : False := by
  have hb := P.bigger_square hw (by omega) hu
  have ht := P.tier_square_ht hw hb hn hu
  by_cases lo : 100≤P.n
  · apply P.room .sq hw le_rfl hb (by omega) hu (by linarith)
    have v : log 100 ≤ 4.61 := by
      have z := Step672.upper 10 76 33 (by norm_num) (by norm_num) (by norm_num)
      rw [show (100:ℝ)=10^2 by norm_num,log_pow]
      norm_num at z ⊢
      linarith
    apply tier_point (m:=100) (s:=10) (u:=10) (by norm_num)
      (by exact_mod_cast lo) (by exact_mod_cast hu) _ _ _ _ _ _ v _ _ _ _ ht <;>
      norm_num [Tier.rate,Tier.save,Tier.cost]
  have t := P.square_necessary hw hn hb (by omega) (by linarith)
  apply t.not_gt
  apply tier_point (x:=P.n) (t:=Tier.sq.rate) (m:=85) (s:=9.21) (u:=9.22)
    (b:=Tier.sq.save) (c:=1.171) (by norm_num) (by exact_mod_cast hn)
    (by exact_mod_cast hu) _ _ _ _ _ _ log85.le _ _ _ _ ht <;>
      norm_num [Tier.rate,Tier.save]
end AP
end Next672
end

end
