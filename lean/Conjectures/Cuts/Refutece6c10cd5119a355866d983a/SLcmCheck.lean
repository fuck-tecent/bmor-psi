import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SPower
import Mathlib.NumberTheory.Bertrand
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SDeletion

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

open Finset

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma factorial_split (n : ℕ) (hn : 0 < n) :
    ∃ c m : ℕ, 0 < c ∧ c ≤ n*2^n ∧ n.factorial = c*m.factorial^2 := by
  let m := n/2
  have hm : m+m = n ∨ m+m+1 = n := by unfold m; omega
  have hh : (m+m).factorial = (m+m).choose m * m.factorial^2 := by
    rw [sq,← mul_assoc,Nat.add_choose_mul_factorial_mul_factorial]
  rcases hm with h|h
  · refine ⟨(m+m).choose m,m,Nat.choose_pos (by omega),?_,h ▸ hh⟩
    exact (Nat.choose_le_two_pow _ _).trans (by rw [h]; exact Nat.le_mul_of_pos_left _ hn)
  · refine ⟨n * (m+m).choose m,m, Nat.mul_pos hn (Nat.choose_pos (by omega)), ?_,?_⟩
    · exact Nat.mul_le_mul_left n ((Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    rw [← h,Nat.factorial_succ, hh, mul_assoc]

namespace AP
variable (P : AP)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma half_in_lcm {p : ℕ} (hp : p ∈ P.base) :
    P.e p / 2 ≤ (Nat.lcmUpto P.top.sqrt).factorization p := by
  have pr := P.prime _ hp
  rw [Nat.factorization_lcmUpto _ pr]
  apply Nat.le_log_of_pow_le pr.one_lt
  rw [Nat.le_sqrt, ← pow_add]
  exact (Nat.pow_le_pow_right pr.pos (by omega)).trans (P.prime_power_le p)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem parity_bound (hw : P.IsPower 2) :
    P.total ≤ P.n.factorial * (P.n * 2^P.n) * (Nat.lcmUpto P.top.sqrt)^2 := by
  obtain ⟨c,m,hc,hcl,hfac⟩ := factorial_split P.n P.n_pos
  have hf := Nat.factorial_pos P.n
  have hl := Nat.lcmUpto_pos P.top.sqrt
  have hdiv : P.total ∣ P.n.factorial * c * (Nat.lcmUpto P.top.sqrt)^2 := by
    refine (Nat.factorization_le_iff_dvd P.total_pos.ne' (by positivity)).mp ?_
    intro p
    by_cases hp : p ∈ P.base
    · obtain ⟨y,hy⟩ := hw
      have hv : P.total.factorization p = 2 * y.factorization p := by
        rw [hy,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      have hm := Nat.factorial_ne_zero m
      have hc' : P.n.factorial.factorization p = c.factorization p + 2 * m.factorial.factorization p := by
        rw [hfac,Nat.factorization_mul hc.ne' (by positivity),Finsupp.add_apply,
          Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.factorization_mul hf.ne' hc.ne',Finsupp.add_apply,Nat.factorization_pow,
        Finsupp.smul_apply,smul_eq_mul]
      have := P.delete_bound hp
      have := P.half_in_lcm hp
      omega
    · have h0 : P.total.factorization p = 0 := by
        by_contra h
        exact hp (by rw [base,← Nat.support_factorization,Finsupp.mem_support_iff];exact h)
      rw [h0]; exact Nat.zero_le _
  exact (Nat.le_of_dvd (by positivity) hdiv).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcl))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma square_log_bound (hw : P.IsPower 2) :
    log P.total ≤ log P.n.factorial + log P.n + (P.n:ℝ)*log 2 +
      2*log (Nat.lcmUpto P.top.sqrt) := by
  have hh := log_le_log (show (0:ℝ) < P.total by exact_mod_cast P.total_pos)
    (Nat.cast_le (α:=ℝ) |>.mpr (P.parity_bound hw))
  have := P.n_pos
  have := Nat.factorial_pos P.n
  have := Nat.lcmUpto_pos P.top.sqrt
  push_cast at hh
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow,log_pow] at hh
  norm_num at hh
  linarith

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

open Finset

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma prime_card_bound {n : ℕ} (hn : 34 ≤ n) : 3 * (Nat.primesLE n).card ≤ n := by
  by_cases h : 60 ≤ n
  · rw [Nat.primesLE_card_eq_primeCounting]
    have b := Nat.primeCounting_add_le (a:=6) (k:=60) (by decide) (by decide) (n-60)
    rw [Nat.add_sub_of_le h, show Nat.primeCounting 60 = 17 by decide +kernel,
      show Nat.totient 6 = 2 by decide +kernel] at b
    omega
  · have hf : ∀ m : Fin 60, 34 ≤ (m:ℕ) → 3 * (Nat.primesLE m).card ≤ (m:ℕ) := by
      decide +kernel
    exact hf ⟨n,by omega⟩ hn

namespace AP
variable (P : AP)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma card_small (hb : ¬P.BigFactor) : 3*P.base.card ≤ P.n := by
  refine le_trans (Nat.mul_le_mul_left 3 (card_le_card ?_)) (prime_card_bound P.hn)
  exact fun p hp => Nat.mem_primesLE.mpr ⟨le_of_not_gt (fun h => hb ⟨p,hp,h⟩),P.prime p hp⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma top_small (hb : ¬P.BigFactor) : P.top^2 ≤ P.n^3 := by
  have hn : (0:ℝ) < P.n := by exact_mod_cast P.n_pos
  have hh : (3:ℝ)*P.base.card ≤ P.n := by exact_mod_cast P.card_small hb
  have hl : (2:ℝ)*P.ht ≤ 3*log P.n := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [P.card_lower,mul_le_mul_of_nonneg_right hh P.ht_pos.le]
  have htop := P.top_pos
  have h : (P.top:ℝ)^2 ≤ (P.n:ℝ)^3 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    norm_num
    exact hl
  exact_mod_cast h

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

open Finset
namespace AP
variable (P : AP)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma term_in_total {p i : ℕ} (hp : p.Prime) (hi : i ≤ P.n)
    (h : p ∣ P.term i) : p ∈ P.base :=
  P.mem_base.mpr ⟨hp, h.trans (dvd_prod_of_mem P.term (mem_range.mpr (by omega)))⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma represented {p : ℕ} (hp : p.Prime) (hn : p ≤ P.n) (hd : ¬ p ∣ P.d) :
    p ∈ P.base := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let u := ZMod.unitOfCoprime P.d (hp.coprime_iff_not_dvd.mpr hd).symm
  let i := (-(P.a : ZMod p) * (↑u⁻¹ : ZMod p))
  refine P.term_in_total hp (i.val_lt.le.trans hn) ?_
  rw [← ZMod.natCast_eq_zero_iff, term,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  have he : (P.d : ZMod p) = ↑u := (ZMod.coe_unitOfCoprime _ _).symm
  rw [he]
  simp [i, mul_assoc]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem big_odd {q : ℕ} (hw : P.IsPower q) (hq : 3 ≤ q) : P.BigFactor := by
  by_contra hb
  have hn := P.hn
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (P.n/2) (by omega)
  have hp' : p ≤ P.n := by omega
  have htop : p^2 ≤ P.top := by
    by_cases hd : p ∣ P.d
    · have h := Nat.le_of_dvd P.hd hd
      unfold top term
      nlinarith [Nat.mul_le_mul hp' h]
    have h := P.represented hp hp' hd
    have he : 2 ≤ P.e p := by
      have h0 := P.e_pos h
      by_contra! he
      have := P.single_small hw h hq (by omega)
      omega
    exact (Nat.pow_le_pow_right hp.pos he).trans (P.prime_power_le _)
  have he : P.n^2 ≤ 4*P.top := by nlinarith [Nat.pow_le_pow_left (show P.n ≤ 2*p by omega) 2]
  have hf := Nat.pow_le_pow_left he 2
  nlinarith only [hf,P.top_small hb,
    mul_lt_mul_of_pos_right (show 16 < P.n by omega) (pow_pos P.n_pos 3)]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma total_one (hd : P.d = 1) : P.total = P.a.ascFactorial (P.n+1) := by
  simp [total,term,hd,Nat.ascFactorial_eq_prod_range]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma first_large (hd : P.d = 1) (hw : P.IsPower 2) : P.n < P.a := by
  by_contra! ha
  have hn := P.hn
  have ha' := P.ha
  have htop : P.top = P.a + P.n := by simp [top,term,hd]
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (P.top/2) (by omega)
  have hmem := P.term_in_total hp (show p - P.a ≤ P.n by omega)
    (by rw [term,hd,mul_one,Nat.add_sub_of_le (by omega : P.a ≤ p)])
  have hdiv : P.total ∣ P.top.factorial := by
    rw [P.total_one hd]
    refine ⟨(P.a-1).factorial,?_⟩
    have hh := Nat.factorial_mul_ascFactorial (P.a-1) (P.n+1)
    rw [show P.a-1+1 = P.a by omega, show P.a-1+(P.n+1) = P.top by omega, mul_comm] at hh
    exact hh.symm
  have hle := (Nat.factorization_le_iff_dvd P.total_pos.ne' (Nat.factorial_ne_zero P.top)).mpr hdiv p
  have h3 : 2 ≤ P.top.factorial.factorization p := (P.vf_lower hw hmem).trans hle
  have h4 : P.top < p^2 := by nlinarith [hp.two_le,show P.top < 2*p by omega]
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow P.top_pos.ne' h4),
    show Ico (1:ℕ) 2 = {1} by decide, sum_singleton,pow_one] at h3
  exact (Nat.div_lt_iff_lt_mul hp.pos |>.mpr (by omega : P.top < 2*p)).not_ge h3

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma first_large_two (hd : P.d = 2) (hb : ¬ P.BigFactor) : P.n < P.a := by
  by_contra! ha
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul P.n P.n_pos.ne'
  have hn := P.hn
  have he := Nat.odd_iff.mp (Nat.coprime_two_right.mp (hd ▸ P.cop))
  have he' := hp.eq_two_or_odd
  have hmem := P.term_in_total hp (show (p-P.a)/2 ≤ P.n by omega)
    (by rw [term,hd,show P.a+(p-P.a)/2*2 = p by omega])
  exact hb ⟨p,hmem,h1⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma square_min_total (hw : P.IsPower 2) (hb : ¬P.BigFactor) :
    P.n.factorial * 3^P.n ≤ P.total := by
  by_cases hd : P.d = 1
  · have h := P.first_large hd hw
    have h0 : 4^P.n ≤ P.n * (P.n+P.n).choose P.n :=
      by simpa only [Nat.centralBinom,two_mul] using
        (Nat.four_pow_lt_mul_centralBinom P.n (by linarith [P.hn])).le
    have hh : (P.n+1).ascFactorial P.n ≤ P.a.ascFactorial P.n := by
      rw [Nat.ascFactorial_eq_prod_range,Nat.ascFactorial_eq_prod_range]
      exact prod_le_prod (fun i _ => Nat.add_le_add_right h _)
    rw [P.total_one hd,Nat.ascFactorial_succ]
    calc
      _ ≤ P.n.factorial * (P.n * (P.n+P.n).choose P.n) :=
        Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by decide : 3 ≤ 4) _).trans h0)
      _ = P.n * (P.n+1).ascFactorial P.n := by rw [Nat.ascFactorial_eq_factorial_mul_choose]; ring
      _ ≤ _ := Nat.mul_le_mul (by omega) hh
  have htop : 3 * P.n ≤ P.top := by
    unfold top term
    by_cases hd' : P.d = 2
    · have := P.first_large_two hd' hb; rw [hd']; omega
    nlinarith [Nat.mul_le_mul_left P.n (show 3 ≤ P.d by have := P.hd; omega)]
  apply le_of_mul_le_mul_left _ (pow_pos P.n_pos P.n)
  apply le_trans _ P.elementary_product
  have h1 := Nat.mul_le_mul_left P.n.factorial (Nat.pow_le_pow_left htop P.n)
  rw [mul_pow] at h1
  convert h1 using 1
  ring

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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma lcm_small : ∀ m : Fin 185, Nat.lcmUpto m * 6^(m:ℕ) ≤ 17^(m:ℕ) := by
  decide +kernel

end Step672
end

end
