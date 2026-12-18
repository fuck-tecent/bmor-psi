import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SGain
import Mathlib.NumberTheory.Chebyshev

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
open Step672 (mass mass_nonneg)
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open Finset

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
structure AP where
  a : ℕ
  d : ℕ
  n : ℕ
  ha : 0 < a
  hd : 0 < d
  hn : 3 ≤ n
  cop : a.Coprime d

namespace AP
variable (P : AP)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def term (i : ℕ) : ℕ := P.a + i*P.d
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def total : ℕ := ∏ i ∈ range (P.n + 1), P.term i
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def base : Finset ℕ := P.total.primeFactors
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def top : ℕ := P.term P.n
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def ht : ℝ := log P.top

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma n_pos : 0 < P.n := lt_of_lt_of_le (by norm_num) P.hn
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma term_pos (i : ℕ) : 0 < P.term i := by unfold term; have := P.ha; positivity
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma total_pos : 0 < P.total := prod_pos fun i _ => P.term_pos i
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma top_pos : 0 < P.top := P.term_pos _
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma cast_top : (P.top : ℝ) = (P.a:ℝ) + P.n*P.d := by simp [top, term]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma ht_pos : 0 < P.ht := by
  apply Real.log_pos
  exact_mod_cast (show 1 < P.top by unfold top term; nlinarith [P.hn,P.hd,P.ha])

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma term_le {i : ℕ} (hi : i ≤ P.n) : P.term i ≤ P.top :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma mem_base {p : ℕ} : p ∈ P.base ↔ p.Prime ∧ p ∣ P.total := by
  simp [base,Nat.mem_primeFactors,P.total_pos.ne']

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma prime (p : ℕ) (hp : p ∈ P.base) : p.Prime := (P.mem_base.mp hp).1

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma term_cop (i : ℕ) : (P.term i).Coprime P.d := by
  exact (Nat.coprime_add_mul_right_left _ _ _).mpr P.cop

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem pick (p : ℕ) :
    ∃ i ≤ P.n, ∀ j ≤ P.n, (P.term j).factorization p ≤ (P.term i).factorization p := by
  obtain ⟨i,hi,h⟩ := exists_max_image (range (P.n+1)) (fun i => (P.term i).factorization p)
    (nonempty_range_iff.mpr (Nat.succ_ne_zero P.n))
  exact ⟨i,by simpa using hi,fun j hj => h j (by simpa using hj)⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def idx (p : ℕ) := (P.pick p).choose
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def e (p : ℕ) := (P.term (P.idx p)).factorization p
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def wt (p : ℕ) := mass p (P.e p)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma wt_nonneg (p : ℕ) : 0 ≤ P.wt p := mass_nonneg _ _
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma idx_le (p : ℕ) : P.idx p ≤ P.n := (P.pick p).choose_spec.1
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma max_e (p i : ℕ) (hi : i ≤ P.n) : (P.term i).factorization p ≤ P.e p :=
  (P.pick p).choose_spec.2 i hi
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma vf_total (p : ℕ) : P.total.factorization p =
    ∑ i ∈ range (P.n+1), (P.term i).factorization p :=
  Nat.factorization_prod_apply (fun i _ => (P.term_pos i).ne')
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma e_pos {p : ℕ} (hp : p ∈ P.base) : 0 < P.e p := by
  obtain ⟨pr,dv⟩ := P.mem_base.mp hp
  have h := pr.factorization_pos_of_dvd P.total_pos.ne' dv
  rw [P.vf_total] at h
  by_contra! he
  have eq : ∑ i ∈ range (P.n+1), (P.term i).factorization p = 0 :=
    sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero
      ((P.max_e p i (by simpa using hi)).trans he)
  exact h.ne' eq

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma not_dvd_step {p : ℕ} (hp : p ∈ P.base) : ¬ p ∣ P.d := by
  have h := P.e_pos hp
  have hdiv : p ∣ P.term (P.idx p) := by
    by_contra h'
    exact h.ne' (Nat.factorization_eq_zero_of_not_dvd h')
  intro h'
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,P.prime p hp,hdiv,h'⟩ (P.term_cop _)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma v_ge_e (p : ℕ) : P.e p ≤ P.total.factorization p := by
  rw [P.vf_total]
  exact single_le_sum (f := fun i => (P.term i).factorization p)
    (fun _ _ => Nat.zero_le _) (show P.idx p ∈ range (P.n+1) by simpa using P.idx_le p)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma prime_power_le (p : ℕ) : p ^ P.e p ≤ P.top :=
  (Nat.le_of_dvd (P.term_pos _) (Nat.ordProj_dvd _ p)).trans (P.term_le (P.idx_le p))

end AP

namespace AP
variable (P : AP)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma dist_dvd {p : ℕ} (hp : p ∈ P.base) {i : ℕ} (hi : i ≤ P.n) :
    p ^ (P.term i).factorization p ∣ P.term (P.idx p) :=
  ((P.prime p hp).pow_dvd_iff_le_factorization (P.term_pos _).ne').mpr (P.max_e p i hi)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma dist_left {p : ℕ} (hp : p ∈ P.base) {i : ℕ} (hi : i < P.idx p) :
    (P.term i).factorization p ≤ (P.idx p - i).factorization p := by
  have h := Nat.dvd_sub (P.dist_dvd hp (hi.le.trans (P.idx_le p))) (Nat.ordProj_dvd _ _)
  rw [term,term,Nat.add_sub_add_left,← Nat.sub_mul] at h
  have hc := ((P.prime p hp).coprime_iff_not_dvd.mpr (P.not_dvd_step hp)).pow_left
    ((P.term i).factorization p)
  exact ((P.prime p hp).pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hi)).mp
    (hc.dvd_of_dvd_mul_right h)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma dist_right {p : ℕ} (hp : p ∈ P.base) {i : ℕ} (hi : i ≤ P.n) (hj : P.idx p < i) :
    (P.term i).factorization p ≤ (i - P.idx p).factorization p := by
  have h := Nat.dvd_sub (Nat.ordProj_dvd _ _) (P.dist_dvd hp hi)
  rw [term,term,Nat.add_sub_add_left,← Nat.sub_mul] at h
  have hc := ((P.prime p hp).coprime_iff_not_dvd.mpr (P.not_dvd_step hp)).pow_left
    ((P.term i).factorization p)
  exact ((P.prime p hp).pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hj)).mp
    (hc.dvd_of_dvd_mul_right h)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma sum_factorial (m p : ℕ) :
    ∑ i ∈ range m, (i+1).factorization p = m.factorial.factorization p := by
  rw [← prod_range_add_one_eq_factorial m,
    Nat.factorization_prod_apply (by intros; omega)]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem delete_bound {p : ℕ} (hp : p ∈ P.base) :
    P.total.factorization p ≤ P.e p + P.n.factorial.factorization p := by
  let j := P.idx p
  have hj : j ≤ P.n := P.idx_le p
  let f i := (P.term i).factorization p
  have left : ∑ i ∈ range j, f i ≤ j.factorial.factorization p := by
    rw [← sum_range_reflect f j, ← sum_factorial]
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    have h := P.dist_left hp (show j-1-i < j by omega)
    change f (j-1-i) ≤ (j-(j-1-i)).factorization p at h
    rw [show j-(j-1-i) = i+1 by omega] at h
    exact h
  have right : ∑ i ∈ range (P.n-j), f (j+1+i) ≤ (P.n-j).factorial.factorization p := by
    rw [← sum_factorial]
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    have h := P.dist_right hp (show j+1+i ≤ P.n by omega) (show j < j+1+i by omega)
    change f (j+1+i) ≤ (j+1+i-j).factorization p at h
    rw [show j+1+i-j = i+1 by omega] at h
    exact h
  have hf := Nat.factorial_mul_factorial_dvd_factorial hj
  have h := (Nat.factorization_le_iff_dvd
    (Nat.mul_ne_zero (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero (P.n-j)))
    (Nat.factorial_ne_zero P.n)).mpr hf p
  rw [Nat.factorization_mul (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero (P.n-j)),
    Finsupp.add_apply] at h
  rw [P.vf_total]
  change ∑ i ∈ range (P.n+1), f i ≤ f j + P.n.factorial.factorization p
  rw [show P.n+1 = (j+1)+(P.n-j) by omega, sum_range_add, sum_range_succ]
  omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma factorial_lt_two {p : ℕ} (hp : p.Prime) (hn : P.n < 2*p) :
    P.n.factorial.factorization p < 2 := by
  have h : P.n < p^2 := by nlinarith [hp.two_le]
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow P.n_pos.ne' h),
    show Ico (1:ℕ) 2 = {1} by decide, sum_singleton, pow_one]
  exact (Nat.div_lt_iff_lt_mul hp.pos).mpr hn

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma large_prime_eq {p : ℕ} (hp : p ∈ P.base) (h : P.n < p) :
    P.total.factorization p = P.e p := by
  have hd := P.delete_bound hp
  rw [Nat.factorization_factorial_eq_zero_of_lt h,add_zero] at hd
  exact le_antisymm hd (P.v_ge_e p)

end AP

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log_primeFactors {u : ℕ} (hu : 0 < u) :
    ∑ p ∈ u.primeFactors, mass p (u.factorization p) = log u := by
  have hprod : (∏ p ∈ u.primeFactors, (p:ℝ)^(u.factorization p)) = u := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hu.ne').symm
  have hp (p : ℕ) (hp : p ∈ u.primeFactors) : (p:ℝ)^(u.factorization p) ≠ 0 := by
    have := (Nat.mem_primeFactors.mp hp).1.pos
    positivity
  have h := Real.log_prod (f := fun p : ℕ => (p:ℝ)^(u.factorization p)) hp
  rw [hprod] at h
  simpa only [mass,log_pow] using h.symm

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log_primes_le {u : ℕ} (hu : 0 < u) (S : Finset ℕ) :
    ∑ p ∈ S, mass p (u.factorization p) ≤ log u := by
  rw [← log_primeFactors hu]
  calc
    _ = ∑ p ∈ S ∩ u.primeFactors, mass p (u.factorization p) := by
      symm
      apply sum_subset (inter_subset_left ..)
      intro p hp h
      have h0 : u.factorization p = 0 := by
        by_contra hne
        apply h
        rw [mem_inter, ← Nat.support_factorization, Finsupp.mem_support_iff]
        exact ⟨hp,hne⟩
      simp [h0,mass]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (inter_subset_right ..) (fun _ _ _ => mass_nonneg ..)

namespace AP
variable (P : AP)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma wt_le (p : ℕ) : P.wt p ≤ P.ht := by
  have hm : (p:ℝ)^(P.e p) ≤ P.top := by exact_mod_cast P.prime_power_le p
  by_cases h : p = 0
  · subst p; simp [wt,mass,P.ht_pos.le]
  have hl := log_le_log (by positivity) hm
  rwa [log_pow] at hl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma wt_at (i : ℕ) (hi : i ≤ P.n) :
    ∑ p ∈ P.base, (if P.idx p = i then P.wt p else 0) ≤ P.ht := by
  refine le_trans ?_ ((log_primes_le (P.term_pos i) P.base).trans
    (log_le_log (by exact_mod_cast P.term_pos i) (by exact_mod_cast P.term_le hi)))
  apply sum_le_sum
  intro p hp
  split
  · next h => simp only [wt,e,h]; exact le_rfl
  · exact mass_nonneg ..

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma elementary_product :
    P.n.factorial * P.top^P.n ≤ P.n^P.n * P.total := by
  have h : (∏ i ∈ range P.n, (i+1)*P.top) ≤
      ∏ i ∈ range P.n, P.n*P.term (i+1) := by
    refine prod_le_prod (fun i hi => ?_)
    have hi' := mem_range.mp hi
    unfold top term
    nlinarith [Nat.mul_le_mul_right P.a (show i+1 ≤ P.n from hi')]
  rw [prod_mul_distrib,prod_range_add_one_eq_factorial,prod_const,card_range,
      prod_mul_distrib,prod_const,card_range] at h
  apply h.trans
  rw [total,prod_range_succ']
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (P.term_pos 0))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log_total_lower :
    log P.n.factorial + (P.n:ℝ)*(P.ht-log P.n) ≤ log P.total := by
  have hi : (P.n.factorial:ℝ)*(P.top:ℝ)^P.n ≤ (P.n:ℝ)^P.n*P.total := by
    exact_mod_cast P.elementary_product
  have := P.top_pos
  have := P.n_pos
  have := P.total_pos
  have hfact := Nat.factorial_pos P.n
  have hl := log_le_log (by positivity) hi
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow] at hl
  unfold ht
  linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma lower_mass :
    (P.n:ℝ) * (P.ht - log P.n) ≤ ∑ p ∈ P.base, P.wt p := by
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
  linarith only [h,P.log_total_lower]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma card_lower :
    (P.n:ℝ) * (P.ht - log P.n) ≤ P.base.card * P.ht := by
  apply P.lower_mass.trans
  simpa using (sum_le_sum (s := P.base) (f := P.wt) (g := fun _ => P.ht)
    (fun p _ => P.wt_le p))

end AP

namespace AP
variable (P : AP)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def IsPower (q : ℕ) := ∃ y : ℕ, P.total = y ^ q
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def BigFactor := ∃ p ∈ P.base, P.n < p

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem vf_lower {q p : ℕ} (hw : P.IsPower q) (hp : p ∈ P.base) :
    q ≤ P.total.factorization p := by
  obtain ⟨y,hy⟩ := hw
  have hpos := lt_of_lt_of_le (P.e_pos hp) (P.v_ge_e p)
  rw [hy,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hpos ⊢
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hpos)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem primary_small {q p : ℕ} (hw : P.IsPower q) (hp : p ∈ P.base) (he : P.e p < q) :
    p ≤ P.n := by
  by_contra! h
  exact he.not_ge ((P.vf_lower hw hp).trans_eq (P.large_prime_eq hp h))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem single_small {q p : ℕ} (hw : P.IsPower q) (hp : p ∈ P.base)
    (hq : 3 ≤ q) (he : P.e p = 1) : 2*p ≤ P.n := by
  by_contra! h
  have h1 := P.factorial_lt_two (P.prime p hp) h
  have h2 := P.vf_lower hw hp
  have h3 := P.delete_bound hp
  omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem large_factor_pow {q p : ℕ} (hw : P.IsPower q) (hp : p ∈ P.base) (h : P.n < p) :
    p ^ q ≤ P.top := by
  have hq := (P.vf_lower hw hp).trans_eq (P.large_prime_eq hp h)
  exact (Nat.pow_le_pow_right (P.prime p hp).pos hq).trans (P.prime_power_le p)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem lower_top {q : ℕ} (hw : P.IsPower q) (hb : P.BigFactor) (hq : 0 < q) :
    P.n^q < P.top := by
  obtain ⟨p,hp,hpn⟩ := hb
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left hpn hq.ne') (P.large_factor_pow hw hp hpn)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem all_pow {q p : ℕ} (hw : P.IsPower q) (hb : P.BigFactor) (hq : 0 < q)
    (hp : p ∈ P.base) : p^q ≤ P.top := by
  rcases le_or_gt p P.n with h|h
  · exact (Nat.pow_le_pow_left h q).trans (P.lower_top hw hb hq).le
  · exact P.large_factor_pow hw hp h

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem ht_gt {q : ℕ} (hw : P.IsPower q) (hb : P.BigFactor) (hq : 0 < q) :
    q * log P.n < P.ht := by
  have hn := P.n_pos
  have h : (P.n:ℝ)^q < P.top := by exact_mod_cast P.lower_top hw hb hq
  have h' := log_lt_log (by positivity) h
  rwa [log_pow] at h'

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem ht_ge_two {q : ℕ} (hw : P.IsPower q) (hb : P.BigFactor) (hq : 2 ≤ q) :
    2*log P.n ≤ P.ht := by
  apply le_trans _ (P.ht_gt hw hb (by omega)).le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (log_natCast_nonneg _)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem rank_ht {q z : ℕ} (hw : P.IsPower q) (hb : P.BigFactor) (hq : 0 < q)
    (hz : 0 < z) (hcount : (Nat.primesLE (z-1)).card < P.base.card) :
    q*log z ≤ P.ht := by
  obtain ⟨p,hp,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcount
  have hz' : z ≤ p := by
    rw [Nat.mem_primesLE] at hnot
    by_contra! h
    exact hnot ⟨by omega, P.prime p hp⟩
  have h0 : z^q ≤ P.top := (Nat.pow_le_pow_left hz' q).trans (P.all_pow hw hb hq hp)
  have h := log_le_log (show (0:ℝ) < (z:ℝ)^q by positivity)
    (show (z:ℝ)^q ≤ P.top by exact_mod_cast h0)
  rwa [log_pow] at h

end AP

end Next672
end

end
