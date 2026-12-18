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
namespace Step672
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
  hn : 34 ≤ n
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
end Step672
end

end
