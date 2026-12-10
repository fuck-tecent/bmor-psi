import Mathlib
import Conjectures.Goldbach.RedAMovingCutBoundaryDyadicExperiment.Helper

namespace RedAMovingCut

open Finset ArithmeticFunction

noncomputable section

def rSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun r => N ^ (98 : ℕ) < r ^ (200 : ℕ) ∧ r ^ (200 : ℕ) ≤ N ^ (99 : ℕ))

/-- Standard Möbius inversion over divisors for `m ≥ 1`. -/
lemma sum_divisors_moebius (m : ℕ) (hm : 1 ≤ m) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ)) = if m = 1 then 1 else 0 := by
  have h1 : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ)) =
      ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m) := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
    have hdiv0 : m / d ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      omega
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hdiv0]
  rw [h1, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

/-- Indicator of squarefree via Möbius sum over square divisors. -/
lemma squarefree_indicator_eq_sum (q B : ℕ) (hq1 : 1 ≤ q) (hqB : q ≤ B) :
    (if Squarefree q then (1 : ℝ) else 0) =
      ∑ d ∈ Finset.Icc 1 B, if d ^ 2 ∣ q then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 := by
  let s : ℕ := ∏ p ∈ q.primeFactors, p ^ (q.factorization p / 2)
  have hs_pos : 1 ≤ s :=
    Finset.one_le_prod fun p hp =>
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have hd_iff : ∀ d : ℕ, 1 ≤ d → (d ^ 2 ∣ q ↔ d ∣ s) := by
    intro d hd1
    have hq0 : q ≠ 0 := by omega
    have hd0 : d ≠ 0 := by omega
    have hs0 : s ≠ 0 := by omega
    have hs_fac : ∀ p : ℕ, s.factorization p = q.factorization p / 2 := by
      intro p
      dsimp [s]
      rw [Nat.factorization_prod (fun p' hp' => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp').ne_zero)]
      have hsum_app : ∀ (T : Finset ℕ) (g : ℕ → ℕ →₀ ℕ), (∑ x ∈ T, g x) p = ∑ x ∈ T, g x p := by
        intro T g
        induction T using Finset.cons_induction with
        | empty => simp
        | cons a t hnot ih => simp [ih]
      rw [hsum_app]
      by_cases hpq : p ∈ q.primeFactors
      · rw [Finset.sum_eq_single p]
        · rw [Nat.factorization_pow, Finsupp.smul_apply,
            (Nat.prime_of_mem_primeFactors hpq).factorization_self, smul_eq_mul, mul_one]
        · intro p' hp' hne
          rw [Nat.factorization_pow, Finsupp.smul_apply,
            (Nat.prime_of_mem_primeFactors hp').factorization, Finsupp.single_apply,
            if_neg hne, smul_eq_mul, mul_zero]
        · intro h; exact absurd hpq h
      · have hqfac0 : q.factorization p = 0 := by
          by_contra hne
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne)
          exact hpq (Nat.mem_primeFactors.mpr ⟨hp_pr, (Nat.Prime.dvd_iff_one_le_factorization hp_pr hq0).mpr (by omega), hq0⟩)
        rw [hqfac0, Nat.zero_div]
        refine Finset.sum_eq_zero fun p' hp' => ?_
        have hne : p' ≠ p := fun heq => hpq (heq ▸ hp')
        rw [Nat.factorization_pow, Finsupp.smul_apply,
          (Nat.prime_of_mem_primeFactors hp').factorization, Finsupp.single_apply,
          if_neg hne, smul_eq_mul, mul_zero]
    constructor
    · intro h
      have hle : ∀ p, 2 * d.factorization p ≤ q.factorization p := by
        intro p
        have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0) hq0).mpr h p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
        exact h1
      rw [← Nat.factorization_le_iff_dvd hd0 hs0]
      intro p
      rw [hs_fac p]
      have := hle p
      omega
    · intro h
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0) hq0]
      intro p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have h1 := (Nat.factorization_le_iff_dvd hd0 hs0).mpr h p
      rw [hs_fac p] at h1
      omega
  have hs_le_q : s ≤ q := by
    have h1 : s ^ 2 ∣ q := (hd_iff s hs_pos).mpr dvd_rfl
    have h2 : s ≤ s ^ 2 := by nlinarith
    exact h2.trans (Nat.le_of_dvd (by omega) h1)
  have hfilt : (Finset.Icc 1 B).filter (fun d => d ^ 2 ∣ q) = s.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hdq⟩
      exact ⟨(hd_iff d hd1).mp hdq, by omega⟩
    · rintro ⟨hds, _⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hds (by omega)
      have hdB : d ≤ B := (Nat.le_of_dvd (by omega) hds).trans (hs_le_q.trans hqB)
      exact ⟨⟨hd1, hdB⟩, (hd_iff d hd1).mpr hds⟩
  rw [← Finset.sum_filter, hfilt]
  have hsq_iff : Squarefree q ↔ s = 1 := by
    constructor
    · intro hsq
      have h1 : s ^ 2 ∣ q := (hd_iff s hs_pos).mpr dvd_rfl
      rw [sq] at h1
      exact Nat.isUnit_iff.mp (hsq s h1)
    · intro hs1
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      rw [← sq] at hpp
      have hps : p ∣ s := (hd_iff p hp.pos).mp hpp
      rw [hs1] at hps
      have := Nat.le_of_dvd one_pos hps
      have := hp.two_le
      omega
  have hmu_sum : (∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℤ)) = if s = 1 then 1 else 0 :=
    sum_divisors_moebius s hs_pos
  have hcast : (∑ d ∈ s.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      (((∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℤ)) : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hmu_sum]
  by_cases hsq : Squarefree q
  · rw [if_pos hsq, if_pos (hsq_iff.mp hsq)]; simp
  · rw [if_neg hsq, if_neg (mt hsq_iff.mpr hsq)]; simp

/-- Indicator of coprimality `Nat.Coprime q r` via Möbius sum over `g ∣ r`. -/
lemma coprime_indicator_eq_sum (q r : ℕ) (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) :
    (if Nat.Coprime q r then (1 : ℝ) else 0) =
      ∑ g ∈ r.divisors, if g ∣ q then ((ArithmeticFunction.moebius g : ℤ) : ℝ) else 0 := by
  have hfilt : r.divisors.filter (fun g => g ∣ q) = (Nat.gcd q r).divisors := by
    ext g
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hg0 : Nat.gcd q r ≠ 0 := (Nat.gcd_pos_of_pos_left r (by omega)).ne'
    constructor
    · rintro ⟨⟨hgr, _⟩, hgq⟩
      exact ⟨Nat.dvd_gcd hgq hgr, hg0⟩
    · rintro ⟨hg, _⟩
      exact ⟨⟨hg.trans (Nat.gcd_dvd_right q r), by omega⟩, hg.trans (Nat.gcd_dvd_left q r)⟩
  rw [← Finset.sum_filter, hfilt]
  have hmu_sum : (∑ g ∈ (Nat.gcd q r).divisors, (ArithmeticFunction.moebius g : ℤ)) =
      if Nat.gcd q r = 1 then 1 else 0 :=
    sum_divisors_moebius (Nat.gcd q r) (Nat.gcd_pos_of_pos_left r (by omega))
  have hcast : (∑ g ∈ (Nat.gcd q r).divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ)) =
      (((∑ g ∈ (Nat.gcd q r).divisors, (ArithmeticFunction.moebius g : ℤ)) : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hmu_sum]
  change (if Nat.gcd q r = 1 then (1 : ℝ) else 0) = _
  split_ifs <;> simp

/-- Exact rewrite of `term1 N j` by setting `N - n = q * r`. -/
lemma term1_eq_neg_sum_r (N j : ℕ) :
    term1 N j = - ∑ r ∈ rSet N,
      ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
        (∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ Squarefree q ∧ Nat.Coprime q r),
          ArithmeticFunction.vonMangoldt (N - q * r)) := by
  unfold term1
  have hstep1 :
      (∑ q ∈ qSet N j, ∑ n ∈ nSet N q,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) *
          ArithmeticFunction.vonMangoldt n *
          ((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ) *
          Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ)) *
          (if Nat.mod n q = Nat.mod N q then (1 : ℝ) else 0)) =
      ∑ q ∈ qSet N j, ∑ r ∈ (rSet N).filter (fun r => q * r < N),
        -((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
          (if Squarefree q ∧ Nat.Coprime q r then ArithmeticFunction.vonMangoldt (N - q * r) else 0) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqI := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
    have hq1 : 1 ≤ q := hqI.1
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hfilt_n :
        (∑ n ∈ nSet N q,
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) *
            ArithmeticFunction.vonMangoldt n *
            ((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ) *
            Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ)) *
            (if Nat.mod n q = Nat.mod N q then (1 : ℝ) else 0)) =
        ∑ n ∈ (nSet N q).filter (fun n => q ∣ (N - n)),
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) *
            ArithmeticFunction.vonMangoldt n *
            ((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ) *
            Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnN : n ≤ N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2.le
      have hiff := mod_eq_iff_dvd_sub (q := q) hnN
      by_cases hmod : Nat.mod n q = Nat.mod N q
      · rw [if_pos hmod, if_pos (hiff.mp hmod)]; ring
      · rw [if_neg hmod, if_neg (mt hiff.mpr hmod)]; ring
    rw [hfilt_n]
    refine Finset.sum_bij (fun n _ => (N - n) / q) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnS, hqn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnI, hlo, hhi⟩ := Finset.mem_filter.mp hnS
      obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hnI
      rcases hqn with ⟨r, hr⟩
      have hdiv : (N - n) / q = r := by rw [hr, Nat.mul_div_cancel_left r (by omega)]
      rw [hdiv, Finset.mem_filter, rSet, Finset.mem_filter, Finset.mem_Icc]
      have hr1 : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0, mul_zero] at hr
        omega
      have hqr_lt : q * r < N := by omega
      have hrN : r ≤ N := by nlinarith
      have hq200_pos : 0 < q ^ (200 : ℕ) := pow_pos (by omega) 200
      rw [hr, mul_pow] at hlo hhi
      have hlo' : N ^ (98 : ℕ) < r ^ (200 : ℕ) := by
        have : N ^ (98 : ℕ) * q ^ (200 : ℕ) < r ^ (200 : ℕ) * q ^ (200 : ℕ) := by
          simpa [mul_comm] using hlo
        exact (Nat.mul_lt_mul_right hq200_pos).mp this
      have hhi' : r ^ (200 : ℕ) ≤ N ^ (99 : ℕ) := by
        have : r ^ (200 : ℕ) * q ^ (200 : ℕ) ≤ N ^ (99 : ℕ) * q ^ (200 : ℕ) := by
          simpa [mul_comm] using hhi
        exact Nat.le_of_mul_le_mul_right this hq200_pos
      exact ⟨⟨⟨hr1, hrN⟩, hlo', hhi'⟩, hqr_lt⟩
    · intro n1 hn1 n2 hn2 heq
      have hn1N : n1 < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).1).2
      have hn2N : n2 < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn2).1).1).2
      have hd1 := (Finset.mem_filter.mp hn1).2
      have hd2 := (Finset.mem_filter.mp hn2).2
      have hsub : N - n1 = N - n2 := by
        calc
          N - n1 = q * ((N - n1) / q) := (Nat.mul_div_cancel' hd1).symm
          _ = q * ((N - n2) / q) := by rw [heq]
          _ = N - n2 := Nat.mul_div_cancel' hd2
      omega
    · intro r hr
      obtain ⟨hrS, hqr_lt⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrI, hlo, hhi⟩ := Finset.mem_filter.mp hrS
      obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hrI
      refine ⟨N - q * r, ?_, ?_⟩
      · rw [Finset.mem_filter, nSet, Finset.mem_filter, Finset.mem_Ico]
        have hsub : N - (N - q * r) = q * r := by omega
        have hqr_pos : 1 ≤ q * r := by nlinarith
        rw [hsub, mul_pow]
        have hq200_pos : 0 < q ^ (200 : ℕ) := pow_pos (by omega) 200
        refine ⟨⟨⟨by omega, by omega⟩, ?_, ?_⟩, dvd_mul_right q r⟩
        · have := (Nat.mul_lt_mul_right hq200_pos).mpr hlo
          simpa [mul_comm] using this
        · have := Nat.mul_le_mul_right (q ^ (200 : ℕ)) hhi
          simpa [mul_comm] using this
      · have hsub : N - (N - q * r) = q * r := by omega
        rw [hsub, Nat.mul_div_cancel_left r (by omega)]
    · intro n hn
      have hn1N := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      have hd := (Finset.mem_filter.mp hn).2
      let r := (N - n) / q
      have hqr : q * r = N - n := Nat.mul_div_cancel' hd
      have hn_eq : N - q * r = n := by rw [hqr]; omega
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 => by
        rw [hr0, mul_zero] at hqr
        omega
      have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      have hlog : Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ)) = -Real.log (r : ℝ) := by
        rw [← hqr, Nat.cast_mul]
        have hdiv : (q : ℝ) / ((q : ℝ) * (r : ℝ)) = (r : ℝ)⁻¹ := by
          field_simp [hq0.ne', hr0.ne']
        rw [hdiv, Real.log_inv]
      change ((ArithmeticFunction.moebius q : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt n *
          ((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ) * Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ)) =
        -((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
          (if Squarefree q ∧ Nat.Coprime q r then ArithmeticFunction.vonMangoldt (N - q * r) else 0)
      rw [hn_eq, hlog, ← hqr]
      by_cases hcond : Squarefree q ∧ Nat.Coprime q r
      · rw [if_pos hcond]
        have hmul : ArithmeticFunction.moebius (q * r) =
            ArithmeticFunction.moebius q * ArithmeticFunction.moebius r :=
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcond.2
        have hmu_sq : ((ArithmeticFunction.moebius q : ℤ) : ℝ) * ((ArithmeticFunction.moebius q : ℤ) : ℝ) = 1 := by
          have h1 := ArithmeticFunction.moebius_apply_of_squarefree hcond.1
          rw [h1]; push_cast
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        rw [hmul]
        push_cast
        calc
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt n *
              (((ArithmeticFunction.moebius q : ℤ) : ℝ) * ((ArithmeticFunction.moebius r : ℤ) : ℝ)) *
              -Real.log (r : ℝ)
            = (((ArithmeticFunction.moebius q : ℤ) : ℝ) * ((ArithmeticFunction.moebius q : ℤ) : ℝ)) *
                (-((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
                  ArithmeticFunction.vonMangoldt n) := by ring
          _ = -((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
                ArithmeticFunction.vonMangoldt n := by rw [hmu_sq, one_mul]
      · rw [if_neg hcond, mul_zero]
        rcases not_and_or.mp hcond with hnsq | hncop
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
        · have hnsq_qr : ¬ Squarefree (q * r) := fun hsq => hncop (Nat.squarefree_mul_iff.mp hsq).1
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq_qr]; simp
  rw [hstep1]
  have hswap :
      (∑ q ∈ qSet N j, ∑ r ∈ (rSet N).filter (fun r => q * r < N),
        -((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
          (if Squarefree q ∧ Nat.Coprime q r then ArithmeticFunction.vonMangoldt (N - q * r) else 0)) =
      ∑ r ∈ rSet N, ∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ Squarefree q ∧ Nat.Coprime q r),
        -(((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
          ArithmeticFunction.vonMangoldt (N - q * r)) := by
    have h1 :
        (∑ q ∈ qSet N j, ∑ r ∈ (rSet N).filter (fun r => q * r < N),
          -((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
            (if Squarefree q ∧ Nat.Coprime q r then ArithmeticFunction.vonMangoldt (N - q * r) else 0)) =
        ∑ q ∈ qSet N j, ∑ r ∈ rSet N,
          if q * r < N ∧ Squarefree q ∧ Nat.Coprime q r then
            -(((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
              ArithmeticFunction.vonMangoldt (N - q * r))
          else 0 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => by
        by_cases h1 : q * r < N <;> by_cases h2 : Squarefree q ∧ Nat.Coprime q r <;>
          simp [h1, h2] <;> ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => (Finset.sum_filter _ _).symm
  rw [hswap, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- Cutoff parameter `D = ⌊(log N)^8⌋` for square-factor and gcd truncation. -/
def cutD (N : ℕ) : ℕ := Nat.floor ((Real.log (N : ℝ)) ^ (8 : ℕ))

/-- Truncated coprime double sum for `term1` before dropping non-coprime-to-`N` terms. -/
def term1TruncCop (N j : ℕ) : ℝ :=
  - ∑ r ∈ rSet N,
    ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
      ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        ∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N),
          ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
          ∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
            ArithmeticFunction.vonMangoldt (N - q * r)

/-- Truncated sum after dropping `(q, N) = 1` and restricting to `(d, N) = 1` and `(r, N) = 1`. -/
def term1TruncAll (N j : ℕ) : ℝ :=
  - ∑ r ∈ (rSet N).filter (fun r => Nat.Coprime r N),
    ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
      ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        ∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N),
          ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
          ∑ q ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
            ArithmeticFunction.vonMangoldt (N - q * r)

/-- Bound on `|term1 N j - term1TruncCop N j|` (Tails A and B: `d > cutD N` or `g > cutD N`). -/
lemma abs_term1_sub_truncCop_le {N j : ℕ} (hN : 1000 ≤ N) :
    |term1 N j - term1TruncCop N j| ≤ 20 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN1 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have he2 : Real.exp 2 ≤ (N : ℝ) := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at this
  have hD_ge : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 8 ≤ (cutD N : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ (8 : ℕ))
    have h28 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (8 : ℕ) := by
      have : (2 : ℝ) ^ (8 : ℕ) ≤ (Real.log (N : ℝ)) ^ (8 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hlogN1 8
      norm_num at this; linarith
    dsimp [cutD]; linarith
  have hD1 : 1 ≤ cutD N := by
    have : (1 : ℝ) ≤ (cutD N : ℝ) := by
      have h28 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ 8 := by
        have : (2 : ℝ) ^ (8 : ℕ) ≤ (Real.log (N : ℝ)) ^ (8 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) hlogN1 8
        norm_num at this; linarith
      linarith
    exact_mod_cast this
  -- Rewrite term1 N j - term1TruncCop N j as -(TailA + TailB)
  let tailA : ℝ :=
    ∑ r ∈ rSet N,
      ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
        ∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ Nat.Coprime q r),
          ArithmeticFunction.vonMangoldt (N - q * r) *
            (∑ d ∈ (Finset.Ioc (cutD N) N).filter (fun d => Nat.Coprime d r ∧ d ^ 2 ∣ q),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ))
  let tailB : ℝ :=
    ∑ r ∈ rSet N,
      ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
        ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ g ∈ r.divisors.filter (fun g => cutD N < g),
            ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
            ∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
              ArithmeticFunction.vonMangoldt (N - q * r)
  have hdiff_eq : term1 N j - term1TruncCop N j = -(tailA + tailB) := by
    rw [term1_eq_neg_sum_r]
    unfold term1TruncCop
    dsimp only [tailA, tailB]
    have hneg : ∀ a b : ℝ, -a - -b = -(a - b) := fun _ _ => by ring
    rw [hneg]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    rw [← mul_sub, ← mul_add]
    congr 1
    -- For each q ∈ (qSet N j).filter (q * r < N), split Squarefree ∧ Coprime q r
    have hq_id : ∀ q ∈ (qSet N j).filter (fun q => q * r < N),
        (if Squarefree q ∧ Nat.Coprime q r then ArithmeticFunction.vonMangoldt (N - q * r) else 0) =
        (if Nat.Coprime q r then ArithmeticFunction.vonMangoldt (N - q * r) *
            (∑ d ∈ (Finset.Ioc (cutD N) N).filter (fun d => Nat.Coprime d r ∧ d ^ 2 ∣ q),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ)) else 0) +
        (∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ g ∈ r.divisors,
              ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                (if d ^ 2 * g ∣ q then ArithmeticFunction.vonMangoldt (N - q * r) else 0)) := by
      intro q hq
      have hqI := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hq1 : 1 ≤ q := hqI.1
      have hqN : q ≤ N := hqI.2.le
      -- Simplify the second sum using coprimality (d^2, g) = 1
      have hsec :
          (∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ g ∈ r.divisors,
                ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                  (if d ^ 2 * g ∣ q then ArithmeticFunction.vonMangoldt (N - q * r) else 0)) =
          (if Nat.Coprime q r then ArithmeticFunction.vonMangoldt (N - q * r) *
            (∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ d ^ 2 ∣ q),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ)) else 0) := by
        have hinner_d : ∀ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r),
            ∑ g ∈ r.divisors,
              ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                (if d ^ 2 * g ∣ q then ArithmeticFunction.vonMangoldt (N - q * r) else 0) =
            if d ^ 2 ∣ q ∧ Nat.Coprime q r then ArithmeticFunction.vonMangoldt (N - q * r) else 0 := by
          intro d hd
          have hdr : Nat.Coprime d r := (Finset.mem_filter.mp hd).2
          have hcond : ∀ g ∈ r.divisors, (d ^ 2 * g ∣ q ↔ d ^ 2 ∣ q ∧ g ∣ q) := by
            intro g hg
            have hgr : g ∣ r := (Nat.mem_divisors.mp hg).1
            have hcop_dg : Nat.Coprime (d ^ 2) g := (hdr.pow_left 2).coprime_dvd_right hgr
            exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
              fun ⟨h1, h2⟩ => hcop_dg.mul_dvd_of_dvd_of_dvd h1 h2⟩
          by_cases hdq : d ^ 2 ∣ q
          · have heq_g :
                (∑ g ∈ r.divisors,
                  ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                    (if d ^ 2 * g ∣ q then ArithmeticFunction.vonMangoldt (N - q * r) else 0)) =
                ArithmeticFunction.vonMangoldt (N - q * r) *
                  (∑ g ∈ r.divisors, if g ∣ q then ((ArithmeticFunction.moebius g : ℤ) : ℝ) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun g hg => ?_
              have hiff := hcond g hg
              by_cases hgq : g ∣ q
              · rw [if_pos (hiff.mpr ⟨hdq, hgq⟩), if_pos hgq]; ring
              · rw [if_neg (mt hiff.mp (by tauto)), if_neg hgq]; ring
            rw [heq_g, ← coprime_indicator_eq_sum q r hq1 hr1]
            by_cases hqr : Nat.Coprime q r
            · rw [if_pos hqr, if_pos ⟨hdq, hqr⟩, mul_one]
            · rw [if_neg hqr, if_neg (by tauto), mul_zero]
          · rw [if_neg (by tauto)]
            refine Finset.sum_eq_zero fun g hg => ?_
            have hiff := hcond g hg
            rw [if_neg (mt hiff.mp (by tauto)), mul_zero]
        rw [Finset.sum_congr rfl fun d hd => by rw [hinner_d d hd]]
        by_cases hqr : Nat.Coprime q r
        · rw [if_pos hqr, Finset.mul_sum]
          have hfeq :
              ((Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r)).filter (fun d => d ^ 2 ∣ q) =
              (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ d ^ 2 ∣ q) := by
            ext d; simp only [Finset.mem_filter]; tauto
          conv_rhs => rw [← hfeq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hdq : d ^ 2 ∣ q
          · rw [if_pos ⟨hdq, hqr⟩, if_pos hdq]; ring
          · rw [if_neg (by tauto), if_neg hdq]; ring
        · rw [if_neg hqr]
          refine Finset.sum_eq_zero fun d _ => ?_
          rw [if_neg (by tauto), mul_zero]
      rw [hsec]
      by_cases hqr : Nat.Coprime q r
      · rw [if_pos hqr, if_pos hqr, ← mul_add]
        have hsq_sum := squarefree_indicator_eq_sum q N hq1 hqN
        have hsplit_d :
            (∑ d ∈ (Finset.Ioc (cutD N) N).filter (fun d => Nat.Coprime d r ∧ d ^ 2 ∣ q),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ)) +
            (∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ d ^ 2 ∣ q),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
            ∑ d ∈ Finset.Icc 1 N, if d ^ 2 ∣ q then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 := by
          have hdrop : ∀ s : Finset ℕ,
              s.filter (fun d => Nat.Coprime d r ∧ d ^ 2 ∣ q) = s.filter (fun d => d ^ 2 ∣ q) := by
            intro s; ext d; simp only [Finset.mem_filter]
            refine and_congr_right fun _ => ⟨fun h => h.2, fun hdq => ⟨?_, hdq⟩⟩
            have hdq' : d ∣ q := (dvd_pow_self d (by norm_num : 2 ≠ 0)).trans hdq
            exact Nat.Coprime.coprime_dvd_left hdq' hqr
          rw [hdrop, hdrop, add_comm, ← Finset.sum_union, ← Finset.sum_filter]
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext d; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
            by_cases hDN : cutD N ≤ N
            · constructor
              · rintro (⟨⟨h1, h2⟩, hd⟩ | ⟨⟨h1, h2⟩, hd⟩) <;> exact ⟨⟨by omega, by omega⟩, hd⟩
              · rintro ⟨⟨h1, h2⟩, hd⟩
                by_cases h : d ≤ cutD N
                · exact Or.inl ⟨⟨h1, h⟩, hd⟩
                · exact Or.inr ⟨⟨by omega, h2⟩, hd⟩
            · constructor
              · rintro (⟨⟨h1, _⟩, hd⟩ | ⟨⟨h1, h2⟩, hd⟩)
                · have hdq : d ≤ N := (Nat.le_of_dvd (by omega) ((dvd_pow_self d (by norm_num)).trans hd)).trans hqN
                  exact ⟨⟨h1, hdq⟩, hd⟩
                · exact ⟨⟨by omega, h2⟩, hd⟩
              · rintro ⟨⟨h1, h2⟩, hd⟩
                exact Or.inl ⟨⟨h1, by omega⟩, hd⟩
          · rw [Finset.disjoint_left]
            intro d hd1 hd2
            have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).2
            have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd2).1).1
            omega
        rw [hsplit_d, ← hsq_sum]
        by_cases hsq : Squarefree q
        · rw [if_pos ⟨hsq, hqr⟩, if_pos hsq, mul_one]
        · rw [if_neg (by tauto), if_neg hsq, mul_zero]
      · rw [if_neg (by tauto), if_neg hqr, if_neg hqr, add_zero]
    -- Sum hq_id over q ∈ (qSet N j).filter (q * r < N) and split g ≤ cutD N vs g > cutD N
    have hL :
        (∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ Squarefree q ∧ Nat.Coprime q r),
          ArithmeticFunction.vonMangoldt (N - q * r)) =
        ∑ q ∈ (qSet N j).filter (fun q => q * r < N),
          if Squarefree q ∧ Nat.Coprime q r then ArithmeticFunction.vonMangoldt (N - q * r) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext q; simp only [Finset.mem_filter]; tauto
    rw [hL, Finset.sum_congr rfl hq_id, Finset.sum_add_distrib]
    have hA_eq :
        (∑ q ∈ (qSet N j).filter (fun q => q * r < N),
          if Nat.Coprime q r then ArithmeticFunction.vonMangoldt (N - q * r) *
            (∑ d ∈ (Finset.Ioc (cutD N) N).filter (fun d => Nat.Coprime d r ∧ d ^ 2 ∣ q),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ)) else 0) =
        ∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ Nat.Coprime q r),
          ArithmeticFunction.vonMangoldt (N - q * r) *
            (∑ d ∈ (Finset.Ioc (cutD N) N).filter (fun d => Nat.Coprime d r ∧ d ^ 2 ∣ q),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext q; simp only [Finset.mem_filter]; tauto
    have hB_eq :
        (∑ q ∈ (qSet N j).filter (fun q => q * r < N),
          ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ g ∈ r.divisors,
                ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                  (if d ^ 2 * g ∣ q then ArithmeticFunction.vonMangoldt (N - q * r) else 0)) =
        (∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N),
              ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                ∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                  ArithmeticFunction.vonMangoldt (N - q * r)) +
        (∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ g ∈ r.divisors.filter (fun g => cutD N < g),
              ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                ∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                  ArithmeticFunction.vonMangoldt (N - q * r)) := by
      rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum, ← mul_add, Finset.sum_comm]
      congr 1
      have hg_split : r.divisors =
          r.divisors.filter (fun g => g ≤ cutD N) ∪ r.divisors.filter (fun g => cutD N < g) := by
        ext g; simp only [Finset.mem_union, Finset.mem_filter]
        have : g ≤ cutD N ∨ cutD N < g := le_or_gt g (cutD N)
        tauto
      have hg_disj : Disjoint (r.divisors.filter (fun g => g ≤ cutD N))
          (r.divisors.filter (fun g => cutD N < g)) := by
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        have h1 := (Finset.mem_filter.mp hg1).2
        have h2 := (Finset.mem_filter.mp hg2).2
        omega
      conv_lhs => rw [hg_split]
      rw [Finset.sum_union hg_disj]
      congr 1 <;>
      · refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext q; simp only [Finset.mem_filter]; tauto
    rw [hA_eq, hB_eq]
    ring
  rw [hdiff_eq, abs_neg]
  -- Bound |tailA| ≤ 4 * N / (log N)^3 and |tailB| ≤ 16 * N / (log N)^3
  have hTailA : |tailA| ≤ 4 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
    dsimp only [tailA]
    have h1 :
        |∑ r ∈ rSet N,
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
            ∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ Nat.Coprime q r),
              ArithmeticFunction.vonMangoldt (N - q * r) *
                (∑ d ∈ (Finset.Ioc (cutD N) N).filter (fun d => Nat.Coprime d r ∧ d ^ 2 ∣ q),
                  ((ArithmeticFunction.moebius d : ℤ) : ℝ))| ≤
        ∑ d ∈ Finset.Ioc (cutD N) N, ∑ r ∈ Finset.Icc 1 N,
          (((Finset.Icc 1 N).filter (fun q => q * r < N ∧ d ^ 2 ∣ q)).card : ℝ) *
            (Real.log (N : ℝ)) ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hr_bound : ∀ r ∈ rSet N,
          |((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
            ∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ Nat.Coprime q r),
              ArithmeticFunction.vonMangoldt (N - q * r) *
                (∑ d ∈ (Finset.Ioc (cutD N) N).filter (fun d => Nat.Coprime d r ∧ d ^ 2 ∣ q),
                  ((ArithmeticFunction.moebius d : ℤ) : ℝ))| ≤
          ∑ d ∈ Finset.Ioc (cutD N) N,
            (((Finset.Icc 1 N).filter (fun q => q * r < N ∧ d ^ 2 ∣ q)).card : ℝ) *
              (Real.log (N : ℝ)) ^ 2 := by
        intro r hr
        have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
        have hlogr0 : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hrI.1)
        have hlogrN : Real.log (r : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast hrI.1) (by exact_mod_cast hrI.2)
        rw [abs_mul, abs_mul, abs_of_nonneg hlogr0]
        have hq_abs :
            |∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ Nat.Coprime q r),
              ArithmeticFunction.vonMangoldt (N - q * r) *
                (∑ d ∈ (Finset.Ioc (cutD N) N).filter (fun d => Nat.Coprime d r ∧ d ^ 2 ∣ q),
                  ((ArithmeticFunction.moebius d : ℤ) : ℝ))| ≤
            ∑ d ∈ Finset.Ioc (cutD N) N,
              (((Finset.Icc 1 N).filter (fun q => q * r < N ∧ d ^ 2 ∣ q)).card : ℝ) * Real.log (N : ℝ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hq_each : ∀ q ∈ (qSet N j).filter (fun q => q * r < N ∧ Nat.Coprime q r),
              |ArithmeticFunction.vonMangoldt (N - q * r) *
                (∑ d ∈ (Finset.Ioc (cutD N) N).filter (fun d => Nat.Coprime d r ∧ d ^ 2 ∣ q),
                  ((ArithmeticFunction.moebius d : ℤ) : ℝ))| ≤
              ∑ d ∈ Finset.Ioc (cutD N) N, if d ^ 2 ∣ q then Real.log (N : ℝ) else 0 := by
            intro q hq
            have hqI := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
            have hqr_lt := (Finset.mem_filter.mp hq).2.1
            rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hqr_pos : 1 ≤ q * r := by nlinarith [hqI.1, hrI.1]
            have hL : ArithmeticFunction.vonMangoldt (N - q * r) ≤ Real.log (N : ℝ) :=
              vonMangoldt_le_log_of_lt (by omega) (by omega)
            have hd_abs :
                |∑ d ∈ (Finset.Ioc (cutD N) N).filter (fun d => Nat.Coprime d r ∧ d ^ 2 ∣ q),
                  ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
                ∑ d ∈ Finset.Ioc (cutD N) N, if d ^ 2 ∣ q then (1 : ℝ) else 0 := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              rw [← Finset.sum_filter]
              refine (Finset.sum_le_sum fun d _ => abs_moebius_real_le_one d).trans ?_
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le_one)
              intro d hd; simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.2⟩
            calc
              ArithmeticFunction.vonMangoldt (N - q * r) * |_|
                ≤ Real.log (N : ℝ) * ∑ d ∈ Finset.Ioc (cutD N) N, if d ^ 2 ∣ q then (1 : ℝ) else 0 :=
                  mul_le_mul hL hd_abs (abs_nonneg _) (by linarith)
              _ = ∑ d ∈ Finset.Ioc (cutD N) N, if d ^ 2 ∣ q then Real.log (N : ℝ) else 0 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
          refine (Finset.sum_le_sum hq_each).trans ?_
          have hqsub : (qSet N j).filter (fun q => q * r < N ∧ Nat.Coprime q r) ⊆
              (Finset.Icc 1 N).filter (fun q => q * r < N) := by
            intro q hq
            have hqI := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqI.1, hqI.2.le⟩, (Finset.mem_filter.mp hq).2.1⟩
          refine (Finset.sum_le_sum_of_subset_of_nonneg hqsub fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfeq : ((Finset.Icc 1 N).filter (fun q => q * r < N)).filter (fun q => d ^ 2 ∣ q) =
              (Finset.Icc 1 N).filter (fun q => q * r < N ∧ d ^ 2 ∣ q) := by
            ext q; simp only [Finset.mem_filter]; tauto
          rw [hfeq]
        calc
          |((ArithmeticFunction.moebius r : ℤ) : ℝ)| * Real.log (r : ℝ) * |_|
            ≤ 1 * Real.log (N : ℝ) *
                (∑ d ∈ Finset.Ioc (cutD N) N,
                  (((Finset.Icc 1 N).filter (fun q => q * r < N ∧ d ^ 2 ∣ q)).card : ℝ) * Real.log (N : ℝ)) := by
              have h1 := abs_moebius_real_le_one r
              have hnn : 0 ≤ ∑ d ∈ Finset.Ioc (cutD N) N,
                  (((Finset.Icc 1 N).filter (fun q => q * r < N ∧ d ^ 2 ∣ q)).card : ℝ) * Real.log (N : ℝ) :=
                Finset.sum_nonneg fun _ _ => by positivity
              gcongr
          _ = ∑ d ∈ Finset.Ioc (cutD N) N,
                (((Finset.Icc 1 N).filter (fun q => q * r < N ∧ d ^ 2 ∣ q)).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
              rw [one_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => by ring
      refine (Finset.sum_le_sum hr_bound).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => by positivity).trans ?_
      rw [Finset.sum_comm]
    refine h1.trans ?_
    have hcard_le : ∀ d ∈ Finset.Ioc (cutD N) N, ∀ r ∈ Finset.Icc 1 N,
        (((Finset.Icc 1 N).filter (fun q => q * r < N ∧ d ^ 2 ∣ q)).card : ℝ) ≤
          (N : ℝ) / ((d : ℝ) ^ 2 * (r : ℝ)) := by
      intro d hd r hr
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hsub : (Finset.Icc 1 N).filter (fun q => q * r < N ∧ d ^ 2 ∣ q) ⊆
          (Finset.Icc 1 (N / (d ^ 2 * r))).image (fun k => d ^ 2 * k) := by
        intro q hq
        obtain ⟨hqI, hqr, hdq⟩ := Finset.mem_filter.mp hq
        rcases hdq with ⟨k, rfl⟩
        have hq1 := (Finset.mem_Icc.mp hqI).1
        refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hq1
          omega
        · exact (Nat.le_div_iff_mul_le (Nat.mul_pos (pow_pos (by omega) 2) (by omega))).mpr
            (by nlinarith)
      have hc : ((Finset.Icc 1 N).filter (fun q => q * r < N ∧ d ^ 2 ∣ q)).card ≤ N / (d ^ 2 * r) := by
        calc
          _ ≤ ((Finset.Icc 1 (N / (d ^ 2 * r))).image (fun k => d ^ 2 * k)).card := Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 (N / (d ^ 2 * r))).card := Finset.card_image_le
          _ = N / (d ^ 2 * r) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      have hcast : (((Finset.Icc 1 N).filter (fun q => q * r < N ∧ d ^ 2 ∣ q)).card : ℝ) ≤
          ((N / (d ^ 2 * r) : ℕ) : ℝ) := by exact_mod_cast hc
      refine hcast.trans ?_
      have hdiv := Nat.cast_div_le (m := N) (n := d ^ 2 * r) (α := ℝ)
      push_cast at hdiv
      exact hdiv
    calc
      ∑ d ∈ Finset.Ioc (cutD N) N, ∑ r ∈ Finset.Icc 1 N,
          (((Finset.Icc 1 N).filter (fun q => q * r < N ∧ d ^ 2 ∣ q)).card : ℝ) * (Real.log (N : ℝ)) ^ 2
        ≤ ∑ d ∈ Finset.Ioc (cutD N) N, ∑ r ∈ Finset.Icc 1 N,
            ((N : ℝ) / ((d : ℝ) ^ 2 * (r : ℝ))) * (Real.log (N : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun r hr =>
            mul_le_mul_of_nonneg_right (hcard_le d hd r hr) (sq_nonneg _)
      _ = (N : ℝ) * (Real.log (N : ℝ)) ^ 2 *
            (∑ d ∈ Finset.Ioc (cutD N) N, (1 : ℝ) / (d : ℝ) ^ 2) *
            (∑ r ∈ Finset.Icc 1 N, (1 : ℝ) / (r : ℝ)) := by
          symm
          rw [show (N : ℝ) * (Real.log (N : ℝ)) ^ 2 *
              (∑ d ∈ Finset.Ioc (cutD N) N, (1 : ℝ) / (d : ℝ) ^ 2) *
              (∑ r ∈ Finset.Icc 1 N, (1 : ℝ) / (r : ℝ)) =
            ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) *
              ((∑ d ∈ Finset.Ioc (cutD N) N, (1 : ℝ) / (d : ℝ) ^ 2) *
                (∑ r ∈ Finset.Icc 1 N, (1 : ℝ) / (r : ℝ))) by ring]
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (1 / (cutD N : ℝ)) * (Real.log (N : ℝ) + 1) := by
          have hsq := sum_inv_sq_Ioc_le (cutD N) N hD1
          have hinv := sum_inv_Icc_le N (by omega)
          have hnn1 : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
          have hnn2 : 0 ≤ ∑ d ∈ Finset.Ioc (cutD N) N, (1 : ℝ) / (d : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hnn3 : 0 ≤ ∑ r ∈ Finset.Icc 1 N, (1 : ℝ) / (r : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          gcongr
      _ ≤ 4 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
          have hD_inv : 1 / (cutD N : ℝ) ≤ 2 / (Real.log (N : ℝ)) ^ 8 := by
            rw [div_le_div_iff₀ (by exact_mod_cast hD1) (by positivity)]
            linarith [hD_ge]
          have hlog_add : Real.log (N : ℝ) + 1 ≤ 2 * Real.log (N : ℝ) := by linarith
          have hstep : (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (1 / (cutD N : ℝ)) * (Real.log (N : ℝ) + 1) ≤
              (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (2 / (Real.log (N : ℝ)) ^ 8) * (2 * Real.log (N : ℝ)) := by
            have h1 : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
            have h2 : 0 ≤ 1 / (cutD N : ℝ) := by positivity
            have h3 : 0 ≤ Real.log (N : ℝ) + 1 := by linarith
            gcongr
          refine hstep.trans ?_
          have hlp : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 5 := by
            have : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
            exact pow_le_pow_right₀ this (by norm_num)
          have hlne : Real.log (N : ℝ) ≠ 0 := by linarith
          have heq : (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (2 / (Real.log (N : ℝ)) ^ 8) * (2 * Real.log (N : ℝ)) =
              4 * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
            field_simp [hlne]; ring
          rw [heq]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hTailB : |tailB| ≤ 16 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
    dsimp only [tailB]
    -- Bound tailB by summing over g ∈ Ioc (cutD N) N, d ∈ Icc 1 (cutD N), r' ∈ Icc 1 (N / g)
    have h1 :
        |∑ r ∈ rSet N,
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
            ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ g ∈ r.divisors.filter (fun g => cutD N < g),
                ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                ∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                  ArithmeticFunction.vonMangoldt (N - q * r)| ≤
        ∑ g ∈ Finset.Ioc (cutD N) N, ∑ d ∈ Finset.Icc 1 (cutD N), ∑ r' ∈ Finset.Icc 1 N,
          ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) ^ 2 * (r' : ℝ))) * (Real.log (N : ℝ)) ^ 2 := by
      -- First bound abs of sum by sum of abs over r ∈ Icc 1 N, d ∈ Icc 1 (cutD N), g ∣ r ∧ g > cutD N
      have houter :
          |∑ r ∈ rSet N,
            ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
              ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r),
                ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
                ∑ g ∈ r.divisors.filter (fun g => cutD N < g),
                  ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                  ∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                    ArithmeticFunction.vonMangoldt (N - q * r)| ≤
          ∑ r ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (cutD N),
            ∑ g ∈ (Finset.Ioc (cutD N) N).filter (fun g => g ∣ r),
              ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ))) * (Real.log (N : ℝ)) ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hr_each : ∀ r ∈ rSet N,
            |((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
              ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r),
                ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
                ∑ g ∈ r.divisors.filter (fun g => cutD N < g),
                  ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                  ∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                    ArithmeticFunction.vonMangoldt (N - q * r)| ≤
            ∑ d ∈ Finset.Icc 1 (cutD N),
              ∑ g ∈ (Finset.Ioc (cutD N) N).filter (fun g => g ∣ r),
                ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ))) * (Real.log (N : ℝ)) ^ 2 := by
          intro r hr
          have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
          have hlogr0 : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hrI.1)
          have hlogrN : Real.log (r : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log (by exact_mod_cast hrI.1) (by exact_mod_cast hrI.2)
          rw [abs_mul, abs_mul, abs_of_nonneg hlogr0]
          have hd_sum :
              |∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r),
                ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
                ∑ g ∈ r.divisors.filter (fun g => cutD N < g),
                  ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                  ∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                    ArithmeticFunction.vonMangoldt (N - q * r)| ≤
              ∑ d ∈ Finset.Icc 1 (cutD N),
                ∑ g ∈ (Finset.Ioc (cutD N) N).filter (fun g => g ∣ r),
                  ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ))) * Real.log (N : ℝ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine (Finset.sum_le_sum fun d hd => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                Finset.sum_nonneg fun _ _ => by positivity)
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
            rw [abs_mul]
            have hmu_d := abs_moebius_real_le_one d
            have hg_sum :
                |∑ g ∈ r.divisors.filter (fun g => cutD N < g),
                  ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                  ∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                    ArithmeticFunction.vonMangoldt (N - q * r)| ≤
                ∑ g ∈ (Finset.Ioc (cutD N) N).filter (fun g => g ∣ r),
                  ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ))) * Real.log (N : ℝ) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              have hgf : r.divisors.filter (fun g => cutD N < g) =
                  (Finset.Ioc (cutD N) N).filter (fun g => g ∣ r) := by
                ext g; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
                constructor
                · rintro ⟨⟨hgr, _⟩, hgD⟩
                  exact ⟨⟨hgD, (Nat.le_of_dvd (by omega) hgr).trans hrI.2⟩, hgr⟩
                · rintro ⟨⟨hgD, _⟩, hgr⟩
                  exact ⟨⟨hgr, by omega⟩, hgD⟩
              rw [hgf]
              refine Finset.sum_le_sum fun g hg => ?_
              have hg1 : 1 ≤ g := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hg).1).1; omega
              rw [abs_mul]
              have hmu_g := abs_moebius_real_le_one g
              have hq_sum :
                  |∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                    ArithmeticFunction.vonMangoldt (N - q * r)| ≤
                  ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ))) * Real.log (N : ℝ) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                have hq_each : ∀ q ∈ (qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                    |ArithmeticFunction.vonMangoldt (N - q * r)| ≤ Real.log (N : ℝ) := by
                  intro q hq
                  have hqI := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
                  rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                  have hqr_pos : 1 ≤ q * r := by nlinarith [hqI.1, hrI.1]
                  exact vonMangoldt_le_log_of_lt (by omega) (by omega)
                refine (Finset.sum_le_sum hq_each).trans ?_
                rw [Finset.sum_const, nsmul_eq_mul]
                apply mul_le_mul_of_nonneg_right _ (by linarith)
                have hsub : (qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q) ⊆
                    (Finset.Icc 1 (N / (d ^ 2 * g * r))).image (fun k => d ^ 2 * g * k) := by
                  intro q hq
                  obtain ⟨hqS, hqr, hdgq⟩ := Finset.mem_filter.mp hq
                  have hq1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hqS).1).1
                  rcases hdgq with ⟨k, rfl⟩
                  refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
                  · by_contra h0
                    have hk0 : k = 0 := by omega
                    rw [hk0, mul_zero] at hq1
                    omega
                  · exact (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) 2) (by omega)) (by omega))).mpr
                      (by nlinarith)
                have hc : ((qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q)).card ≤ N / (d ^ 2 * g * r) := by
                  calc
                    _ ≤ ((Finset.Icc 1 (N / (d ^ 2 * g * r))).image (fun k => d ^ 2 * g * k)).card :=
                      Finset.card_le_card hsub
                    _ ≤ (Finset.Icc 1 (N / (d ^ 2 * g * r))).card := Finset.card_image_le
                    _ = N / (d ^ 2 * g * r) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
                have hcast : (((qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q)).card : ℝ) ≤
                    ((N / (d ^ 2 * g * r) : ℕ) : ℝ) := by exact_mod_cast hc
                refine hcast.trans ?_
                have hdiv := Nat.cast_div_le (m := N) (n := d ^ 2 * g * r) (α := ℝ)
                push_cast at hdiv
                exact hdiv
              calc
                |((ArithmeticFunction.moebius g : ℤ) : ℝ)| * |_|
                  ≤ 1 * (((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ))) * Real.log (N : ℝ)) :=
                    mul_le_mul hmu_g hq_sum (abs_nonneg _) zero_le_one
                _ = _ := one_mul _
            calc
              |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * |_|
                ≤ 1 * (∑ g ∈ (Finset.Ioc (cutD N) N).filter (fun g => g ∣ r),
                    ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ))) * Real.log (N : ℝ)) :=
                  mul_le_mul hmu_d hg_sum (abs_nonneg _) zero_le_one
              _ = _ := one_mul _
          calc
            |((ArithmeticFunction.moebius r : ℤ) : ℝ)| * Real.log (r : ℝ) * |_|
              ≤ 1 * Real.log (N : ℝ) *
                  (∑ d ∈ Finset.Icc 1 (cutD N),
                    ∑ g ∈ (Finset.Ioc (cutD N) N).filter (fun g => g ∣ r),
                      ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ))) * Real.log (N : ℝ)) := by
                have h1 := abs_moebius_real_le_one r
                have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 (cutD N),
                    ∑ g ∈ (Finset.Ioc (cutD N) N).filter (fun g => g ∣ r),
                      ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ))) * Real.log (N : ℝ) :=
                  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
                gcongr
            _ = ∑ d ∈ Finset.Icc 1 (cutD N),
                  ∑ g ∈ (Finset.Ioc (cutD N) N).filter (fun g => g ∣ r),
                    ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ))) * (Real.log (N : ℝ)) ^ 2 := by
                rw [one_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun d _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun g _ => by ring
        refine (Finset.sum_le_sum hr_each).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      refine houter.trans ?_
      -- Swap r, d, g to g, d, r (with g ∣ r), then reindex r = g * r'
      rw [Finset.sum_comm]
      have hswap2 :
          (∑ d ∈ Finset.Icc 1 (cutD N), ∑ r ∈ Finset.Icc 1 N,
            ∑ g ∈ (Finset.Ioc (cutD N) N).filter (fun g => g ∣ r),
              ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ))) * (Real.log (N : ℝ)) ^ 2) =
          ∑ d ∈ Finset.Icc 1 (cutD N), ∑ g ∈ Finset.Ioc (cutD N) N,
            ∑ r ∈ (Finset.Icc 1 N).filter (fun r => g ∣ r),
              ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ))) * (Real.log (N : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun d _ => ?_
        have h1 :
            (∑ r ∈ Finset.Icc 1 N, ∑ g ∈ (Finset.Ioc (cutD N) N).filter (fun g => g ∣ r),
              ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ))) * (Real.log (N : ℝ)) ^ 2) =
            ∑ r ∈ Finset.Icc 1 N, ∑ g ∈ Finset.Ioc (cutD N) N,
              if g ∣ r then ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ))) * (Real.log (N : ℝ)) ^ 2 else 0 :=
          Finset.sum_congr rfl fun r _ => Finset.sum_filter _ _
        rw [h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun g _ => (Finset.sum_filter _ _).symm
      rw [hswap2, Finset.sum_comm]
      refine Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun d _ => ?_
      have hg1 : 1 ≤ g := by have := (Finset.mem_Ioc.mp hg).1; omega
      have hreidx :
          (∑ r ∈ (Finset.Icc 1 N).filter (fun r => g ∣ r),
            ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ))) * (Real.log (N : ℝ)) ^ 2) =
          ∑ r' ∈ Finset.Icc 1 (N / g),
            ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) ^ 2 * (r' : ℝ))) * (Real.log (N : ℝ)) ^ 2 := by
        refine Finset.sum_bij (fun r _ => r / g) ?_ ?_ ?_ ?_
        · intro r hr
          obtain ⟨hrI, hgr⟩ := Finset.mem_filter.mp hr
          obtain ⟨hr1, hrN⟩ := Finset.mem_Icc.mp hrI
          rcases hgr with ⟨r', rfl⟩
          rw [Nat.mul_div_cancel_left r' (by omega), Finset.mem_Icc]
          refine ⟨?_, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hrN)⟩
          by_contra h0
          have hr'0 : r' = 0 := by omega
          rw [hr'0, mul_zero] at hr1
          omega
        · intro r1 hr1 r2 hr2 heq
          calc
            r1 = g * (r1 / g) := (Nat.mul_div_cancel' (Finset.mem_filter.mp hr1).2).symm
            _ = g * (r2 / g) := by rw [heq]
            _ = r2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr2).2
        · intro r' hr'
          obtain ⟨hr1, hrhi⟩ := Finset.mem_Icc.mp hr'
          refine ⟨g * r', ?_, Nat.mul_div_cancel_left r' (by omega)⟩
          rw [Finset.mem_filter, Finset.mem_Icc]
          have h1 := (Nat.le_div_iff_mul_le (show 0 < g by omega)).mp hrhi
          exact ⟨⟨Nat.mul_pos (by omega) hr1, by linarith [show r' * g = g * r' by ring]⟩, dvd_mul_right g r'⟩
        · intro r hr
          have hgr := (Finset.mem_filter.mp hr).2
          have hr_eq : (r : ℝ) = (g : ℝ) * ((r / g : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hgr).symm
          rw [hr_eq]; ring
      rw [hreidx]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.div_le_self N g)) fun _ _ _ => by positivity
    refine h1.trans ?_
    calc
      ∑ g ∈ Finset.Ioc (cutD N) N, ∑ d ∈ Finset.Icc 1 (cutD N), ∑ r' ∈ Finset.Icc 1 N,
          ((N : ℝ) / ((d : ℝ) ^ 2 * (g : ℝ) ^ 2 * (r' : ℝ))) * (Real.log (N : ℝ)) ^ 2
        = (N : ℝ) * (Real.log (N : ℝ)) ^ 2 *
            (∑ g ∈ Finset.Ioc (cutD N) N, (1 : ℝ) / (g : ℝ) ^ 2) *
            (∑ d ∈ Finset.Icc 1 (cutD N), (1 : ℝ) / (d : ℝ) ^ 2) *
            (∑ r' ∈ Finset.Icc 1 N, (1 : ℝ) / (r' : ℝ)) := by
          symm
          rw [show (N : ℝ) * (Real.log (N : ℝ)) ^ 2 *
              (∑ g ∈ Finset.Ioc (cutD N) N, (1 : ℝ) / (g : ℝ) ^ 2) *
              (∑ d ∈ Finset.Icc 1 (cutD N), (1 : ℝ) / (d : ℝ) ^ 2) *
              (∑ r' ∈ Finset.Icc 1 N, (1 : ℝ) / (r' : ℝ)) =
            ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) *
              ((∑ g ∈ Finset.Ioc (cutD N) N, (1 : ℝ) / (g : ℝ) ^ 2) *
                ((∑ d ∈ Finset.Icc 1 (cutD N), (1 : ℝ) / (d : ℝ) ^ 2) *
                  (∑ r' ∈ Finset.Icc 1 N, (1 : ℝ) / (r' : ℝ)))) by ring]
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r' _ => by ring
      _ ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (1 / (cutD N : ℝ)) * 2 * (Real.log (N : ℝ) + 1) := by
          have hg := sum_inv_sq_Ioc_le (cutD N) N hD1
          have hd := sum_inv_sq_Icc_le (cutD N)
          have hr := sum_inv_Icc_le N (by omega)
          have hnn0 : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
          have hnn1 : 0 ≤ ∑ g ∈ Finset.Ioc (cutD N) N, (1 : ℝ) / (g : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hnn2 : 0 ≤ ∑ d ∈ Finset.Icc 1 (cutD N), (1 : ℝ) / (d : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hnn3 : 0 ≤ ∑ r' ∈ Finset.Icc 1 N, (1 : ℝ) / (r' : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          gcongr
      _ ≤ 16 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
          have hD_inv : 1 / (cutD N : ℝ) ≤ 2 / (Real.log (N : ℝ)) ^ 8 := by
            rw [div_le_div_iff₀ (by exact_mod_cast hD1) (by positivity)]
            linarith [hD_ge]
          have hlog_add : Real.log (N : ℝ) + 1 ≤ 2 * Real.log (N : ℝ) := by linarith
          have hstep : (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (1 / (cutD N : ℝ)) * 2 * (Real.log (N : ℝ) + 1) ≤
              (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (2 / (Real.log (N : ℝ)) ^ 8) * 2 * (2 * Real.log (N : ℝ)) := by
            have h1 : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
            have h2 : 0 ≤ 1 / (cutD N : ℝ) := by positivity
            have h3 : 0 ≤ Real.log (N : ℝ) + 1 := by linarith
            gcongr
          refine hstep.trans ?_
          have hlne : Real.log (N : ℝ) ≠ 0 := by linarith
          have heq : (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (2 / (Real.log (N : ℝ)) ^ 8) * 2 * (2 * Real.log (N : ℝ)) =
              8 * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
            field_simp [hlne]; ring
          rw [heq]
          have h1 : 8 * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 ≤ 8 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_right₀ (by linarith) (by norm_num))
          have h2 : 8 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 ≤ 16 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          exact h1.trans h2
  calc
    |tailA + tailB| ≤ |tailA| + |tailB| := abs_add_le _ _
    _ ≤ 4 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 + 16 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
        exact add_le_add hTailA hTailB
    _ = 20 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by ring

/-- Number of prime powers `< N` that share a prime factor with `N` is at most `(Nat.log 2 N + 1)^2`. -/
lemma card_bad_prime_powers_le (N : ℕ) (hN : 2 ≤ N) :
    ((Finset.Ico 1 N).filter (fun n => ¬ Nat.Coprime n N ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card ≤
      (Nat.log 2 N + 1) ^ 2 := by
  let S := (N.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 N + 1)).image (fun pk => pk.1 ^ pk.2)
  have hsub : (Finset.Ico 1 N).filter (fun n => ¬ Nat.Coprime n N ∧ ArithmeticFunction.vonMangoldt n ≠ 0) ⊆ S := by
    intro n hn
    obtain ⟨hnI, hncop, hvm⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hnI
    have hpp : IsPrimePow n := by
      by_contra h
      exact hvm (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)
    rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk, rfl⟩
    have hpN : p ∣ N := by
      by_contra hnot
      exact hncop ((hp.coprime_iff_not_dvd.mpr hnot).pow_left k)
    have hk_le : k ≤ Nat.log 2 N + 1 := by
      have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      have hlt : 2 ^ k < N := lt_of_le_of_lt h2k hnN
      have hlog : k ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hlt.le
      omega
    refine Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr ⟨hk, hk_le⟩⟩, rfl⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩
  have hpf : N.primeFactors.card ≤ Nat.log 2 N := by
    have hprod : 2 ^ N.primeFactors.card ≤ N := by
      calc
        2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hprod
  calc
    ((Finset.Ico 1 N).filter (fun n => ¬ Nat.Coprime n N ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ (N.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 N + 1)).card := Finset.card_image_le
    _ = N.primeFactors.card * (Nat.log 2 N + 1) := by
        rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ (Nat.log 2 N + 1) * (Nat.log 2 N + 1) := Nat.mul_le_mul_right _ (by omega)
    _ = (Nat.log 2 N + 1) ^ 2 := by ring

/-- Tail C bound: dropping `(q, N) = 1` and restricting to `(d, N) = 1 ∧ (r, N) = 1`
    costs at most `O(N^{0.495} (log N)^{20})`. -/
lemma abs_truncCop_sub_truncAll_le {N j : ℕ} (hN : 1000 ≤ N) :
    |term1TruncCop N j - term1TruncAll N j| ≤
      4 * (N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN1 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have he2 : Real.exp 2 ≤ (N : ℝ) := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at this
  -- Express term1TruncCop - term1TruncAll as a signed sum over (r, d, g, q) where ¬ Coprime (q * r) N
  have hdiff :
      |term1TruncCop N j - term1TruncAll N j| ≤
      ∑ r ∈ rSet N, ∑ d ∈ Finset.Icc 1 (cutD N), ∑ g ∈ Finset.Icc 1 (cutD N),
        ∑ q ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ ¬ Nat.Coprime (q * r) N),
          ArithmeticFunction.vonMangoldt (N - q * r) * Real.log (N : ℝ) := by
    unfold term1TruncCop term1TruncAll
    rw [show ∀ a b : ℝ, -a - -b = -(a - b) by intros; ring, abs_neg]
    -- Rewrite both sums over r ∈ rSet N, d ∈ Icc 1 (cutD N), g ∈ r.divisors.filter (≤ cutD N), q ∈ Ico (2^j) (2^(j+1))
    have hrew1 :
        (∑ r ∈ rSet N,
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
            ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N),
                ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                ∑ q ∈ (qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                  ArithmeticFunction.vonMangoldt (N - q * r)) =
        ∑ r ∈ rSet N, ∑ d ∈ Finset.Icc 1 (cutD N), ∑ g ∈ Finset.Icc 1 (cutD N),
          ∑ q ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N),
            if Nat.Coprime d r ∧ g ∣ r ∧ d ^ 2 * g ∣ q ∧ Nat.Coprime q N then
              ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
                ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                ArithmeticFunction.vonMangoldt (N - q * r)
            else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hdr : Nat.Coprime d r
      · rw [if_pos hdr, Finset.mul_sum, Finset.mul_sum]
        have hg_eq : r.divisors.filter (fun g => g ≤ cutD N) =
            (Finset.Icc 1 (cutD N)).filter (fun g => g ∣ r) := by
          ext g; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hgr, _⟩, hgD⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hgr (by omega), hgD⟩, hgr⟩
          · rintro ⟨⟨_, hgD⟩, hgr⟩; exact ⟨⟨hgr, by omega⟩, hgD⟩
        rw [hg_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hgr : g ∣ r
        · rw [if_pos hgr, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          have hq_eq : (qSet N j).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q) =
              ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N)).filter
                (fun q => d ^ 2 * g ∣ q ∧ Nat.Coprime q N) := by
            ext q; simp only [qSet, Finset.mem_filter, Finset.mem_Ico]
            have h2j1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
            constructor
            · rintro ⟨⟨_, hqN, h2j, h2j'⟩, hqr, hdg⟩
              exact ⟨⟨⟨h2j, h2j'⟩, hqr⟩, hdg, hqN⟩
            · rintro ⟨⟨⟨h2j, h2j'⟩, hqr⟩, hdg, hqN⟩
              have hqNlt : q < N := by nlinarith
              exact ⟨⟨⟨h2j1.trans h2j, hqNlt⟩, hqN, h2j, h2j'⟩, hqr, hdg⟩
          rw [hq_eq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hcond : d ^ 2 * g ∣ q ∧ Nat.Coprime q N
          · rw [if_pos hcond, if_pos ⟨hdr, hgr, hcond.1, hcond.2⟩]; ring
          · rw [if_neg hcond, if_neg (by tauto)]
        · rw [if_neg hgr]
          exact (Finset.sum_eq_zero fun q _ => by rw [if_neg (by tauto)]).symm
      · rw [if_neg hdr]
        exact (Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun q _ => by rw [if_neg (by tauto)]).symm
    have hrew2 :
        (∑ r ∈ (rSet N).filter (fun r => Nat.Coprime r N),
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
            ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N),
                ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                ∑ q ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                  ArithmeticFunction.vonMangoldt (N - q * r)) =
        ∑ r ∈ rSet N, ∑ d ∈ Finset.Icc 1 (cutD N), ∑ g ∈ Finset.Icc 1 (cutD N),
          ∑ q ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N),
            if Nat.Coprime r N ∧ Nat.Coprime d r ∧ Nat.Coprime d N ∧ g ∣ r ∧ d ^ 2 * g ∣ q then
              ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
                ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                ArithmeticFunction.vonMangoldt (N - q * r)
            else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      by_cases hrN : Nat.Coprime r N
      · rw [if_pos hrN, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hdcond : Nat.Coprime d r ∧ Nat.Coprime d N
        · rw [if_pos hdcond, Finset.mul_sum, Finset.mul_sum]
          have hg_eq : r.divisors.filter (fun g => g ≤ cutD N) =
              (Finset.Icc 1 (cutD N)).filter (fun g => g ∣ r) := by
            ext g; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hgr, _⟩, hgD⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hgr (by omega), hgD⟩, hgr⟩
            · rintro ⟨⟨_, hgD⟩, hgr⟩; exact ⟨⟨hgr, by omega⟩, hgD⟩
          rw [hg_eq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun g _ => ?_
          by_cases hgr : g ∣ r
          · rw [if_pos hgr, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            have hq_eq : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q) =
                ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N)).filter
                  (fun q => d ^ 2 * g ∣ q) := by
              ext q; simp only [Finset.mem_filter]; tauto
            rw [hq_eq, Finset.sum_filter]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hdg : d ^ 2 * g ∣ q
            · rw [if_pos hdg, if_pos ⟨hrN, hdcond.1, hdcond.2, hgr, hdg⟩]; ring
            · rw [if_neg hdg, if_neg (by tauto)]
          · rw [if_neg hgr]
            exact (Finset.sum_eq_zero fun q _ => by rw [if_neg (by tauto)]).symm
        · rw [if_neg hdcond]
          exact (Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun q _ => by rw [if_neg (by tauto)]).symm
      · rw [if_neg hrN]
        exact (Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun g _ =>
          Finset.sum_eq_zero fun q _ => by rw [if_neg (by tauto)]).symm
    rw [hrew1, hrew2, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    have hlogr0 : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hrI.1)
    have hlogrN : Real.log (r : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast hrI.1) (by exact_mod_cast hrI.2)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hqf : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ ¬ Nat.Coprime (q * r) N) =
        ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N)).filter (fun q => ¬ Nat.Coprime (q * r) N) := by
      ext q; simp only [Finset.mem_filter]; tauto
    rw [hqf]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases hcop_qr : Nat.Coprime (q * r) N
    · rw [if_neg (not_not.mpr hcop_qr)]
      have hqN : Nat.Coprime q N := (Nat.coprime_mul_iff_left.mp hcop_qr).1
      have hrN : Nat.Coprime r N := (Nat.coprime_mul_iff_left.mp hcop_qr).2
      have heq_cond :
          (Nat.Coprime d r ∧ g ∣ r ∧ d ^ 2 * g ∣ q ∧ Nat.Coprime q N) ↔
          (Nat.Coprime r N ∧ Nat.Coprime d r ∧ Nat.Coprime d N ∧ g ∣ r ∧ d ^ 2 * g ∣ q) := by
        constructor
        · rintro ⟨hdr, hgr, hdg, _⟩
          have hdq : d ∣ q := ((dvd_pow_self d (by norm_num : 2 ≠ 0)).trans (dvd_mul_right _ _)).trans hdg
          exact ⟨hrN, hdr, Nat.Coprime.coprime_dvd_left hdq hqN, hgr, hdg⟩
        · rintro ⟨_, hdr, _, hgr, hdg⟩
          exact ⟨hdr, hgr, hdg, hqN⟩
      by_cases hc : Nat.Coprime d r ∧ g ∣ r ∧ d ^ 2 * g ∣ q ∧ Nat.Coprime q N
      · rw [if_pos hc, if_pos (heq_cond.mp hc), sub_self, abs_zero]
      · rw [if_neg hc, if_neg (mt heq_cond.mpr hc), sub_self, abs_zero]
    · rw [if_pos hcop_qr]
      have hterm_le :
          |((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
            ArithmeticFunction.vonMangoldt (N - q * r)| ≤
          ArithmeticFunction.vonMangoldt (N - q * r) * Real.log (N : ℝ) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hlogr0,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have h1 := abs_moebius_real_le_one r
        have h2 := abs_moebius_real_le_one d
        have h3 := abs_moebius_real_le_one g
        have hvm0 : 0 ≤ ArithmeticFunction.vonMangoldt (N - q * r) := ArithmeticFunction.vonMangoldt_nonneg
        calc
          |((ArithmeticFunction.moebius r : ℤ) : ℝ)| * Real.log (r : ℝ) *
              |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * |((ArithmeticFunction.moebius g : ℤ) : ℝ)| *
              ArithmeticFunction.vonMangoldt (N - q * r)
            ≤ 1 * Real.log (N : ℝ) * 1 * 1 * ArithmeticFunction.vonMangoldt (N - q * r) := by gcongr
          _ = ArithmeticFunction.vonMangoldt (N - q * r) * Real.log (N : ℝ) := by ring
      split_ifs
      · rw [sub_self, abs_zero]; positivity
      · rw [sub_zero]; exact hterm_le
      · rw [zero_sub, abs_neg]; exact hterm_le
      · rw [sub_self, abs_zero]; positivity
  refine hdiff.trans ?_
  -- For each r ∈ rSet N, count q with q * r < N, ¬ Coprime (q * r) N, Λ(N - q * r) ≠ 0:
  -- map q ↦ N - q * r injects into bad prime powers!
  have hinner_q : ∀ r ∈ rSet N,
      ∑ q ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ ¬ Nat.Coprime (q * r) N),
        ArithmeticFunction.vonMangoldt (N - q * r) * Real.log (N : ℝ) ≤
      ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    let bad := (Finset.Ico 1 N).filter (fun n => ¬ Nat.Coprime n N ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
    let Qbad := ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ ¬ Nat.Coprime (q * r) N)).filter
      (fun q => ArithmeticFunction.vonMangoldt (N - q * r) ≠ 0)
    have hsum_eq :
        (∑ q ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ ¬ Nat.Coprime (q * r) N),
          ArithmeticFunction.vonMangoldt (N - q * r) * Real.log (N : ℝ)) =
        ∑ q ∈ Qbad, ArithmeticFunction.vonMangoldt (N - q * r) * Real.log (N : ℝ) := by
      dsimp [Qbad]
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h0 : ArithmeticFunction.vonMangoldt (N - q * r) = 0
      · rw [if_neg (not_not.mpr h0), h0, zero_mul]
      · rw [if_pos h0]
    rw [hsum_eq]
    have hcard_le : Qbad.card ≤ bad.card := by
      apply Finset.card_le_card_of_injOn (fun q => N - q * r)
      · intro q hq
        obtain ⟨hq1, hvm⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqI, hqr, hncop⟩ := Finset.mem_filter.mp hq1
        have hqpos : 1 ≤ q := (Nat.one_le_pow j 2 (by norm_num)).trans (Finset.mem_Ico.mp hqI).1
        have hqr_pos : 1 ≤ q * r := by nlinarith
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
        dsimp only
        refine ⟨⟨by omega, by omega⟩, ?_, hvm⟩
        intro hcop_n
        apply hncop
        have h1 : Nat.gcd (q * r) N = Nat.gcd (N - q * r) N := by
          have hg : Nat.gcd (N - q * r) N ∣ q * r := by
            have hd1 : Nat.gcd (N - q * r) N ∣ N - q * r := Nat.gcd_dvd_left _ _
            have hd2 : Nat.gcd (N - q * r) N ∣ N := Nat.gcd_dvd_right _ _
            have hsub : N - (N - q * r) = q * r := by omega
            have hd3 : Nat.gcd (N - q * r) N ∣ N - (N - q * r) := Nat.dvd_sub hd2 hd1
            rwa [hsub] at hd3
          have hg2 : Nat.gcd (q * r) N ∣ N - q * r :=
            Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
          exact Nat.dvd_antisymm
            (Nat.dvd_gcd hg2 (Nat.gcd_dvd_right _ _))
            (Nat.dvd_gcd hg (Nat.gcd_dvd_right _ _))
        change Nat.gcd (q * r) N = 1
        rw [h1]
        exact hcop_n
      · intro q1 hq1 q2 hq2 heq
        dsimp only at heq
        have hqr1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2.1
        have hqr2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2.1
        have hmul : q1 * r = q2 * r := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
    have hcard_bad : (Qbad.card : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 := by
      have hc := hcard_le.trans (card_bad_prime_powers_le N (by omega))
      exact_mod_cast hc
    calc
      ∑ q ∈ Qbad, ArithmeticFunction.vonMangoldt (N - q * r) * Real.log (N : ℝ)
        ≤ ∑ _q ∈ Qbad, (Real.log (N : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqI := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
          have hqpos : 1 ≤ q := (Nat.one_le_pow j 2 (by norm_num)).trans hqI.1
          have hqr_pos : 1 ≤ q * r := by nlinarith
          have hL : ArithmeticFunction.vonMangoldt (N - q * r) ≤ Real.log (N : ℝ) :=
            vonMangoldt_le_log_of_lt (by omega) (by omega)
          calc
            ArithmeticFunction.vonMangoldt (N - q * r) * Real.log (N : ℝ)
              ≤ Real.log (N : ℝ) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right hL (by linarith)
            _ = (Real.log (N : ℝ)) ^ 2 := by ring
      _ = (Qbad.card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_bad (sq_nonneg _)
  have hrcard : ((rSet N).card : ℝ) ≤ (N : ℝ) ^ (495 / 1000 : ℝ) := by
    have hsub : rSet N ⊆ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ (495 / 1000 : ℝ))) := by
      intro r hr
      obtain ⟨hrI, _, hhi⟩ := Finset.mem_filter.mp hr
      rw [Finset.mem_Icc]
      refine ⟨(Finset.mem_Icc.mp hrI).1, Nat.le_floor ?_⟩
      have hcast : ((r ^ (200 : ℕ) : ℕ) : ℝ) ≤ ((N ^ (99 : ℕ) : ℕ) : ℝ) := Nat.cast_le.mpr hhi
      rw [Nat.cast_pow (m := r), Nat.cast_pow (m := N)] at hcast
      have h1 : (r : ℝ) ^ ((200 : ℕ) : ℝ) ≤ (N : ℝ) ^ ((99 : ℕ) : ℝ) := by
        rwa [Real.rpow_natCast, Real.rpow_natCast]
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg r) _) h1 (show (0 : ℝ) ≤ 1 / 200 by norm_num)
      rw [← Real.rpow_mul (Nat.cast_nonneg r), ← Real.rpow_mul hN0.le,
        show ((200 : ℕ) : ℝ) * (1 / 200 : ℝ) = 1 by norm_num, Real.rpow_one,
        show ((99 : ℕ) : ℝ) * (1 / 200 : ℝ) = (495 / 1000 : ℝ) by norm_num] at h2
      exact h2
    have hc : (rSet N).card ≤ Nat.floor ((N : ℝ) ^ (495 / 1000 : ℝ)) := by
      have := Finset.card_le_card hsub
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact (show ((rSet N).card : ℝ) ≤ (Nat.floor ((N : ℝ) ^ (495 / 1000 : ℝ)) : ℝ) by exact_mod_cast hc).trans
      (Nat.floor_le (by positivity))
  have hlog2 : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
      have : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp 1 < 3 := Real.exp_one_lt_three
        have h2 : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h1 := Real.log_lt_log (Real.exp_pos _) this
      rwa [Real.log_exp] at h1
    have hnat : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      rwa [le_div_iff₀ (by linarith)]
    have hnat2 : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) - 1 := by
      have hdiv : Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) - 1 := by
        -- Actually Nat.log 2 N + 1 ≤ 2 * log N since log 2 > 0.69 > 1/2!
        have hl2' : (2 / 3 : ℝ) < Real.log 2 := by
          have : Real.exp (2 / 3 : ℝ) < 2 := by
            have h3 : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 2 := by
              rw [← Real.exp_nat_mul]; norm_num
            have he2 : Real.exp 2 < 8 := by
              have h1 := Real.exp_one_lt_d9
              have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
              have hpos : 0 < Real.exp 1 := Real.exp_pos 1
              nlinarith
            nlinarith [sq_nonneg (Real.exp (2 / 3 : ℝ)), Real.exp_pos (2 / 3 : ℝ),
              show Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp (2 / 3 : ℝ) * Real.exp (2 / 3 : ℝ) ^ 2 by ring]
          have h1 := Real.log_lt_log (Real.exp_pos _) this
          rwa [Real.log_exp] at h1
        have hd : Real.log (N : ℝ) / Real.log 2 ≤ (3 / 2 : ℝ) * Real.log (N : ℝ) := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        linarith
      linarith
    push_cast; linarith
  have hD_le : (cutD N : ℝ) ≤ (Real.log (N : ℝ)) ^ 8 := Nat.floor_le (by positivity)
  calc
    ∑ r ∈ rSet N, ∑ d ∈ Finset.Icc 1 (cutD N), ∑ g ∈ Finset.Icc 1 (cutD N),
        ∑ q ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ ¬ Nat.Coprime (q * r) N),
          ArithmeticFunction.vonMangoldt (N - q * r) * Real.log (N : ℝ)
      ≤ ∑ _r ∈ rSet N, ∑ _d ∈ Finset.Icc 1 (cutD N), ∑ _g ∈ Finset.Icc 1 (cutD N),
          (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          hinner_q r hr
    _ = ((rSet N).card : ℝ) * (cutD N : ℝ) * (cutD N : ℝ) *
          (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2) := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring
    _ ≤ (N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 8 * (Real.log (N : ℝ)) ^ 8 *
          ((2 * Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 2) := by
        have hnn1 : 0 ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hsq : ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * Real.log (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hnn1 hlog2 2
        gcongr
    _ = 4 * (N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 := by ring

end
end RedAMovingCut
