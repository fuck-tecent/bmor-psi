import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Support module for the mathematics of Visio-Vanitas, adapted from the sieve
parity toolkit. The upstream namespaces, declarations and proofs are kept
verbatim; only comments, file level resource settings and upstream audit
commands were removed.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/ZArith/Chebyshev.lean
-/

open scoped BigOperators

namespace ZArith

lemma factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)

lemma log_factorial_le (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast factorial_le_pow_self n
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  calc
    Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hpos h1
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hstep : Real.log ((k + 1 : ℕ).factorial : ℝ) =
        Real.log (k + 1 : ℝ) + Real.log (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.log_mul hk1_pos.ne' hfac_pos.ne']
    have hlog_diff : (k : ℝ) * (Real.log (k + 1 : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
      have hdiv : Real.log ((k + 1 : ℝ) / (k : ℝ)) ≤ (k + 1 : ℝ) / (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiv hk_pos.le
      have hsimp : (k : ℝ) * ((k + 1 : ℝ) / (k : ℝ) - 1) = 1 := by
        field_simp [hk_pos.ne']
        ring
      linarith
    rw [hstep, Nat.cast_add, Nat.cast_one]
    linarith

lemma primorial_le_four_pow (n : ℕ) :
    (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p) ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      by_cases heven : Even (k + 3)
      · have hnotp : ¬ Nat.Prime (k + 3) := by
          intro hp
          obtain ⟨m, hm⟩ := heven
          have h2 : 2 ∣ k + 3 := ⟨m, by omega⟩
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
          omega
        have hsub : (Finset.Icc 1 (k + 3)).filter Nat.Prime =
            (Finset.Icc 1 (k + 2)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hlt
            have heq : p = k + 3 := by omega
            exact hnotp (heq ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [hsub]
        exact (ih (k + 2) (by omega)).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      · obtain ⟨m, hm⟩ : ∃ m, k + 3 = 2 * m + 1 := by
          refine ⟨(k + 3) / 2, ?_⟩
          have hmod : (k + 3) % 2 = 1 := by
            by_contra h0
            apply heven
            exact ⟨(k + 3) / 2, by omega⟩
          omega
        have hm1 : 1 ≤ m := by omega
        have hsplit : (Finset.Icc 1 (2 * m + 1)).filter Nat.Prime =
            (Finset.Icc 1 (m + 1)).filter Nat.Prime ∪
            (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ m + 1
            · left; exact ⟨⟨h1, hle⟩, hp⟩
            · right; exact ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
            · exact ⟨⟨h1, by omega⟩, hp⟩
            · exact ⟨⟨by omega, h2⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
            ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
          omega
        rw [hm, hsplit, Finset.prod_union hdisj]
        have hlow : (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) ≤ 4 ^ (m + 1) :=
          ih (m + 1) (by omega)
        have hdvd : (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ∣
            Nat.choose (2 * m + 1) m := by
          refine Finset.prod_primes_dvd _ ?_ ?_
          · intro p hp
            exact (Finset.mem_filter.mp hp).2.prime
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hIoc, hpPrime⟩
            rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
            have hfac_eq := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
            have hsub_eq : 2 * m + 1 - m = m + 1 := by omega
            rw [hsub_eq] at hfac_eq
            have hdvd_num : p ∣ (2 * m + 1).factorial := hpPrime.dvd_factorial.mpr hhi
            rw [← hfac_eq] at hdvd_num
            have hndvd1 : ¬ p ∣ m.factorial := by
              rw [hpPrime.dvd_factorial]; omega
            have hndvd2 : ¬ p ∣ (m + 1).factorial := by
              rw [hpPrime.dvd_factorial]; omega
            have h1 := (hpPrime.dvd_mul.mp hdvd_num).resolve_right hndvd2
            exact (hpPrime.dvd_mul.mp h1).resolve_right hndvd1
        have hchoose_pos : 0 < Nat.choose (2 * m + 1) m :=
          Nat.choose_pos (by omega)
        have hchoose_le : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
          have hsum := Nat.sum_range_choose (2 * m + 1)
          have hmem1 : m ∈ Finset.range (2 * m + 2) := by
            simp only [Finset.mem_range]; omega
          have hmem2 : m + 1 ∈ Finset.range (2 * m + 2) := by
            simp only [Finset.mem_range]; omega
          have hne : m ≠ m + 1 := by omega
          have hpair : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
              ∑ i ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) i := by
            have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            calc
              Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1)
                  = ∑ i ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) i := by
                    rw [Finset.sum_pair hne]
              _ ≤ ∑ i ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) i :=
                    Finset.sum_le_sum_of_subset hsub
          have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
            have hsub_eq : 2 * m + 1 - m = m + 1 := by omega
            rwa [hsub_eq] at this
          rw [hsym, hsum] at hpair
          have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
            rw [pow_succ', pow_mul]
            norm_num
          omega
        have hhigh : (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ≤ 4 ^ m :=
          (Nat.le_of_dvd hchoose_pos hdvd).trans hchoose_le
        calc
          (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) *
              (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p)
              ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hlow hhigh
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

lemma theta_le_two_mul (n : ℕ) :
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) ≤ 2 * (n : ℝ) := by
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => Nat.Prime.pos (Finset.mem_filter.mp hp).2)
  have hlog_prod : (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) =
      Real.log ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast Nat.Prime.ne_zero (Finset.mem_filter.mp hp).2
  have hle : ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast primorial_le_four_pow n
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    push_cast
    linarith
  calc
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ))
        = Real.log ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) := hlog_prod
    _ ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hprod_pos hle
    _ = (n : ℝ) * Real.log 4 := Real.log_pow 4 n
    _ ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg n)
    _ = 2 * (n : ℝ) := by ring

lemma log_le_two_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at h1
  linarith

lemma sum_log_div_sq_tail (n : ℕ) :
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 8 := by
  have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆ Finset.Icc 2 n := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIcc, hpPrime⟩
    exact Finset.mem_Icc.mpr ⟨hpPrime.two_le, (Finset.mem_Icc.mp hIcc).2⟩
  have hnn : ∀ m ∈ Finset.Icc 2 n, 0 ≤ Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    intro m hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hle1 : (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnn m hm)
  have hterm : ∀ m ∈ Finset.Icc 2 n,
      Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
    intro m hm
    have hm2N : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2N
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ m - 1 := by omega
      exact_mod_cast this
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsq1_pos : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
    have hsq_le : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt (by rw [hcast]; linarith)
    have hdiff_id : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
      calc
        _ = Real.sqrt (m : ℝ) ^ 2 - Real.sqrt ((m - 1 : ℕ) : ℝ) ^ 2 := by ring
        _ = (m : ℝ) - ((m - 1 : ℕ) : ℝ) := by
            rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_pos.le]
        _ = 1 := by rw [hcast]; ring
    have hinv_diff : 1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ)) ≤
        1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) := by
      have h1 : 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) =
          1 / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) := by
        have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by positivity
        field_simp [hsq_pos.ne', hsq1_pos.ne', hsum_pos.ne']
        linarith
      rw [h1]
      apply one_div_le_one_div_of_le (by positivity)
      have hprod : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        calc
          Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)
              ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
                mul_le_mul_of_nonneg_right hsq_le hsq_pos.le
          _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      have hsum : Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
        linarith
      nlinarith [mul_le_mul hprod hsum (by positivity) (by positivity)]
    have hlog : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := log_le_two_sqrt (m : ℝ) hm_pos
    have hden : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
    have hstep1 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        (2 * Real.sqrt (m : ℝ)) / ((m : ℝ) * ((m : ℝ) / 2)) := by
      refine div_le_div₀ (by positivity) hlog (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hden hm_pos.le
    have hstep2 : (2 * Real.sqrt (m : ℝ)) / ((m : ℝ) * ((m : ℝ) / 2)) =
        4 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      field_simp [hm_pos.ne', hsq_pos.ne']
      nlinarith
    have hstep3 : 4 / ((m : ℝ) * Real.sqrt (m : ℝ)) =
        8 * (1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ))) := by ring
    linarith
  have hteles : ∀ N : ℕ,
      (∑ m ∈ Finset.Icc 2 N,
        (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ))) ≤ 1 := by
    intro N
    by_cases hN : N < 2
    · have hE : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hE, Finset.sum_empty]
      norm_num
    · have hsum_eq : ∀ M : ℕ, 1 ≤ M →
          (∑ m ∈ Finset.Icc 2 (M + 1),
            (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ))) =
          1 - 1 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base =>
          have h2 : Finset.Icc 2 2 = {2} := by decide
          rw [h2, Finset.sum_singleton]
          norm_num
        | succ r hr ihr =>
          have hIr : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnm : r + 2 ∉ Finset.Icc 2 (r + 1) := by simp only [Finset.mem_Icc]; omega
          rw [hIr, Finset.sum_insert hnm, ihr]
          have hsub1 : r + 2 - 1 = r + 1 := by omega
          rw [hsub1]
          ring
      have hNeq : N = (N - 1) + 1 := by omega
      rw [hNeq, hsum_eq (N - 1) (by omega)]
      have : (0 : ℝ) ≤ 1 / Real.sqrt (((N - 1) + 1 : ℕ) : ℝ) := by positivity
      linarith
  calc
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
        ≤ ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := hle1
    _ ≤ ∑ m ∈ Finset.Icc 2 n,
          8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 8 * ∑ m ∈ Finset.Icc 2 n,
          (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left (hteles n) (by norm_num)
    _ = 8 := by ring

lemma factorization_factorial_bounds (n p : ℕ) (hp : Nat.Prime p) (hpn : p ≤ n) :
    ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) ∧
    (n.factorial.factorization p : ℝ) ≤
      (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hlt : n < p ^ (n + 1) := by
    calc
      n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
      _ ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp.two_le (n + 1)
  have hlog_lt : Nat.log p n < n + 1 :=
    Nat.log_lt_of_lt_pow (by have := hp.pos; omega) hlt
  have : Fact p.Prime := ⟨hp⟩
  have hleg : n.factorial.factorization p = ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i := by
    rw [Nat.factorization_def _ hp]
    exact multiplicity_factorial hlog_lt
  have h1mem : 1 ∈ Finset.Ico 1 (n + 1) := by
    simp only [Finset.mem_Ico]; have := hp.two_le; omega
  constructor
  · rw [hleg]
    have hle : n / p ^ 1 ≤ ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i :=
      Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
    rw [pow_one] at hle
    exact_mod_cast hle
  · rw [hleg, Nat.cast_sum]
    have hsplit : Finset.Ico 1 (n + 1) = insert 1 (Finset.Ico 2 (n + 1)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; have := hp.two_le; omega
    have hnm : 1 ∉ Finset.Ico 2 (n + 1) := by simp only [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert hnm, pow_one]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hfirst : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
    have htail : (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ)) ≤
        (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hle_sum : (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ)) ≤
          ∑ i ∈ Finset.Ico 2 (n + 1), (n : ℝ) / (p : ℝ) ^ i := by
        apply Finset.sum_le_sum
        intro i _
        have h := (Nat.cast_div_le (m := n) (n := p ^ i) (α := ℝ))
        simpa [Nat.cast_pow] using h
      have hgeom : (∑ i ∈ Finset.Ico 2 (n + 1), ((1 : ℝ) / (p : ℝ)) ^ i) ≤
          1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hr_lt : (1 : ℝ) / (p : ℝ) < 1 := by
          rw [div_lt_one hp_pos]; linarith
        have hsub : Finset.Ico 2 (n + 1) ⊆ (Finset.range (n + 1)).image (fun k => k + 2) := by
          intro i hi
          rcases Finset.mem_Ico.mp hi with ⟨h2, hhi⟩
          exact Finset.mem_image.mpr ⟨i - 2, Finset.mem_range.mpr (by omega), by omega⟩
        calc
          (∑ i ∈ Finset.Ico 2 (n + 1), ((1 : ℝ) / (p : ℝ)) ^ i)
              ≤ ∑ i ∈ (Finset.range (n + 1)).image (fun k => k + 2), ((1 : ℝ) / (p : ℝ)) ^ i :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / (p : ℝ)) ^ (k + 2) := by
                rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
          _ = ((1 : ℝ) / (p : ℝ)) ^ 2 * ∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / (p : ℝ)) ^ k := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro k _; rw [pow_add, mul_comm]
          _ ≤ ((1 : ℝ) / (p : ℝ)) ^ 2 * (1 / (1 - (1 : ℝ) / (p : ℝ))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [geom_sum_eq hr_lt.ne]
                have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
                have heq : (((1 : ℝ) / (p : ℝ)) ^ (n + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
                    (1 - ((1 : ℝ) / (p : ℝ)) ^ (n + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
                  rw [← neg_div_neg_eq]
                  ring
                rw [heq]
                refine div_le_div_of_nonneg_right ?_ hpos.le
                have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (n + 1) := by positivity
                linarith
          _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                field_simp [hp_pos.ne', (show (p : ℝ) - 1 ≠ 0 by linarith)]
      calc
        (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ))
            ≤ ∑ i ∈ Finset.Ico 2 (n + 1), (n : ℝ) / (p : ℝ) ^ i := hle_sum
        _ = (n : ℝ) * ∑ i ∈ Finset.Ico 2 (n + 1), ((1 : ℝ) / (p : ℝ)) ^ i := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [one_div_pow, mul_one_div]
        _ ≤ (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg n)
        _ = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
    linarith

lemma log_factorial_eq_sum_factorization (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : n.factorial.factorization.prod (fun p k => p ^ k) = n.factorial :=
    Nat.prod_factorization_pow_eq_self hfac_ne
  have hsupp : n.factorial.primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp.one_lt.le, hp.dvd_factorial.mp hdvd⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr hle, hfac_ne⟩
  have hcast : (n.factorial : ℝ) =
      ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ) ^ (n.factorial.factorization p) := by
    conv_lhs => rw [← hprod]
    rw [Finsupp.prod, Nat.support_factorization, hsupp, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.cast_pow]
  rw [hcast, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Real.log_pow]
  · intro p hp
    have hpPrime := (Finset.mem_filter.mp hp).2
    exact pow_ne_zero _ (by exact_mod_cast hpPrime.ne_zero)

lemma prime_reciprocal_dyadic_le (M : ℕ) (hM : 2 ≤ M) :
    (∑ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      4 / Real.log (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hsub : (Finset.Ioc M (2 * M)).filter Nat.Prime ⊆ (Finset.Icc 1 (2 * M)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIoc, hpP⟩
    rcases Finset.mem_Ioc.mp hIoc with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hpP⟩
  have hterm : ∀ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime,
      Real.log (M : ℝ) * ((1 : ℝ) / (p : ℝ)) ≤ Real.log (p : ℝ) / (M : ℝ) := by
    intro p hp
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨hMp, _⟩
    have hMpR : (M : ℝ) ≤ (p : ℝ) := by exact_mod_cast hMp.le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlog_le : Real.log (M : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hM_pos hMpR
    have hinv_le : (1 : ℝ) / (p : ℝ) ≤ 1 / (M : ℝ) :=
      one_div_le_one_div_of_le hM_pos hMpR
    calc
      Real.log (M : ℝ) * ((1 : ℝ) / (p : ℝ))
          ≤ Real.log (p : ℝ) * ((1 : ℝ) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ ≤ Real.log (p : ℝ) * (1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_le (hlogM_pos.le.trans hlog_le)
      _ = Real.log (p : ℝ) / (M : ℝ) := by ring
  have hsum1 : Real.log (M : ℝ) *
      (∑ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, Real.log (p : ℝ)) / (M : ℝ) := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_le_sum hterm
  have hsum2 : (∑ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      (∑ p ∈ (Finset.Icc 1 (2 * M)).filter Nat.Prime, Real.log (p : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro p hp _
    have hp2 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
    exact Real.log_nonneg hp2
  have htheta : (∑ p ∈ (Finset.Icc 1 (2 * M)).filter Nat.Prime, Real.log (p : ℝ)) ≤ 4 * (M : ℝ) := by
    have h := theta_le_two_mul (2 * M)
    push_cast at h
    linarith
  have hmul_le : Real.log (M : ℝ) *
      (∑ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ 4 := by
    calc
      Real.log (M : ℝ) *
          (∑ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
          ≤ (∑ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, Real.log (p : ℝ)) / (M : ℝ) := hsum1
      _ ≤ (4 * (M : ℝ)) / (M : ℝ) := div_le_div_of_nonneg_right (hsum2.trans htheta) hM_pos.le
      _ = 4 := by field_simp [hM_pos.ne']
  rw [le_div_iff₀ hlogM_pos]
  linarith

end ZArith
