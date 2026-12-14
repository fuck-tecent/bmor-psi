import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughChowlaTransfer.Chebyshev

/-
SPDX-License-Identifier: Apache-2.0
Support module for the mathematics of Visio-Vanitas, adapted from the sieve
parity toolkit. The upstream namespaces, declarations and proofs are kept
verbatim; only comments, file level resource settings and upstream audit
commands were removed.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/ZArith/Mertens.lean
-/

open scoped BigOperators

namespace ZArith

noncomputable def mertens1 (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

lemma mertens1_abs_sub_log_le (n : ℕ) (hn : 1 ≤ n) :
    |mertens1 n - Real.log (n : ℝ)| ≤ 10 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hleg := log_factorial_eq_sum_factorization n
  have hlow_fac := log_factorial_ge n hn
  have hhi_fac := log_factorial_le n
  have hsum_upper : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * mertens1 n + 8 * (n : ℝ) := by
    rw [hleg]
    calc
      (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (n.factorial.factorization p : ℝ) * Real.log (p : ℝ))
          ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
              ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hIcc, hpPrime⟩
            have hbd := (factorization_factorial_bounds n p hpPrime (Finset.mem_Icc.mp hIcc).2).2
            have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (by exact_mod_cast hpPrime.one_lt.le)
            exact mul_le_mul_of_nonneg_right hbd hlog_nn
      _ = (n : ℝ) * mertens1 n +
            (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
              Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            simp only [mertens1, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro p _; ring
      _ ≤ (n : ℝ) * mertens1 n + (n : ℝ) * 8 := by
            linarith [mul_le_mul_of_nonneg_left (sum_log_div_sq_tail n) hn_pos.le]
      _ = (n : ℝ) * mertens1 n + 8 * (n : ℝ) := by ring
  have hsum_lower : (n : ℝ) * mertens1 n - 2 * (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    rw [hleg]
    have hdiff : (n : ℝ) * mertens1 n -
        (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (n.factorial.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) := by
      simp only [mertens1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hIcc, hpPrime⟩
      have hbd := (factorization_factorial_bounds n p hpPrime (Finset.mem_Icc.mp hIcc).2).1
      have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hpPrime.one_lt.le)
      have hfloor : (n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ) ≤ 1 := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.pos
        have hlt : n < (n / p + 1) * p := by
          have := Nat.div_add_mod n p
          have := Nat.mod_lt n hpPrime.pos
          nlinarith
        have hltR : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
        linarith
      have h1 : (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) -
          (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) =
          ((n : ℝ) / (p : ℝ) - (n.factorial.factorization p : ℝ)) * Real.log (p : ℝ) := by ring
      rw [h1]
      nlinarith
    linarith [theta_le_two_mul n]
  rw [abs_le]
  constructor
  · have h1 : (n : ℝ) * Real.log (n : ℝ) - 9 * (n : ℝ) ≤ (n : ℝ) * mertens1 n := by linarith
    have h2 : (n : ℝ) * (Real.log (n : ℝ) - 10) ≤ (n : ℝ) * mertens1 n := by nlinarith
    have := le_of_mul_le_mul_left h2 hn_pos
    linarith
  · have h1 : (n : ℝ) * mertens1 n ≤ (n : ℝ) * Real.log (n : ℝ) + 2 * (n : ℝ) := by linarith
    have h2 : (n : ℝ) * mertens1 n ≤ (n : ℝ) * (Real.log (n : ℝ) + 10) := by nlinarith
    have := le_of_mul_le_mul_left h2 hn_pos
    linarith

lemma mertens1_succ_sub (m : ℕ) (hm : 1 ≤ m) :
    mertens1 m - mertens1 (m - 1) =
      if Nat.Prime m then Real.log (m : ℝ) / (m : ℝ) else 0 := by
  unfold mertens1
  have hI : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnm : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hI, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (by intro h; exact hnm (Finset.mem_filter.mp h).1)]
    ring
  · ring

lemma sum_by_parts_Ioc (f g : ℕ → ℝ) (a b : ℕ) (hab : a < b) :
    (∑ m ∈ Finset.Ioc a b, (f m - f (m - 1)) * g m) =
      f b * g b - f a * g (a + 1) +
        ∑ m ∈ Finset.Ioo a b, f m * (g m - g (m + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc a (a + 1) = {a + 1} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    have h2 : Finset.Ioo a (a + 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [h1, h2, Finset.sum_singleton, Finset.sum_empty]
    simp only [Nat.add_sub_cancel]
    ring
  | succ k hk ih =>
    have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnm1 : k + 1 ∉ Finset.Ioc a k := by simp only [Finset.mem_Ioc]; omega
    have hIoo : Finset.Ioo a (k + 1) = insert k (Finset.Ioo a k) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hnm2 : k ∉ Finset.Ioo a k := by simp only [Finset.mem_Ioo]; omega
    rw [hIoc, Finset.sum_insert hnm1, hIoo, Finset.sum_insert hnm2, ih]
    simp only [Nat.add_sub_cancel]
    ring

lemma tele_inv_log (N₁ N₂ : ℕ) (hN : N₁ < N₂) :
    (∑ m ∈ Finset.Ioo N₁ N₂,
      (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) =
    1 / Real.log ((N₁ + 1 : ℕ) : ℝ) - 1 / Real.log (N₂ : ℝ) := by
  induction N₂, hN using Nat.le_induction with
  | base =>
    have hE : Finset.Ioo N₁ (N₁ + 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [hE, Finset.sum_empty]; ring
  | succ k hk ih =>
    have hIoo : Finset.Ioo N₁ (k + 1) = insert k (Finset.Ioo N₁ k) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hnm : k ∉ Finset.Ioo N₁ k := by simp only [Finset.mem_Ioo]; omega
    rw [hIoo, Finset.sum_insert hnm, ih]
    ring

lemma tele_loglog (N₁ N₂ : ℕ) (hN : N₁ < N₂) :
    (∑ m ∈ Finset.Ioo N₁ N₂,
      (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)))) =
    Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
  induction N₂, hN using Nat.le_induction with
  | base =>
    have hE : Finset.Ioo N₁ (N₁ + 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [hE, Finset.sum_empty]; ring
  | succ k hk ih =>
    have hIoo : Finset.Ioo N₁ (k + 1) = insert k (Finset.Ioo N₁ k) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hnm : k ∉ Finset.Ioo N₁ k := by simp only [Finset.mem_Ioo]; omega
    rw [hIoo, Finset.sum_insert hnm, ih]
    ring

lemma tele_rec_le_one (N₁ N₂ : ℕ) (hN₁ : 3 ≤ N₁) (hN : N₁ < N₂) :
    (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) ≤ 1 := by
  have hEq : (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) =
      1 / (N₁ : ℝ) - 1 / ((N₂ - 1 : ℕ) : ℝ) := by
    induction N₂, hN using Nat.le_induction with
    | base =>
      have hE : Finset.Ioo N₁ (N₁ + 1) = ∅ := by
        ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
      rw [hE, Finset.sum_empty, Nat.succ_sub_one]; ring
    | succ k hk ih =>
      have hIoo : Finset.Ioo N₁ (k + 1) = insert k (Finset.Ioo N₁ k) := by
        ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      have hnm : k ∉ Finset.Ioo N₁ k := by simp only [Finset.mem_Ioo]; omega
      rw [hIoo, Finset.sum_insert hnm, ih, Nat.succ_sub_one]
      ring
  rw [hEq]
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have h1 : 1 / (N₁ : ℝ) ≤ 1 := by
    rw [div_le_one hN1_pos]; exact_mod_cast (by omega : 1 ≤ N₁)
  have h2 : (0 : ℝ) ≤ 1 / ((N₂ - 1 : ℕ) : ℝ) := by positivity
  linarith

lemma log_mul_inv_diff_bounds (N₁ m : ℕ) (hN₁ : 3 ≤ N₁) (hmN1 : N₁ < m) :
    Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) -
      (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) ≤
      Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ∧
    Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) := by
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogN1_pos : 0 < Real.log (N₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₁))
  have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlm1 : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
  constructor
  · have hlm_ge : Real.log (N₁ : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log hN1_pos (by exact_mod_cast hmN1.le)
    have hlm1_ge : 1 ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
      have h3 : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 1)
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) (he.trans h3)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlm1 hlm)
    rw [Real.log_div hlm1.ne' hlm.ne'] at h1
    have hdiff_log : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne', Nat.cast_add, Nat.cast_one] at h
      have h2 : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [h, h2]
    have hdiff_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      linarith [Real.log_le_log hm_pos (show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : m ≤ m + 1))]
    have hgap : (Real.log ((m + 1 : ℕ) : ℝ) / Real.log (m : ℝ) - 1) -
        Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
          (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
      field_simp [hlm.ne', hlm1.ne']
    have hsq_le : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 ≤
        1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
        have : 1 ≤ m - 1 := by omega
        exact_mod_cast this
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hrec : 1 / ((m : ℝ) ^ 2) ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
        have hEq : 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) = 1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
          field_simp [hm_pos.ne', hm1_pos.ne']
          linarith
        rw [hEq]
        apply one_div_le_one_div_of_le (by positivity)
        rw [hcast]
        nlinarith
      calc
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2
            ≤ (1 / (m : ℝ)) ^ 2 := by nlinarith
        _ = 1 / ((m : ℝ) ^ 2) := by ring
        _ ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := hrec
    have hden_ge : Real.log (N₁ : ℝ) ≤ Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by
      nlinarith
    have hdiv_le : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
        (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤
        (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
      calc
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
            (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))
            ≤ (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) /
                (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right hsq_le (by positivity)
        _ ≤ (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) / Real.log (N₁ : ℝ) :=
              div_le_div_of_nonneg_left (by linarith [sq_nonneg (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))])
                hlogN1_pos hden_ge
        _ = (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by ring
    linarith only [h1, hgap, hdiv_le]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hlm hlm1)
    rw [Real.log_div hlm.ne' hlm1.ne'] at h1
    have h2 : Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
        1 - Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) := by
      field_simp [hlm.ne', hlm1.ne']
    linarith only [h1, h2]

lemma reciprocal_prime_sum_interval (N₁ N₂ : ℕ) (hN₁ : 3 ≤ N₁) (hN : N₁ < N₂) :
    Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) - 25 / Real.log (N₁ : ℝ) ≤
      (∑ p ∈ (Finset.Ioc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
    (∑ p ∈ (Finset.Ioc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) + 25 / Real.log (N₁ : ℝ) := by
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hlogN1_pos : 0 < Real.log (N₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₁))
  have hlogN1p1_pos : 0 < Real.log ((N₁ + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N₁ + 1))
  have hlogN2_pos : 0 < Real.log (N₂ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₂))
  have hlog_mono_1 : Real.log (N₁ : ℝ) ≤ Real.log ((N₁ + 1 : ℕ) : ℝ) :=
    Real.log_le_log hN1_pos (by exact_mod_cast (by omega : N₁ ≤ N₁ + 1))
  have hsum_eq : (∑ p ∈ (Finset.Ioc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ∑ m ∈ Finset.Ioc N₁ N₂, (mertens1 m - mertens1 (m - 1)) * (1 / Real.log (m : ℝ)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    have hm_gt : N₁ < m := (Finset.mem_Ioc.mp hm).1
    have hm1 : 1 ≤ m := by omega
    rw [mertens1_succ_sub m hm1]
    split_ifs with hp
    · have hlm : Real.log (m : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
      field_simp [hlm]
    · simp
  rw [hsum_eq, sum_by_parts_Ioc mertens1 (fun m => 1 / Real.log (m : ℝ)) N₁ N₂ hN]
  have htele_inv := tele_inv_log N₁ N₂ hN
  have htele_loglog := tele_loglog N₁ N₂ hN
  have htele_rec := tele_rec_le_one N₁ N₂ hN₁ hN
  have hm1_N1 := abs_le.mp (mertens1_abs_sub_log_le N₁ (by omega))
  have hm1_N2 := abs_le.mp (mertens1_abs_sub_log_le N₂ (by omega))
  have hlog_step_N1 : Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ) ≤ 1 / (N₁ : ℝ) := by
    have hN1p_pos : (0 : ℝ) < ((N₁ + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hN1p_pos hN1_pos)
    rw [Real.log_div hN1p_pos.ne' hN1_pos.ne', Nat.cast_add, Nat.cast_one] at h1
    have h2 : ((N₁ : ℝ) + 1) / (N₁ : ℝ) - 1 = 1 / (N₁ : ℝ) := by field_simp [hN1_pos.ne']; ring
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [h1, h2]
  have hll_N1 : Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) - Real.log (Real.log (N₁ : ℝ)) ≤
      1 / Real.log (N₁ : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlogN1p1_pos hlogN1_pos)
    rw [Real.log_div hlogN1p1_pos.ne' hlogN1_pos.ne'] at h1
    have h2 : Real.log ((N₁ + 1 : ℕ) : ℝ) / Real.log (N₁ : ℝ) - 1 =
        (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log (N₁ : ℝ) := by
      field_simp [hlogN1_pos.ne']
    have h3 : 1 / (N₁ : ℝ) ≤ 1 := by
      rw [div_le_one hN1_pos]; exact_mod_cast (by omega : 1 ≤ N₁)
    calc
      Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) - Real.log (Real.log (N₁ : ℝ))
          ≤ (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log (N₁ : ℝ) := by linarith only [h1, h2]
      _ ≤ (1 / (N₁ : ℝ)) / Real.log (N₁ : ℝ) := div_le_div_of_nonneg_right hlog_step_N1 hlogN1_pos.le
      _ ≤ 1 / Real.log (N₁ : ℝ) := div_le_div_of_nonneg_right h3 hlogN1_pos.le
  have hterm_diff_nn : ∀ m ∈ Finset.Ioo N₁ N₂,
      0 ≤ 1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    have hm1 : N₁ < m := (Finset.mem_Ioo.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hle : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ m + 1))
    linarith only [one_div_le_one_div_of_le hlm hle]
  have hinv_le : 1 / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤ 1 / Real.log (N₁ : ℝ) :=
    one_div_le_one_div_of_le hlogN1_pos hlog_mono_1
  have hinv_pos : 0 < 1 / Real.log (N₁ : ℝ) := one_div_pos.mpr hlogN1_pos
  have hten1 : 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) = 10 * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) := by ring
  have hten2 : 10 / Real.log (N₂ : ℝ) = 10 * (1 / Real.log (N₂ : ℝ)) := by ring
  have hten3 : 25 / Real.log (N₁ : ℝ) = 25 * (1 / Real.log (N₁ : ℝ)) := by ring
  constructor
  · have hsum_lb :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) -
            (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) -
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)))) ≤
        ∑ m ∈ Finset.Ioo N₁ N₂,
          mertens1 m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmN1 : N₁ < m := (Finset.mem_Ioo.mp hm).1
      have hmbd := (abs_le.mp (mertens1_abs_sub_log_le m (by omega))).1
      have hdnn := hterm_diff_nn m hm
      have hml := (log_mul_inv_diff_bounds N₁ m hN₁ hmN1).1
      nlinarith only [hmbd, hdnn, hml]
    have hsplit_lb :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) -
            (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) -
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)))) =
        (∑ m ∈ Finset.Ioo N₁ N₂, (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)))) -
        (1 / Real.log (N₁ : ℝ)) * (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) -
        10 * (∑ m ∈ Finset.Ioo N₁ N₂, (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsplit_lb, htele_loglog, htele_inv] at hsum_lb
    have hrec_mul : (1 / Real.log (N₁ : ℝ)) *
        (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) ≤
        1 / Real.log (N₁ : ℝ) := by
      nlinarith only [htele_rec, hinv_pos]
    have hN2_end : 1 - 10 / Real.log (N₂ : ℝ) ≤ mertens1 N₂ * (1 / Real.log (N₂ : ℝ)) := by
      have h1 : Real.log (N₂ : ℝ) - 10 ≤ mertens1 N₂ := by linarith only [hm1_N2.1]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log (N₂ : ℝ))
      have h3 : (Real.log (N₂ : ℝ) - 10) * (1 / Real.log (N₂ : ℝ)) = 1 - 10 / Real.log (N₂ : ℝ) := by
        field_simp [hlogN2_pos.ne']
      linarith only [h2, h3]
    have hN1_end : mertens1 N₁ * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) ≤
        1 + 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) := by
      have h1 : mertens1 N₁ ≤ Real.log ((N₁ + 1 : ℕ) : ℝ) + 10 := by linarith only [hm1_N1.2, hlog_mono_1]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log ((N₁ + 1 : ℕ) : ℝ))
      have h3 : (Real.log ((N₁ + 1 : ℕ) : ℝ) + 10) * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) =
          1 + 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) := by
        field_simp [hlogN1p1_pos.ne']
      linarith only [h2, h3]
    linarith only [hsum_lb, hrec_mul, hN2_end, hN1_end, hll_N1, hinv_le, hinv_pos, hten1, hten2, hten3]
  · have hsum_ub :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          mertens1 m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) ≤
        ∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) +
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmN1 : N₁ < m := (Finset.mem_Ioo.mp hm).1
      have hmbd := (abs_le.mp (mertens1_abs_sub_log_le m (by omega))).2
      have hdnn := hterm_diff_nn m hm
      have hmu := (log_mul_inv_diff_bounds N₁ m hN₁ hmN1).2
      nlinarith only [hmbd, hdnn, hmu]
    have hsplit_ub :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) +
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)))) =
        (∑ m ∈ Finset.Ioo N₁ N₂, (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)))) +
        10 * (∑ m ∈ Finset.Ioo N₁ N₂, (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit_ub, htele_loglog, htele_inv] at hsum_ub
    have hN2_end : mertens1 N₂ * (1 / Real.log (N₂ : ℝ)) ≤ 1 + 10 / Real.log (N₂ : ℝ) := by
      have h1 : mertens1 N₂ ≤ Real.log (N₂ : ℝ) + 10 := by linarith only [hm1_N2.2]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log (N₂ : ℝ))
      have h3 : (Real.log (N₂ : ℝ) + 10) * (1 / Real.log (N₂ : ℝ)) = 1 + 10 / Real.log (N₂ : ℝ) := by
        field_simp [hlogN2_pos.ne']
      linarith only [h2, h3]
    have hN1_end : 1 - 1 / Real.log (N₁ : ℝ) - 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤
        mertens1 N₁ * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
      have h1 : Real.log (N₁ : ℝ) - 10 ≤ mertens1 N₁ := by linarith only [hm1_N1.1]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log ((N₁ + 1 : ℕ) : ℝ))
      have h3 : (Real.log (N₁ : ℝ) - 10) * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) =
          1 - (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) -
            10 / Real.log ((N₁ + 1 : ℕ) : ℝ) := by
        field_simp [hlogN1p1_pos.ne']
        ring
      have h4 : (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤
          1 / Real.log (N₁ : ℝ) := by
        have hN1_ge1 : (1 : ℝ) / (N₁ : ℝ) ≤ 1 := by
          rw [div_le_one hN1_pos]; exact_mod_cast (by omega : 1 ≤ N₁)
        calc
          (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ)
              ≤ (1 / (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hlog_step_N1 hlogN1p1_pos.le
          _ ≤ 1 / Real.log ((N₁ + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hN1_ge1 hlogN1p1_pos.le
          _ ≤ 1 / Real.log (N₁ : ℝ) := hinv_le
      linarith only [h2, h3, h4]
    have hll_mono : Real.log (Real.log (N₁ : ℝ)) ≤ Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) :=
      Real.log_le_log hlogN1_pos hlog_mono_1
    linarith only [hsum_ub, hN2_end, hN1_end, hll_mono, hinv_le, hinv_pos, hten1, hten2, hten3]

end ZArith
