import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

/-!
# Atypical primes bound via GRH Mertens and the Fundamental Sieve

Under GRH (proved in `Main` and `GrhProgressionError`), we derive Chebyshev and
sharp Mertens interval bounds, and combine them with `KcOmegaFundamentalSieve`
to bound the number of primes `p < N` for which `N - p` hits fewer than `3 * k`
dyadic prime pools `poolH ε N j` (`j < poolB ε N`).
-/

namespace KcOmegaParityExceptionalIntervalV2.MertensPnt

open Finset ArithmeticFunction
open scoped BigOperators Classical

/-- Prime counting function up to `n`. -/
noncomputable def piNat (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter Nat.Prime).card

/-- First Chebyshev function on natural numbers. -/
noncomputable def thetaNat (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)

/-- Second Chebyshev function on natural numbers. -/
noncomputable def psiNat (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k

/-- Elementary bound `Real.log 2 > 1 / 2`. -/
lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2

/-- Elementary bound `Real.log 4 ≤ 2`. -/
lemma log_four_le_two : Real.log 4 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (2.71 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2 ⊢
  linarith

/-- Chebyshev upper bound `thetaNat n ≤ 2 * n`. -/
lemma thetaNat_le_two_mul (n : ℕ) : thetaNat n ≤ 2 * (n : ℝ) := by
  have h1 : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
    Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have h2 : Chebyshev.theta (n : ℝ) = thetaNat n := by
    rw [Chebyshev.theta_eq_sum_Icc]
    unfold thetaNat
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.floor_natCast]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨hlt, hp⟩; exact ⟨⟨Nat.zero_le p, by omega⟩, hp⟩
  rw [← h2]
  exact h1.trans (mul_le_mul_of_nonneg_right log_four_le_two (Nat.cast_nonneg n))

/-- Unconditional prime counting upper bound `piNat N ≤ 6 * N / log N` for `N ≥ 4`. -/
lemma piNat_upper_bound (N : ℕ) (hN : 4 ≤ N) :
    (piNat N : ℝ) ≤ 6 * (N : ℝ) / Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set S := (Finset.range (N + 1)).filter Nat.Prime
  set s := Nat.sqrt N
  have hpart : S.card = (S.filter (fun p => p ≤ s)).card + (S.filter (fun p => ¬ p ≤ s)).card := by
    simpa using (Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ s) (fun _ => (1 : ℕ))).symm
  have hsmall_card : (S.filter (fun p => p ≤ s)).card ≤ s := by
    have hsub : S.filter (fun p => p ≤ s) ⊆ Finset.Icc 1 s := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hps⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hpS).2.one_le, hps⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg s) (Nat.cast_nonneg N), sq]
    exact_mod_cast Nat.sqrt_le N
  have hlog_le_two_sqrt : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hlog_sq : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hsq_pos]
    rw [Real.log_sqrt hNpos.le] at hlog_sq
    linarith
  have hsmall_real : ((S.filter (fun p => p ≤ s)).card : ℝ) ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlogN]
    calc ((S.filter (fun p => p ≤ s)).card : ℝ) * Real.log (N : ℝ)
        ≤ (s : ℝ) * (2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul (by exact_mod_cast hsmall_card) hlog_le_two_sqrt hlogN.le (Nat.cast_nonneg s)
      _ ≤ Real.sqrt (N : ℝ) * (2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hs_le_sqrt (by positivity)
      _ = 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = 2 * (N : ℝ) := by rw [Real.mul_self_sqrt hNpos.le]
  have hlarge_real : ((S.filter (fun p => ¬ p ≤ s)).card : ℝ) ≤ 4 * (N : ℝ) / Real.log (N : ℝ) := by
    have hsum_lo : ((S.filter (fun p => ¬ p ≤ s)).card : ℝ) * (Real.log (N : ℝ) / 2) ≤ thetaNat N := by
      unfold thetaNat
      calc ((S.filter (fun p => ¬ p ≤ s)).card : ℝ) * (Real.log (N : ℝ) / 2)
          = ∑ _p ∈ S.filter (fun p => ¬ p ≤ s), (Real.log (N : ℝ) / 2) := by simp
        _ ≤ ∑ p ∈ S.filter (fun p => ¬ p ≤ s), Real.log (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hps : s < p := Nat.lt_of_not_le (Finset.mem_filter.mp hp).2
            have hN_lt_p2 : N < p * p := by
              have h1 : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
              have h2 : s + 1 ≤ p := hps
              exact lt_of_lt_of_le h1 (Nat.mul_le_mul h2 h2)
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
            have hlog_sq : Real.log (N : ℝ) ≤ Real.log ((p : ℝ) ^ 2) := by
              refine Real.log_le_log hNpos ?_
              rw [sq]; exact_mod_cast hN_lt_p2.le
            rw [Real.log_pow] at hlog_sq
            push_cast at hlog_sq
            linarith
        _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ => ?_
            exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
    have htheta : thetaNat N ≤ 2 * (N : ℝ) := thetaNat_le_two_mul N
    rw [le_div_iff₀ hlogN]
    linarith
  have hpi : (piNat N : ℝ) = ((S.filter (fun p => p ≤ s)).card : ℝ) +
      ((S.filter (fun p => ¬ p ≤ s)).card : ℝ) := by
    unfold piNat
    exact_mod_cast hpart
  rw [hpi]
  linarith [show 2 * (N : ℝ) / Real.log (N : ℝ) + 4 * (N : ℝ) / Real.log (N : ℝ) =
    6 * (N : ℝ) / Real.log (N : ℝ) by ring]

/-- GRH error bound for `psiNat` extracted from `GrhProgressionError` and `Main`. -/
lemma grh_psi_error :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |psiNat X - (X : ℝ)| ≤ C * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
  have hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
    fun Q _ χ s hpos hlt hzero => LFunction_eq_zero_re Q χ s hpos hlt hzero
  obtain ⟨C, hCpos, hbound⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨C, hCpos, fun X hX => ?_⟩
  have h1 := hbound 1 0 X (by omega) (Nat.coprime_one_right 0) hX
  have hfilt : (Finset.range (X + 1)).filter (fun k => k % 1 = 0 % 1) = Finset.range (X + 1) := by
    ext k; simp only [Finset.mem_filter, Nat.mod_one, and_true]
  rw [hfilt, Nat.totient_one, Nat.cast_one, div_one, mul_one] at h1
  exact h1

/-- Difference between `psiNat n` and `thetaNat n` is bounded by `4 * sqrt n * log n`. -/
lemma psiNat_sub_thetaNat_bound (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ psiNat n - thetaNat n ∧
    psiNat n - thetaNat n ≤ 4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsplit : psiNat n =
      (∑ k ∈ (Finset.range (n + 1)).filter Nat.Prime, ArithmeticFunction.vonMangoldt k) +
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k) := by
    unfold psiNat
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Nat.Prime _).symm
  have hprime_part :
      ∑ k ∈ (Finset.range (n + 1)).filter Nat.Prime, ArithmeticFunction.vonMangoldt k = thetaNat n := by
    unfold thetaNat
    refine Finset.sum_congr rfl fun p hp => ?_
    exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
  have hdiff : psiNat n - thetaNat n =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k := by
    linarith
  rw [hdiff]
  constructor
  · exact Finset.sum_nonneg fun k _ => ArithmeticFunction.vonMangoldt_nonneg
  · set s := Nat.sqrt n
    set L2 := Nat.log 2 n
    set Bset := ((Finset.range (n + 1)).filter (fun k => ¬ k.Prime)).filter IsPrimePow
    have hfilt_eq :
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k =
        ∑ k ∈ Bset, ArithmeticFunction.vonMangoldt k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hknot => ?_
      have hnpow : ¬ IsPrimePow k := by
        intro hpp
        exact hknot (Finset.mem_filter.mpr ⟨hk, hpp⟩)
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnpow
    rw [hfilt_eq]
    have hsub : Bset ⊆ (Finset.Icc 2 L2).biUnion
        (fun m => ((Finset.range (s + 1)).filter Nat.Prime).image (fun p => p ^ m)) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hk1, hpp⟩
      rcases Finset.mem_filter.mp hk1 with ⟨hkr, hnotp⟩
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
      rcases hpp with ⟨p, m, hp', hmpos, hpm⟩
      have hp : p.Prime := Nat.prime_iff.mpr hp'
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm1 : m = 1 := by omega
        subst hm1; rw [pow_one] at hpm; subst hpm; exact hnotp hp
      have hp_le_s : p ≤ s := by
        refine Nat.le_sqrt.mpr ?_
        calc p * p = p ^ 2 := (sq p).symm
          _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm2
          _ = k := hpm
          _ ≤ n := hkn
      have hm_le_L2 : m ≤ L2 := by
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        calc 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
          _ = k := hpm
          _ ≤ n := hkn
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm2, hm_le_L2⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩, hpm⟩
    have hsum1 : ∑ k ∈ Bset, ArithmeticFunction.vonMangoldt k ≤
        ∑ m ∈ Finset.Icc 2 L2,
          ∑ k ∈ ((Finset.range (s + 1)).filter Nat.Prime).image (fun p => p ^ m),
            ArithmeticFunction.vonMangoldt k := by
      have hbi : ∀ t : Finset ℕ,
          ∑ k ∈ t.biUnion (fun m => ((Finset.range (s + 1)).filter Nat.Prime).image (fun p => p ^ m)),
            ArithmeticFunction.vonMangoldt k ≤
          ∑ m ∈ t, ∑ k ∈ ((Finset.range (s + 1)).filter Nat.Prime).image (fun p => p ^ m),
            ArithmeticFunction.vonMangoldt k := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hu : ∑ k ∈ (((Finset.range (s + 1)).filter Nat.Prime).image (fun p => p ^ a)) ∪
              t.biUnion (fun m => ((Finset.range (s + 1)).filter Nat.Prime).image (fun p => p ^ m)),
              ArithmeticFunction.vonMangoldt k ≤
              (∑ k ∈ ((Finset.range (s + 1)).filter Nat.Prime).image (fun p => p ^ a),
                ArithmeticFunction.vonMangoldt k) +
              (∑ k ∈ t.biUnion (fun m => ((Finset.range (s + 1)).filter Nat.Prime).image (fun p => p ^ m)),
                ArithmeticFunction.vonMangoldt k) := by
            have := Finset.sum_union_inter
              (s₁ := ((Finset.range (s + 1)).filter Nat.Prime).image (fun p => p ^ a))
              (s₂ := t.biUnion (fun m => ((Finset.range (s + 1)).filter Nat.Prime).image (fun p => p ^ m)))
              (f := ArithmeticFunction.vonMangoldt)
            have hnn : 0 ≤ ∑ k ∈ (((Finset.range (s + 1)).filter Nat.Prime).image (fun p => p ^ a)) ∩
                t.biUnion (fun m => ((Finset.range (s + 1)).filter Nat.Prime).image (fun p => p ^ m)),
                ArithmeticFunction.vonMangoldt k :=
              Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
            linarith
          linarith
      calc ∑ k ∈ Bset, ArithmeticFunction.vonMangoldt k
          ≤ ∑ k ∈ (Finset.Icc 2 L2).biUnion
              (fun m => ((Finset.range (s + 1)).filter Nat.Prime).image (fun p => p ^ m)),
              ArithmeticFunction.vonMangoldt k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ _ := hbi (Finset.Icc 2 L2)
    have hinner : ∀ m ∈ Finset.Icc 2 L2,
        ∑ k ∈ ((Finset.range (s + 1)).filter Nat.Prime).image (fun p => p ^ m),
          ArithmeticFunction.vonMangoldt k ≤ 2 * Real.sqrt (n : ℝ) := by
      intro m hm
      have hmpos : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hsum_img :
          ∑ k ∈ ((Finset.range (s + 1)).filter Nat.Prime).image (fun p => p ^ m),
            ArithmeticFunction.vonMangoldt k =
          ∑ p ∈ (Finset.range (s + 1)).filter Nat.Prime, ArithmeticFunction.vonMangoldt (p ^ m) := by
        refine Finset.sum_image ?_
        intro p₁ _ p₂ _ heq
        exact Nat.pow_left_injective (by omega : m ≠ 0) heq
      have hvm_eq :
          ∑ p ∈ (Finset.range (s + 1)).filter Nat.Prime, ArithmeticFunction.vonMangoldt (p ^ m) =
          thetaNat s := by
        unfold thetaNat
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
      have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg s) (Nat.cast_nonneg n), sq]
        exact_mod_cast Nat.sqrt_le n
      calc _ ≤ thetaNat s := (hsum_img.trans hvm_eq).le
        _ ≤ 2 * (s : ℝ) := thetaNat_le_two_mul s
        _ ≤ 2 * Real.sqrt (n : ℝ) := by linarith
    have hL2_le : (L2 : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have h2pow : ((2 ^ L2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have hlog : Real.log ((2 : ℝ) ^ L2) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast h2pow)
      rw [Real.log_pow] at hlog
      have h2 := log_two_gt_half
      nlinarith [Nat.cast_nonneg (α := ℝ) L2]
    have hcard_le : ((Finset.Icc 2 L2).card : ℝ) ≤ (L2 : ℝ) := by
      have : (Finset.Icc 2 L2).card ≤ L2 := by simp
      exact_mod_cast this
    calc ∑ k ∈ Bset, ArithmeticFunction.vonMangoldt k
        ≤ ∑ _m ∈ Finset.Icc 2 L2, (2 * Real.sqrt (n : ℝ)) :=
          hsum1.trans (Finset.sum_le_sum hinner)
      _ = ((Finset.Icc 2 L2).card : ℝ) * (2 * Real.sqrt (n : ℝ)) := by simp
      _ ≤ (L2 : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ (2 * Real.log (n : ℝ)) * (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hL2_le (by positivity)
      _ = 4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by ring

/-- Elementary bound `(log (2 * x))^2 ≤ 256 * x^(1/4)` for all `x ≥ 1`. -/
lemma log_two_mul_sq_le_rpow (x : ℝ) (hx : 1 ≤ x) :
    (Real.log (2 * x)) ^ 2 ≤ 256 * x ^ (1 / 4 : ℝ) := by
  have hxpos : 0 < x := by linarith
  have h2x_pos : 0 < 2 * x := by linarith
  have hlog_le : Real.log (2 * x) ≤ 16 * x ^ (1 / 8 : ℝ) := by
    have h1 : Real.log ((2 * x) ^ (1 / 8 : ℝ)) ≤ (2 * x) ^ (1 / 8 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2x_pos (1 / 8 : ℝ))]
    rw [Real.log_rpow h2x_pos] at h1
    have h2 : (2 * x) ^ (1 / 8 : ℝ) = (2 : ℝ) ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) :=
      Real.mul_rpow (by norm_num) hxpos.le
    have h28 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [h2] at h1
    have hxr : 0 ≤ x ^ (1 / 8 : ℝ) := Real.rpow_nonneg hxpos.le _
    nlinarith
  have hlog_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  calc (Real.log (2 * x)) ^ 2
      ≤ (16 * x ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
    _ = 256 * (x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ)) := by ring
    _ = 256 * x ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hxpos]; norm_num

/-- GRH Chebyshev bound `|thetaNat n - n| ≤ C * n^(3/4)` for all `n ≥ 2`. -/
lemma grh_theta_error :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |thetaNat n - (n : ℝ)| ≤ C * (n : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨C₀, hC₀, hpsi⟩ := grh_psi_error
  refine ⟨256 * (C₀ + 4), by positivity, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 := hpsi n hn
  have h2 := psiNat_sub_thetaNat_bound n hn
  have hlog_le : Real.log (n : ℝ) ≤ (Real.log (2 * (n : ℝ))) ^ 2 := by
    have hle1 : 1 ≤ Real.log (2 * (n : ℝ)) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have : (4 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * n)
      linarith [Real.exp_one_lt_d9]
    have hle2 : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log hn_pos (by linarith)
    nlinarith
  have htri : |thetaNat n - (n : ℝ)| ≤ |psiNat n - (n : ℝ)| + |psiNat n - thetaNat n| := by
    have heq : thetaNat n - (n : ℝ) = (psiNat n - (n : ℝ)) - (psiNat n - thetaNat n) := by ring
    rw [heq]
    exact abs_sub _ _
  have habs_diff : |psiNat n - thetaNat n| ≤ 4 * Real.sqrt (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2 := by
    rw [abs_of_nonneg h2.1]
    exact h2.2.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  have hcomb : |thetaNat n - (n : ℝ)| ≤ (C₀ + 4) * Real.sqrt (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2 := by
    linarith
  have hsqrt : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (n : ℝ)
  have hpow : (Real.log (2 * (n : ℝ))) ^ 2 ≤ 256 * (n : ℝ) ^ (1 / 4 : ℝ) :=
    log_two_mul_sq_le_rpow (n : ℝ) hn1
  calc |thetaNat n - (n : ℝ)|
      ≤ (C₀ + 4) * (n : ℝ) ^ (1 / 2 : ℝ) * (256 * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [← hsqrt]
        exact hcomb.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ = 256 * (C₀ + 4) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = 256 * (C₀ + 4) * (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num

/-- GRH lower bound for `piNat N`: `N / (2 * log N) ≤ piNat N` for large `N`. -/
lemma piNat_lower_bound :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) / (2 * Real.log (N : ℝ)) ≤ (piNat N : ℝ) := by
  obtain ⟨C, hCpos, htheta⟩ := grh_theta_error
  let N₀ : ℕ := max 4 (⌈(2 * C) ^ 4⌉₊ + 1)
  refine ⟨N₀, le_max_left _ _, fun N hN => ?_⟩
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h2C_le : 2 * C ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow4 : (2 * C) ^ 4 ≤ (N : ℝ) := by
      have h1 : (2 * C) ^ 4 ≤ (⌈(2 * C) ^ 4⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(2 * C) ^ 4⌉₊ : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show ⌈(2 * C) ^ 4⌉₊ ≤ N by
          have := (le_max_right 4 _).trans hN; omega)
      exact h1.trans h2
    have h3 : ((2 * C) ^ 4) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hpow4 (by norm_num)
    have h4 : ((2 * C) ^ 4) ^ (1 / 4 : ℝ) = 2 * C := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [h4] at h3
  have hC_term : C * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right h2C_le (Real.rpow_nonneg hNpos.le (3 / 4 : ℝ))
    rw [← Real.rpow_add hNpos, show (1 / 4 : ℝ) + (3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hmul
    linarith
  have htheta_lo : (N : ℝ) / 2 ≤ thetaNat N := by
    have h := (abs_le.mp (htheta N (by omega))).1
    linarith
  have htheta_le_pi : thetaNat N ≤ (piNat N : ℝ) * Real.log (N : ℝ) := by
    unfold thetaNat piNat
    calc ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (N : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
          have hp_le : (p : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
          exact Real.log_le_log hp_pos hp_le
      _ = _ := by simp
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Discrete telescoping identity for `∑_{n=A+1}^{B} (g n - g (n - 1)) * f n`. -/
lemma sum_Ioc_diff_mul (A B : ℕ) (hAB : A < B) (g f : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioc A B, (g n - g (n - 1)) * f n =
      g B * f B - g A * f (A + 1) +
        ∑ n ∈ Finset.Ico (A + 1) B, g n * (f n - f (n + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc A (A + 1) = {A + 1} := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    have h2 : Finset.Ico (A + 1) (A + 1) = ∅ := by simp
    rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, add_zero, Nat.add_sub_cancel]
    ring
  | succ m hm ih =>
    have hIoc : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot1 : m + 1 ∉ Finset.Ioc A m := by simp
    have hIco : Finset.Ico (A + 1) (m + 1) = insert m (Finset.Ico (A + 1) m) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot2 : m ∉ Finset.Ico (A + 1) m := by simp
    rw [hIoc, Finset.sum_insert hnot1, hIco, Finset.sum_insert hnot2, ih, Nat.add_sub_cancel]
    ring

/-- Elementary bound `1 / (4 * n^(5/4)) ≤ (n - 1)^(-1/4) - n^(-1/4)` for `n ≥ 2`. -/
lemma inv_rpow_5_4_le_diff (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤
      4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
  set x : ℝ := ((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))
  set y : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hm_pos _
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hn_pos _
  have hy_le_x : y ≤ x := by
    dsimp [x, y]
    rw [Real.rpow_neg hm_pos.le, Real.rpow_neg hn_pos.le, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hm_pos _)
      (Real.rpow_le_rpow hm_pos.le hm_le (by norm_num))
  have hx4 : x ^ 4 = 1 / ((n - 1 : ℕ) : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num
    rw [Real.rpow_neg_one, ← one_div]
  have hy4 : y ^ 4 = 1 / (n : ℝ) := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
    rw [Real.rpow_neg_one, ← one_div]
  have hdiff4 : x ^ 4 - y ^ 4 = 1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
    rw [hx4, hy4]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    field_simp [hn_pos.ne', (show (n : ℝ) - 1 ≠ 0 by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])]
    ring
  have hpoly : x ^ 4 - y ^ 4 ≤ 4 * x ^ 3 * (x - y) := by
    have hfac : x ^ 4 - y ^ 4 = (x - y) * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) := by ring
    rw [hfac]
    have hsum : x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 ≤ 4 * x ^ 3 := by
      nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx_pos.le hy_pos.le]
    nlinarith [sub_nonneg.mpr hy_le_x]
  have hx3 : x ^ 3 = ((n - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num
  have hcomb : 1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ 4 * ((n - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) * (x - y) := by
    rw [← hdiff4, ← hx3]; exact hpoly
  have hmul_pos : 0 < ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hmul := mul_le_mul_of_nonneg_left hcomb hmul_pos.le
  have hcancel : ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hm_pos]; norm_num
  have hrhs : ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (4 * ((n - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) * (x - y)) =
      4 * (x - y) := by
    calc _ = 4 * (((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) * (x - y) := by ring
      _ = 4 * (x - y) := by rw [hcancel]; ring
  have hlhs : (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤
      ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) := by
    have h1 : ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) =
        1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
      have hsplit : ((n - 1 : ℕ) : ℝ) =
          ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hm_pos]; norm_num
      calc ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)))
          = ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
              (1 / ((n : ℝ) * (((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)))) := by
            rw [← hsplit]
        _ = 1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
            field_simp [hm_pos.ne', hn_pos.ne', hmul_pos.ne', (Real.rpow_pos_of_pos hm_pos (1 / 4 : ℝ)).ne']
    rw [h1, Real.rpow_neg hn_pos.le, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h54 : (n : ℝ) ^ (5 / 4 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [h54]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm_pos.le hm_le (by norm_num)) hn_pos.le
  linarith

/-- Elementary log-log telescoping lower bound for `∑_{n=A+1}^{B} 1 / (n * log n)`. -/
lemma sum_inv_mul_log_ge_log_log (A B : ℕ) (hA : 2 ≤ A) (hAB : A < B) :
    Real.log (Real.log ((B + 1 : ℕ) : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ)) ≤
      ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) := by
  have hstep : ∀ n ∈ Finset.Ioc A B,
      Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤
        (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    have hdiff_log : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← Real.log_div (by positivity) hn_pos.ne']
      have hcast : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
        push_cast; field_simp [hn_pos.ne']
      rw [hcast]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (n : ℝ) by positivity)]
    rw [← Real.log_div hlog1_pos.ne' hlog_pos.ne']
    have hrat : Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 ≤
        1 / ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [div_sub_one hlog_pos.ne']
      calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ)
          ≤ (1 / (n : ℝ)) / Real.log (n : ℝ) := div_le_div_of_nonneg_right hdiff_log hlog_pos.le
        _ = 1 / ((n : ℝ) * Real.log (n : ℝ)) := by rw [div_div]
    exact (Real.log_le_sub_one_of_pos (div_pos hlog1_pos hlog_pos)).trans hrat
  have htel : ∀ B' : ℕ, A < B' →
      ∑ n ∈ Finset.Ioc A B',
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
      Real.log (Real.log ((B' + 1 : ℕ) : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ)) := by
    intro B' hAB'
    induction B', hAB' using Nat.le_induction with
    | base =>
      have h1 : Finset.Ioc A (A + 1) = {A + 1} := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [h1, Finset.sum_singleton]
    | succ m hm ih =>
      have hIoc : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Ioc A m := by simp
      rw [hIoc, Finset.sum_insert hnot, ih]
      ring
  rw [← htel B hAB]
  exact Finset.sum_le_sum hstep

/-- Sharp Mertens interval lower bound under GRH. -/
lemma mertens_interval_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℕ, 2 ≤ A → A < B →
      Real.log (Real.log ((B + 1 : ℕ) : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ)) -
        C / (A : ℝ) ^ (1 / 4 : ℝ) ≤
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  obtain ⟨Cθ, hCθ, htheta⟩ := grh_theta_error
  refine ⟨30 * Cθ, by positivity, fun A B hA hAB => ?_⟩
  let f : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ))
  let E : ℕ → ℝ := fun n => thetaNat n - (n : ℝ)
  have hprime_diff : ∀ n ∈ Finset.Ioc A B,
      (thetaNat n - thetaNat (n - 1)) * f n =
        if n.Prime then (1 : ℝ) / (n : ℝ) else 0 := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hstep : thetaNat n - thetaNat (n - 1) = if n.Prime then Real.log (n : ℝ) else 0 := by
      unfold thetaNat
      have hrange : Finset.range (n + 1) = insert n (Finset.range n) := Finset.range_add_one
      have hsub : n - 1 + 1 = n := by omega
      rw [hsub, hrange, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.sum_insert (by simp)]; ring
      · ring
    rw [hstep]
    dsimp [f]
    split_ifs
    · field_simp [hlog_ne]
    · simp
  have hsum_prime :
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ n ∈ Finset.Ioc A B, (thetaNat n - thetaNat (n - 1)) * f n := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun n hn => (hprime_diff n hn).symm
  have hsum_main :
      ∑ n ∈ Finset.Ioc A B, f n =
      ∑ n ∈ Finset.Ioc A B, (((n : ℝ) - ((n - 1 : ℕ) : ℝ)) * f n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [Nat.cast_sub hn1, Nat.cast_one]
    ring
  have hdiff_eq :
      (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (∑ n ∈ Finset.Ioc A B, f n) =
      E B * f B - E A * f (A + 1) + ∑ n ∈ Finset.Ico (A + 1) B, E n * (f n - f (n + 1)) := by
    rw [hsum_prime, hsum_main, ← Finset.sum_sub_distrib]
    have hcongr :
        ∑ n ∈ Finset.Ioc A B, ((thetaNat n - thetaNat (n - 1)) * f n -
          ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) * f n) =
        ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [E]; ring
    rw [hcongr]
    exact sum_Ioc_diff_mul A B hAB E f
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA14_pos : 0 < (A : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hA_pos _
  have hEB : |E B * f B| ≤ 2 * Cθ / (A : ℝ) ^ (1 / 4 : ℝ) := by
    rw [abs_mul]
    have hfB : |f B| = 1 / ((B : ℝ) * Real.log (B : ℝ)) :=
      abs_of_nonneg (by dsimp [f]; positivity)
    rw [hfB]
    have hlogB : 1 / 2 ≤ Real.log (B : ℝ) := by
      have h1 : Real.log 2 ≤ Real.log (B : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ B))
      linarith [log_two_gt_half]
    have hEB_bd : |E B| ≤ Cθ * (B : ℝ) ^ (3 / 4 : ℝ) := htheta B (by omega)
    have hB14 : (A : ℝ) ^ (1 / 4 : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hA_pos.le (by exact_mod_cast hAB.le) (by norm_num)
    have hBsplit : (B : ℝ) = (B : ℝ) ^ (3 / 4 : ℝ) * (B : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hB_pos]; norm_num
    calc |E B| * (1 / ((B : ℝ) * Real.log (B : ℝ)))
        ≤ (Cθ * (B : ℝ) ^ (3 / 4 : ℝ)) * (1 / ((B : ℝ) * (1 / 2))) := by
          refine mul_le_mul hEB_bd ?_ (by positivity) (by positivity)
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlogB hB_pos.le)
      _ = 2 * Cθ / (B : ℝ) ^ (1 / 4 : ℝ) := by
          calc (Cθ * (B : ℝ) ^ (3 / 4 : ℝ)) * (1 / ((B : ℝ) * (1 / 2)))
              = (Cθ * (B : ℝ) ^ (3 / 4 : ℝ)) * (1 / (((B : ℝ) ^ (3 / 4 : ℝ) * (B : ℝ) ^ (1 / 4 : ℝ)) * (1 / 2))) := by
                rw [← hBsplit]
            _ = 2 * Cθ / (B : ℝ) ^ (1 / 4 : ℝ) := by
                field_simp [hB_pos.ne', (Real.rpow_pos_of_pos hB_pos (3 / 4 : ℝ)).ne',
                  (Real.rpow_pos_of_pos hB_pos (1 / 4 : ℝ)).ne']
      _ ≤ 2 * Cθ / (A : ℝ) ^ (1 / 4 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hA14_pos hB14
  have hEA : |E A * f (A + 1)| ≤ 2 * Cθ / (A : ℝ) ^ (1 / 4 : ℝ) := by
    rw [abs_mul]
    have hA1_pos : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogA1 : 1 / 2 ≤ Real.log ((A + 1 : ℕ) : ℝ) := by
      have h1 : Real.log 2 ≤ Real.log ((A + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ A + 1))
      linarith [log_two_gt_half]
    have hfA1 : |f (A + 1)| = 1 / (((A + 1 : ℕ) : ℝ) * Real.log ((A + 1 : ℕ) : ℝ)) :=
      abs_of_nonneg (by dsimp [f]; positivity)
    rw [hfA1]
    have hEA_bd : |E A| ≤ Cθ * (A : ℝ) ^ (3 / 4 : ℝ) := htheta A hA
    have hAsplit : (A : ℝ) = (A : ℝ) ^ (3 / 4 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hA_pos]; norm_num
    calc |E A| * (1 / (((A + 1 : ℕ) : ℝ) * Real.log ((A + 1 : ℕ) : ℝ)))
        ≤ (Cθ * (A : ℝ) ^ (3 / 4 : ℝ)) * (1 / ((A : ℝ) * (1 / 2))) := by
          refine mul_le_mul hEA_bd ?_ (by positivity) (by positivity)
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact mul_le_mul (by exact_mod_cast (by omega : A ≤ A + 1)) hlogA1 (by norm_num) hA1_pos.le
      _ = 2 * Cθ / (A : ℝ) ^ (1 / 4 : ℝ) := by
          calc (Cθ * (A : ℝ) ^ (3 / 4 : ℝ)) * (1 / ((A : ℝ) * (1 / 2)))
              = (Cθ * (A : ℝ) ^ (3 / 4 : ℝ)) * (1 / (((A : ℝ) ^ (3 / 4 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ)) * (1 / 2))) := by
                rw [← hAsplit]
            _ = 2 * Cθ / (A : ℝ) ^ (1 / 4 : ℝ) := by
                field_simp [hA_pos.ne', (Real.rpow_pos_of_pos hA_pos (3 / 4 : ℝ)).ne', hA14_pos.ne']
  have hsum_err : |∑ n ∈ Finset.Ico (A + 1) B, E n * (f n - f (n + 1))| ≤
      24 * Cθ / (A : ℝ) ^ (1 / 4 : ℝ) := by
    have hterm : ∀ n ∈ Finset.Ico (A + 1) B,
        |E n * (f n - f (n + 1))| ≤
          (6 * Cθ) * (4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ)))) := by
      intro n hn
      have hn3 : 3 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogn : 1 / 2 < Real.log (n : ℝ) := by
        have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 2 ≤ n))
        linarith [log_two_gt_half]
      have hlogn1 : 1 / 2 < Real.log ((n + 1 : ℕ) : ℝ) := by
        have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 2 ≤ n + 1))
        linarith [log_two_gt_half]
      have hdiff_nn : 0 ≤ f n - f (n + 1) := by
        dsimp [f]
        have hle : (n : ℝ) * Real.log (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul (by exact_mod_cast (by omega : n ≤ n + 1))
            (Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))) (by linarith) hn1_pos.le
        linarith [one_div_le_one_div_of_le (by positivity) hle]
      have hdiff_le : f n - f (n + 1) ≤ 6 / ((n : ℝ) ^ 2) := by
        dsimp [f]
        have hnum : ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ) ≤
            3 * Real.log ((n + 1 : ℕ) : ℝ) := by
          have hlog_inc : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
            rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
            have hcast : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
              push_cast; field_simp [hn_pos.ne']
            rw [hcast]
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (n : ℝ) by positivity)]
          have hmul : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
            calc _ ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hlog_inc hn_pos.le
              _ = 1 := by field_simp [hn_pos.ne']
          have hnum_eq : ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ) =
              Real.log ((n + 1 : ℕ) : ℝ) + (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
            push_cast; ring
          linarith
        have hden : (n : ℝ) ^ 2 * (1 / 2) * Real.log ((n + 1 : ℕ) : ℝ) ≤
            (n : ℝ) * Real.log (n : ℝ) * (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
          have h1 : (n : ℝ) * (1 / 2) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
          have h2 : (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤
              ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
            have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
            nlinarith
          have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
          linarith [show (n : ℝ) ^ 2 * (1 / 2) * Real.log ((n + 1 : ℕ) : ℝ) =
            ((n : ℝ) * (1 / 2)) * ((n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) by ring]
        have heq : 1 / ((n : ℝ) * Real.log (n : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) =
            (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ)) /
              ((n : ℝ) * Real.log (n : ℝ) * (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) := by
          field_simp [hn_pos.ne', hn1_pos.ne', hlogn.ne', hlogn1.ne']
        rw [heq]
        calc _ ≤ (3 * Real.log ((n + 1 : ℕ) : ℝ)) /
              ((n : ℝ) ^ 2 * (1 / 2) * Real.log ((n + 1 : ℕ) : ℝ)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 6 / (n : ℝ) ^ 2 := by
            field_simp [hn_pos.ne', hlogn1.ne']; ring
      rw [abs_mul, abs_of_nonneg hdiff_nn]
      have hEn : |E n| ≤ Cθ * (n : ℝ) ^ (3 / 4 : ℝ) := htheta n (by omega)
      have h54 : (n : ℝ) ^ (3 / 4 : ℝ) * (1 / (n : ℝ) ^ 2) = (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
        rw [one_div, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
        norm_num
      calc |E n| * (f n - f (n + 1))
          ≤ (Cθ * (n : ℝ) ^ (3 / 4 : ℝ)) * (6 / (n : ℝ) ^ 2) :=
            mul_le_mul hEn hdiff_le hdiff_nn (by positivity)
        _ = 6 * Cθ * ((n : ℝ) ^ (3 / 4 : ℝ) * (1 / (n : ℝ) ^ 2)) := by ring
        _ = 6 * Cθ * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by rw [h54]
        _ ≤ 6 * Cθ * (4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (inv_rpow_5_4_le_diff n (by omega)) (by positivity)
    have htel : ∑ n ∈ Finset.Ico (A + 1) B,
        (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ))) ≤
        (A : ℝ) ^ (-(1 / 4 : ℝ)) := by
      by_cases h1 : A + 1 < B
      · have heq : ∀ B' : ℕ, A + 1 < B' →
            ∑ n ∈ Finset.Ico (A + 1) B',
              (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ))) =
            (A : ℝ) ^ (-(1 / 4 : ℝ)) - ((B' - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
          intro B' hB'
          induction B', hB' using Nat.le_induction with
          | base =>
            have hI : Finset.Ico (A + 1) (A + 2) = {A + 1} := by
              ext n; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
            rw [hI, Finset.sum_singleton]
            simp only [Nat.add_sub_cancel]
            have : A + 1 + 1 - 1 = A + 1 := by omega
            rw [this]
          | succ m hm ih =>
            have hI : Finset.Ico (A + 1) (m + 1) = insert m (Finset.Ico (A + 1) m) := by
              ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp), ih]
            simp only [Nat.add_sub_cancel]
            ring
        rw [heq B h1]
        have hnn : 0 ≤ ((B - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        linarith
      · have hempty : Finset.Ico (A + 1) B = ∅ := by
          ext n; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
        rw [hempty, Finset.sum_empty]
        exact Real.rpow_nonneg hA_pos.le _
    calc |∑ n ∈ Finset.Ico (A + 1) B, E n * (f n - f (n + 1))|
        ≤ ∑ n ∈ Finset.Ico (A + 1) B, |E n * (f n - f (n + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico (A + 1) B,
            (6 * Cθ) * (4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ)))) :=
          Finset.sum_le_sum hterm
      _ = 24 * Cθ * ∑ n ∈ Finset.Ico (A + 1) B,
            (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 24 * Cθ * (A : ℝ) ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left htel (by positivity)
      _ = 24 * Cθ / (A : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_neg hA_pos.le, ← div_eq_mul_inv]
  have hdiff_abs : |(∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (∑ n ∈ Finset.Ioc A B, f n)| ≤ 30 * Cθ / (A : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hdiff_eq]
    have h1 := abs_add_le (E B * f B - E A * f (A + 1))
      (∑ n ∈ Finset.Ico (A + 1) B, E n * (f n - f (n + 1)))
    have h2 := abs_sub (E B * f B) (E A * f (A + 1))
    linarith [h1, h2, hEB, hEA, hsum_err, show 0 < Cθ / (A : ℝ) ^ (1 / 4 : ℝ) by positivity,
      show 2 * Cθ / (A : ℝ) ^ (1 / 4 : ℝ) + 2 * Cθ / (A : ℝ) ^ (1 / 4 : ℝ) + 24 * Cθ / (A : ℝ) ^ (1 / 4 : ℝ) =
        28 * Cθ / (A : ℝ) ^ (1 / 4 : ℝ) by ring,
      show 30 * Cθ / (A : ℝ) ^ (1 / 4 : ℝ) = 28 * Cθ / (A : ℝ) ^ (1 / 4 : ℝ) + 2 * (Cθ / (A : ℝ) ^ (1 / 4 : ℝ)) by ring]
  have hlo_main := sum_inv_mul_log_ge_log_log A B hA hAB
  have hlo_diff := (abs_le.mp hdiff_abs).1
  linarith

/-- Mertens initial-segment lower bound: `log (log z) - C ≤ ∑_{p ≤ z} 1 / p` for `z ≥ 4`. -/
lemma mertens_upto_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 4 ≤ z →
      Real.log (Real.log z) - C ≤
      ∑ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  obtain ⟨C₀, hC₀, hM⟩ := mertens_interval_lower
  refine ⟨C₀ + |Real.log (Real.log 3)| + 1, by positivity, fun z hz => ?_⟩
  set B := ⌊z⌋₊
  have hB4 : 4 ≤ B := Nat.le_floor hz
  have hB1 : z < ((B + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one z
  have hsub : (Finset.Ioc 2 B).filter Nat.Prime ⊆ (Finset.range (B + 1)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp hI).2; omega), hpr⟩
  have h1 := hM 2 B (le_refl 2) (by omega)
  have hlogz : Real.log (Real.log z) ≤ Real.log (Real.log ((B + 1 : ℕ) : ℝ)) := by
    refine Real.log_le_log (Real.log_pos (by linarith)) ?_
    exact Real.log_le_log (by linarith) hB1.le
  have hA14 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  have hCdiv : C₀ / ((2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ C₀ := by
    push_cast; exact div_le_self hC₀.le hA14
  have hsum_le : ∑ p ∈ (Finset.Ioc 2 B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hlog3 : Real.log (Real.log ((2 + 1 : ℕ) : ℝ)) ≤ |Real.log (Real.log 3)| := by
    push_cast; norm_num; exact le_abs_self _
  change Real.log (Real.log z) - (C₀ + |Real.log (Real.log 3)| + 1) ≤
    ∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  calc Real.log (Real.log z) - (C₀ + |Real.log (Real.log 3)| + 1)
      = Real.log (Real.log z) - |Real.log (Real.log 3)| - C₀ - 1 := by ring
    _ ≤ Real.log (Real.log z) - |Real.log (Real.log 3)| - C₀ := by linarith
    _ ≤ Real.log (Real.log ((B + 1 : ℕ) : ℝ)) - Real.log (Real.log ((2 + 1 : ℕ) : ℝ)) -
          C₀ / ((2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
        sub_le_sub (sub_le_sub hlogz hlog3) hCdiv
    _ ≤ ∑ p ∈ (Finset.Ioc 2 B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := h1
    _ ≤ ∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := hsum_le

set_option maxHeartbeats 800000 in
/-- Sharp Mertens lower bound summed over `poolH ε N j` for `j ∈ range B \ S`. -/
lemma mertens_poolH_sdiff_lower {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : Finset ℕ, S ⊆ Finset.range (ChowlaPoolTypeI.poolB ε N) →
        ((ChowlaPoolTypeI.poolB ε N - S.card : ℕ) : ℝ) * Real.log 2 - 4 ≤
        ∑ j ∈ (Finset.range (ChowlaPoolTypeI.poolB ε N)) \ S,
          ∑ p ∈ ChowlaPoolTypeI.poolH ε N j, (1 : ℝ) / (p : ℝ) := by
  obtain ⟨C₀, hC₀, hM⟩ := mertens_interval_lower
  obtain ⟨L₁, hL₁4, hL₁⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := max (16 * (C₀ + 1) ^ 4) 64) (α := 4) (c := 1 / 4) (β := ε / 8)
    (by positivity) (by norm_num) (by positivity)
  let L₂ : ℝ := max L₁ (max 16 ((4 : ℝ) ^ (8 / ε)))
  let N₀ : ℕ := max 100 (⌈Real.exp L₂⌉₊ + 1)
  refine ⟨N₀, le_max_left _ _, fun N hN S hS => ?_⟩
  have hN100 : 100 ≤ N := (le_max_left _ _).trans hN
  set L : ℝ := Real.log (N : ℝ)
  set B : ℕ := ChowlaPoolTypeI.poolB ε N
  have hL_ge_L2 : L₂ ≤ L := by
    have h1 : Real.exp L₂ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp L₂⌉₊ ≤ N by
        have := (le_max_right 100 _).trans hN; omega))
    calc L₂ = Real.log (Real.exp L₂) := (Real.log_exp L₂).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos L₂) h1
  have hL16 : 16 ≤ L := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL_ge_L2
  have hL_pos : 0 < L := by linarith
  have hL_pow4 : (4 : ℝ) ≤ L ^ (ε / 8) := by
    have h1 : (4 : ℝ) ^ (8 / ε) ≤ L := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL_ge_L2
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ ε / 8 by positivity)
    rw [← Real.rpow_mul (by norm_num), show (8 / ε) * (ε / 8) = 1 by field_simp [hε0.ne'],
      Real.rpow_one] at h2
    exact h2
  have hexp_big : max (16 * (C₀ + 1) ^ 4) 64 * L ^ (4 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * L ^ (ε / 8)) :=
    hL₁ L ((le_max_left _ _).trans hL_ge_L2)
  have hB_le_L : (B : ℝ) ≤ L := by
    unfold B ChowlaPoolTypeI.poolB
    have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have hlogL_le : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
    have hnum_le : (1 / 2 - ε / 4) * Real.log L / Real.log 2 ≤ L := by
      have h1 : 1 / 2 - ε / 4 ≤ 1 / 2 := by linarith
      have h2 := log_two_gt_half
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hnn_num : 0 ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 := by
      have h1 : 0 ≤ 1 / 2 - ε / 4 := by linarith
      have h2 : 0 < Real.log 2 := by linarith [log_two_gt_half]
      positivity
    exact (Nat.floor_le hnn_num).trans hnum_le
  have hcard_sdiff : ((Finset.range B \ S).card : ℝ) = ((B - S.card : ℕ) : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS, Finset.card_range]
  have hterm : ∀ j ∈ Finset.range B \ S,
      Real.log 2 - 1 / ((2 : ℝ) ^ j * L ^ (ε / 8)) - 2 / L ^ (1 : ℝ) ≤
      ∑ p ∈ ChowlaPoolTypeI.poolH ε N j, (1 : ℝ) / (p : ℝ) := by
    intro j _
    set u : ℝ := ChowlaPoolTypeI.poolBound ε N j
    have hu_eq : u = (2 : ℝ) ^ j * L ^ (ε / 8) := rfl
    have hu_ge4 : 4 ≤ u := by
      rw [hu_eq]
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have hu_ge_base : L ^ (ε / 8) ≤ u := by
      rw [hu_eq]
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    set A_j : ℕ := ⌊Real.exp u⌋₊
    set B_j : ℕ := ⌊Real.exp (2 * u)⌋₊
    have hexp_u_ge : Real.exp 4 ≤ Real.exp u := Real.exp_le_exp.mpr hu_ge4
    have hexp4_gt : (16 : ℝ) ≤ Real.exp 4 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (2 : ℝ) ^ 4 < Real.exp 1 ^ 4 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
    have hAj_ge_half : Real.exp u / 2 ≤ (A_j : ℝ) := by
      have hfl : Real.exp u - 1 < (A_j : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u)]
      linarith
    have hAj_ge2 : 2 ≤ A_j := by
      have : (2 : ℝ) ≤ (A_j : ℝ) := by linarith
      exact_mod_cast this
    have hAj_lt_Bj : A_j < B_j := by
      have h1 : Real.exp u + 1 < Real.exp (2 * u) := by
        have hsq : Real.exp (2 * u) = Real.exp u * Real.exp u := by
          rw [← Real.exp_add]; ring_nf
        rw [hsq]
        nlinarith [hexp_u_ge, hexp4_gt]
      have h2 : ((A_j + 1 : ℕ) : ℝ) < Real.exp (2 * u) := by
        push_cast; linarith [Nat.floor_le (Real.exp_nonneg u)]
      have h3 : A_j + 1 ≤ B_j := Nat.le_floor h2.le
      omega
    have hM_j := hM A_j B_j hAj_ge2 hAj_lt_Bj
    -- Relate log log (B_j + 1) - log log (A_j + 1) to log 2 - 1 / u
    have hlogB : 2 * u ≤ Real.log ((B_j + 1 : ℕ) : ℝ) := by
      have hlt : Real.exp (2 * u) < ((B_j + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_floor_add_one (Real.exp (2 * u))
      calc 2 * u = Real.log (Real.exp (2 * u)) := (Real.log_exp _).symm
        _ ≤ Real.log ((B_j + 1 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos _) hlt.le
    have hlogA : Real.log ((A_j + 1 : ℕ) : ℝ) ≤ u + 1 := by
      have hle : ((A_j + 1 : ℕ) : ℝ) ≤ Real.exp u + 1 := by
        push_cast; linarith [Nat.floor_le (Real.exp_nonneg u)]
      have hle2 : Real.exp u + 1 ≤ Real.exp (u + 1) := by
        rw [Real.exp_add]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        nlinarith [hexp_u_ge, hexp4_gt]
      calc Real.log ((A_j + 1 : ℕ) : ℝ) ≤ Real.log (Real.exp (u + 1)) :=
            Real.log_le_log (by positivity) (hle.trans hle2)
        _ = u + 1 := Real.log_exp _
    have hloglog : Real.log 2 - 1 / u ≤
        Real.log (Real.log ((B_j + 1 : ℕ) : ℝ)) - Real.log (Real.log ((A_j + 1 : ℕ) : ℝ)) := by
      have h1 : Real.log (2 * u) ≤ Real.log (Real.log ((B_j + 1 : ℕ) : ℝ)) :=
        Real.log_le_log (by linarith) hlogB
      have h2 : Real.log (Real.log ((A_j + 1 : ℕ) : ℝ)) ≤ Real.log (u + 1) :=
        Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < A_j + 1))) hlogA
      have h3 : Real.log (2 * u) - Real.log (u + 1) = Real.log 2 - Real.log (1 + 1 / u) := by
        rw [Real.log_mul (by norm_num) (by linarith)]
        have heq : (u + 1) / u = 1 + 1 / u := by field_simp [show u ≠ 0 by linarith]
        rw [← heq, Real.log_div (by linarith) (by linarith)]
        ring
      have h4 : Real.log (1 + 1 / u) ≤ 1 / u := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / u by positivity)]
      linarith
    -- Compare C₀ / A_j^(1/4) and prime divisors of N against 1 / L each
    have hAj14_ge : (C₀ + 1) * L ≤ (A_j : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (16 * (C₀ + 1) ^ 4) * L ^ (4 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * u) := by
        calc (16 * (C₀ + 1) ^ 4) * L ^ (4 : ℝ)
            ≤ max (16 * (C₀ + 1) ^ 4) 64 * L ^ (4 : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ Real.exp ((1 / 4 : ℝ) * L ^ (ε / 8)) := hexp_big
          _ ≤ Real.exp ((1 / 4 : ℝ) * u) := Real.exp_le_exp.mpr (by linarith)
      have h2 : 2 * ((C₀ + 1) * L) ^ 4 ≤ Real.exp u := by
        have h3 : (16 * (C₀ + 1) ^ 4) * L ^ (4 : ℝ) = 16 * ((C₀ + 1) * L) ^ 4 := by
          rw [show L ^ (4 : ℝ) = L ^ (4 : ℕ) by exact_mod_cast Real.rpow_natCast L 4]
          ring
        have h1' : 16 * ((C₀ + 1) * L) ^ 4 ≤ Real.exp ((1 / 4 : ℝ) * u) := by rw [← h3]; exact h1
        have h4 : Real.exp ((1 / 4 : ℝ) * u) ≤ Real.exp u :=
          Real.exp_le_exp.mpr (by linarith)
        have hpos : 0 ≤ ((C₀ + 1) * L) ^ 4 := by positivity
        calc 2 * ((C₀ + 1) * L) ^ 4 ≤ 16 * ((C₀ + 1) * L) ^ 4 := by linarith
          _ ≤ Real.exp ((1 / 4 : ℝ) * u) := h1'
          _ ≤ Real.exp u := h4
      have h5 : ((C₀ + 1) * L) ^ 4 ≤ (A_j : ℝ) := by linarith [hAj_ge_half]
      have h6 := Real.rpow_le_rpow (by positivity) h5 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h6
      norm_num at h6
      exact h6
    have hC_err : C₀ / (A_j : ℝ) ^ (1 / 4 : ℝ) ≤ 1 / L := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) hL_pos]
      have : C₀ * L ≤ (C₀ + 1) * L := by nlinarith
      linarith
    -- Excise primes dividing N from Ioc A_j B_j
    have hsub_sum :
        ∑ p ∈ (Finset.Ioc A_j B_j).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        (∑ p ∈ ChowlaPoolTypeI.poolH ε N j, (1 : ℝ) / (p : ℝ)) +
        ∑ p ∈ ((Finset.Ioc A_j B_j).filter Nat.Prime).filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Ioc A_j B_j).filter Nat.Prime) (fun p => ¬ p ∣ N)]
      refine add_le_add ?_ (le_of_eq (Finset.sum_congr (by ext p; simp) fun _ _ => rfl))
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp1, hnd⟩
      rcases Finset.mem_filter.mp hp1 with ⟨hI, hpr⟩
      exact Finset.mem_filter.mpr ⟨hI, hpr, hnd⟩
    have hdiv_err :
        ∑ p ∈ ((Finset.Ioc A_j B_j).filter Nat.Prime).filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) ≤
        1 / L := by
      have hpf : (N.primeFactors.card : ℝ) ≤ 2 * L := by
        have h2pow : 2 ^ N.primeFactors.card ≤ N := by
          calc 2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by simp
            _ ≤ ∏ p ∈ N.primeFactors, p :=
                Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
            _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
        have hlog : Real.log ((2 : ℝ) ^ N.primeFactors.card) ≤ L :=
          Real.log_le_log (by positivity) (by exact_mod_cast h2pow)
        rw [Real.log_pow] at hlog
        have h2 := log_two_gt_half
        nlinarith [Nat.cast_nonneg (α := ℝ) N.primeFactors.card]
      have hAj_big : 2 * L ^ 2 ≤ (A_j : ℝ) := by
        have h1 : 64 * L ^ (4 : ℝ) ≤ Real.exp u := by
          calc 64 * L ^ (4 : ℝ) ≤ max (16 * (C₀ + 1) ^ 4) 64 * L ^ (4 : ℝ) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
            _ ≤ Real.exp ((1 / 4 : ℝ) * L ^ (ε / 8)) := hexp_big
            _ ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
        have hL4_eq : L ^ (4 : ℝ) = L ^ 4 := by exact_mod_cast Real.rpow_natCast L 4
        rw [hL4_eq] at h1
        have hL2_ge1 : 1 ≤ L ^ 2 := by nlinarith
        have hL2_le_L4 : L ^ 2 ≤ L ^ 4 := by nlinarith [sq_nonneg L]
        linarith
      calc ∑ p ∈ ((Finset.Ioc A_j B_j).filter Nat.Prime).filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ ((Finset.Ioc A_j B_j).filter Nat.Prime).filter (fun p => p ∣ N), (1 : ℝ) / (A_j : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpgt : A_j < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
            exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < A_j)) (by exact_mod_cast hpgt.le)
        _ = ((((Finset.Ioc A_j B_j).filter Nat.Prime).filter (fun p => p ∣ N)).card : ℝ) / (A_j : ℝ) := by
            simp [div_eq_mul_inv]
        _ ≤ (N.primeFactors.card : ℝ) / (A_j : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg A_j)
            exact_mod_cast Finset.card_le_card fun p hp =>
              Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
                (Finset.mem_filter.mp hp).2, by omega⟩
        _ ≤ (2 * L) / (2 * L ^ 2) :=
            div_le_div₀ (by positivity) hpf (by positivity) hAj_big
        _ = 1 / L := by field_simp [hL_pos.ne']
    rw [Real.rpow_one, ← hu_eq]
    linarith [show 1 / L + 1 / L = 2 / L by ring]
  have hgeom : ∑ j ∈ Finset.range B \ S, (1 : ℝ) / ((2 : ℝ) ^ j * L ^ (ε / 8)) ≤ 2 := by
    have hsub : ∑ j ∈ Finset.range B \ S, (1 : ℝ) / ((2 : ℝ) ^ j * L ^ (ε / 8)) ≤
        ∑ j ∈ Finset.range B, (1 : ℝ) / ((2 : ℝ) ^ j * L ^ (ε / 8)) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity
    have hsum2 : ∑ j ∈ Finset.range B, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
      have h := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) B
      rw [h]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ B := by positivity
      linarith [show ((1 / 2 : ℝ) ^ B - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ B by ring]
    have heq : ∑ j ∈ Finset.range B, (1 : ℝ) / ((2 : ℝ) ^ j * L ^ (ε / 8)) =
        (1 / L ^ (ε / 8)) * ∑ j ∈ Finset.range B, ((1 / 2 : ℝ) ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_div_pow]; ring
    rw [heq] at hsub
    have hinv : 1 / L ^ (ε / 8) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    calc ∑ j ∈ Finset.range B \ S, (1 : ℝ) / ((2 : ℝ) ^ j * L ^ (ε / 8))
        ≤ (1 / L ^ (ε / 8)) * ∑ j ∈ Finset.range B, ((1 / 2 : ℝ) ^ j) := hsub
      _ ≤ 1 * 2 := mul_le_mul hinv hsum2 (by positivity) zero_le_one
      _ = 2 := one_mul 2
  have h2L : ∑ _j ∈ Finset.range B \ S, (2 : ℝ) / L ^ (1 : ℝ) ≤ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, Real.rpow_one]
    have hcard_le : ((Finset.range B \ S).card : ℝ) ≤ L := by
      have h1 : (Finset.range B \ S).card ≤ B := by
        calc (Finset.range B \ S).card ≤ (Finset.range B).card := Finset.card_le_card Finset.sdiff_subset
          _ = B := Finset.card_range B
      exact (Nat.cast_le.mpr h1).trans hB_le_L
    calc ((Finset.range B \ S).card : ℝ) * (2 / L)
        ≤ L * (2 / L) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 := by field_simp [hL_pos.ne']
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_sub_distrib] at hsum
  rw [Finset.sum_const, nsmul_eq_mul, hcard_sdiff] at hsum
  change ((B - S.card : ℕ) : ℝ) * Real.log 2 - 4 ≤
    ∑ j ∈ Finset.range B \ S, ∑ p ∈ ChowlaPoolTypeI.poolH ε N j, (1 : ℝ) / (p : ℝ)
  linarith [hsum, hgeom, h2L]

end KcOmegaParityExceptionalIntervalV2.MertensPnt
