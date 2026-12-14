import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.MathlibNt.SieveTheory.Arithmetic.LiuLogarithmicIntegral

/-
SPDX-License-Identifier: Apache-2.0
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.Liu.Weights.LiuWeightROuter (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped BigOperators

namespace MathlibNt.SieveTheory.LiuWeight

open Finset

noncomputable def liuMainFullSum
    (main : ℝ → ℝ) (Y X d l : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range (X + 1), f a * liuScaledAPError main Y a d l

noncomputable def liuMainCoprimeSum
    (main : ℝ → ℝ) (Y X d l : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range (X + 1),
    if a.Coprime d then f a * liuScaledAPError main Y a d l else 0

theorem liuMainFullSum_eq_coprime_add_noncoprime
    (main : ℝ → ℝ) (Y X d l : ℕ) (f : ℕ → ℝ) :
    liuMainFullSum main Y X d l f =
      liuMainCoprimeSum main Y X d l f +
        liuMainNoncoprimeSum main Y X d l f := by
  classical
  unfold liuMainFullSum liuMainCoprimeSum liuMainNoncoprimeSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a.Coprime d <;> simp [ha]

noncomputable def liuPaperQSourceFullSignedWeightedSum
    (main : ℝ → ℝ) (N : ℕ) (ε : ℝ) : ℝ :=
  ∑ d ∈ (liuPaperQModulus N ε).divisors.filter
      (fun d => d ≤ liuSourceD2 N),
    (3 : ℝ) ^ d.primeFactors.card *
      liuMainFullSum main N N d (N % d)
        (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))

noncomputable def liuSourceDEpsilon (N : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor ((N : ℝ) ^ (1 / 2 - ε : ℝ))

theorem liuSourceDEpsilon_le_liuSourceD2
    (N : ℕ) (ε : ℝ) (hN : 1 ≤ N) (hε : 0 ≤ ε) :
    liuSourceDEpsilon N ε ≤ liuSourceD2 N := by
  unfold liuSourceDEpsilon liuSourceD2
  apply Nat.floor_mono
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast hN
  · linarith

noncomputable def liuPaperQSourceFullDistributionMajorant
    (main : ℝ → ℝ) (N : ℕ) (ε : ℝ) : ℝ :=
  ∑ d ∈ (liuPaperQModulus N ε).divisors.filter
      (fun d => d ≤ liuSourceDEpsilon N ε),
    (3 : ℝ) ^ d.primeFactors.card *
      |liuMainFullSum main N N d (N % d)
        (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))|

noncomputable def liuPaperQSourceCoprimeDistributionMajorant
    (main : ℝ → ℝ) (N : ℕ) (ε : ℝ) : ℝ :=
  ∑ d ∈ (liuPaperQModulus N ε).divisors.filter
      (fun d => d ≤ liuSourceDEpsilon N ε),
    (3 : ℝ) ^ d.primeFactors.card *
      |liuMainCoprimeSum main N N d (N % d)
        (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))|

set_option maxHeartbeats 800000 in

theorem liuPaperQSourceFullDistributionMajorant_le_coprime_add_r1
    (main : ℝ → ℝ) (N : ℕ) (ε : ℝ) (hN : 1 ≤ N) (hε : 0 ≤ ε) :
    liuPaperQSourceFullDistributionMajorant main N ε ≤
      liuPaperQSourceCoprimeDistributionMajorant main N ε +
        liuPaperQSourceR1Majorant main N ε := by
  classical
  have hD := liuSourceDEpsilon_le_liuSourceD2 N ε hN hε
  have hnoncop :
      (∑ d ∈ (liuPaperQModulus N ε).divisors.filter
          (fun d => d ≤ liuSourceDEpsilon N ε),
          (3 : ℝ) ^ d.primeFactors.card *
            |liuMainNoncoprimeSum main N N d (N % d)
              (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))|) ≤
        liuPaperQSourceR1Majorant main N ε := by
    unfold liuPaperQSourceR1Majorant
    calc
      (∑ d ∈ (liuPaperQModulus N ε).divisors.filter
          (fun d => d ≤ liuSourceDEpsilon N ε),
          (3 : ℝ) ^ d.primeFactors.card *
            |liuMainNoncoprimeSum main N N d (N % d)
              (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))|) ≤
          ∑ d ∈ (liuPaperQModulus N ε).divisors.filter
            (fun d => d ≤ liuSourceDEpsilon N ε),
            (3 : ℝ) ^ d.primeFactors.card *
              liuMainNoncoprimeMajorant main N N d (N % d)
                (liuWeight N (liuSourceZ10 N) (liuSourceY3 N)) := by
        apply Finset.sum_le_sum
        intro d _
        exact mul_le_mul_of_nonneg_left
          (abs_liuMainNoncoprimeSum_le main N N d (N % d)
            (liuWeight N (liuSourceZ10 N) (liuSourceY3 N)))
          (by positivity)
      _ ≤ ∑ d ∈ (liuPaperQModulus N ε).divisors.filter
            (fun d => d ≤ liuSourceD2 N),
            (3 : ℝ) ^ d.primeFactors.card *
              liuMainNoncoprimeMajorant main N N d (N % d)
                (liuWeight N (liuSourceZ10 N) (liuSourceY3 N)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hd
          rw [Finset.mem_filter] at hd ⊢
          exact ⟨hd.1, hd.2.trans hD⟩
        · intro d _ _
          exact mul_nonneg (by positivity)
            ((abs_nonneg _).trans
              (abs_liuMainNoncoprimeSum_le main N N d (N % d)
                (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))))
  unfold liuPaperQSourceFullDistributionMajorant
    liuPaperQSourceCoprimeDistributionMajorant
  calc
    (∑ d ∈ (liuPaperQModulus N ε).divisors.filter
        (fun d => d ≤ liuSourceDEpsilon N ε),
        (3 : ℝ) ^ d.primeFactors.card *
          |liuMainFullSum main N N d (N % d)
            (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))|) ≤
        ∑ d ∈ (liuPaperQModulus N ε).divisors.filter
          (fun d => d ≤ liuSourceDEpsilon N ε),
          (3 : ℝ) ^ d.primeFactors.card *
            (|liuMainCoprimeSum main N N d (N % d)
                (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))| +
              |liuMainNoncoprimeSum main N N d (N % d)
                (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))|) := by
      apply Finset.sum_le_sum
      intro d _
      apply mul_le_mul_of_nonneg_left
      · rw [liuMainFullSum_eq_coprime_add_noncoprime]
        exact abs_add_le _ _
      · positivity
    _ = (∑ d ∈ (liuPaperQModulus N ε).divisors.filter
          (fun d => d ≤ liuSourceDEpsilon N ε),
          (3 : ℝ) ^ d.primeFactors.card *
            |liuMainCoprimeSum main N N d (N % d)
              (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))|) +
        ∑ d ∈ (liuPaperQModulus N ε).divisors.filter
          (fun d => d ≤ liuSourceDEpsilon N ε),
          (3 : ℝ) ^ d.primeFactors.card *
            |liuMainNoncoprimeSum main N N d (N % d)
              (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))| := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ (∑ d ∈ (liuPaperQModulus N ε).divisors.filter
          (fun d => d ≤ liuSourceDEpsilon N ε),
          (3 : ℝ) ^ d.primeFactors.card *
            |liuMainCoprimeSum main N N d (N % d)
              (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))|) +
        liuPaperQSourceR1Majorant main N ε :=
      (add_le_add_right) hnoncop _

def LiuPaperQCoprimeRBound
    (main : ℝ → ℝ) (N : ℕ) (ε A C : ℝ) : Prop :=
  liuPaperQSourceCoprimeDistributionMajorant main N ε ≤
    C * N / Real.log N ^ A

theorem liuPaperQSourceFullDistributionMajorant_liuLogarithmicIntegral_le
    (κ : ℝ) (N : ℕ) (ε A Cpan : ℝ) (hN : 8 ≤ N) (hε : 0 ≤ ε)
    (hpan : LiuPaperQCoprimeRBound
      (liuLogarithmicIntegral κ) N ε A Cpan) :
    liuPaperQSourceFullDistributionMajorant
        (liuLogarithmicIntegral κ) N ε ≤
      Cpan * N / Real.log N ^ A +
        15 * liuLogarithmicIntegralUpperConstant κ *
          liuSourceR1P₂ReciprocalBound *
          paperQStyleDivisorWeightLogConstant *
          (N : ℝ) ^ (9 / 10 : ℝ) * Real.log N ^ 2 := by
  exact (liuPaperQSourceFullDistributionMajorant_le_coprime_add_r1
    (liuLogarithmicIntegral κ) N ε (by omega) hε).trans
      (add_le_add hpan
        (liuLogarithmicIntegral_liuPaperQSourceR1Majorant_le_log_square
          κ N ε hN hε))

end MathlibNt.SieveTheory.LiuWeight
