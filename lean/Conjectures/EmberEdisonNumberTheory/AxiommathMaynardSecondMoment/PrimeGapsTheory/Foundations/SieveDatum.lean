import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment.PrimeGapsTheory.Sieve.PermissibleSupport.FunctionW
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment.PrimeGapsTheory.Sieve.SieveTruncation

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Foundations.SieveDatum (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

section

open scoped ArithmeticFunction.Moebius BigOperators PrimeGaps
open ArithmeticFunction

private theorem isLittleO_log_pow_rpow_atTop (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (fun x : ℝ ↦ (Real.log x) ^ n) =o[Filter.atTop] (fun x : ℝ ↦ x ^ s) := by
  simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (n : ℝ) hs

namespace Real

theorem eventually_log_pow_le_const_mul (n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ n ≤ κ * x := by
  filter_upwards [(isLittleO_log_pow_rpow_atTop n one_pos).def hκ,
    Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx
  exact le_trans (le_abs_self _) hx

theorem eventually_log_pow_le_rpow (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ n ≤ x ^ s := by
  filter_upwards [(isLittleO_log_pow_rpow_atTop n hs).def one_pos,
    Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) s), one_mul] at hx
  exact le_trans (le_abs_self _) hx

end Real

namespace PrimeGaps

noncomputable def intervalPrimeSum (f : ℕ → ℝ) (w z : ℝ) : ℝ :=
  ∑ p ∈ {p ∈ Finset.range (⌊z⌋₊ + 1) |
      Nat.Prime p ∧ (w : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ z},
    f p * Real.log p / p

noncomputable def Δ (f : ℕ → ℝ) (w z : ℝ) : ℝ := intervalPrimeSum f w z - Real.log (z / w)

structure IsGammaDensity (γ : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ γ n
  one : γ 1 = 1
  mul : ∀ m n, Nat.Coprime m n → γ (m * n) = γ m * γ n
  lt_prime : ∀ p, Nat.Prime p → γ p < (p : ℝ)

structure SieveDatum where

  γ : ℕ → ℝ

  A₁ : ℝ

  V : ℕ

  A₃ : ℝ
  γ_nonneg : ∀ n : ℕ, 0 ≤ γ n
  γ_one : γ 1 = 1
  γ_mul : ∀ m n : ℕ, Nat.Coprime m n → γ (m * n) = γ m * γ n
  γ_lt : ∀ p : ℕ, p.Prime → γ p < p
  A₁_pos : 0 < A₁
  A₁_lt_one : A₁ < 1
  γ_density : ∀ p : ℕ, p.Prime → γ p / p ≤ 1 - A₁
  V_pos : 0 < V
  V_squarefree : Squarefree V
  A₃_nonneg : 0 ≤ A₃
  γ_zero_of_dvd : ∀ p : ℕ, p.Prime → p ∣ V → γ p = 0
  γ_approx : ∀ p : ℕ, p.Prime → ¬ p ∣ V → |γ p - 1| ≤ A₃ / p

  A₂ : ℝ

  L : ℝ
  A₂_pos : 0 < A₂
  L_nonneg : 0 ≤ L
  mertens_bound : ∀ w z : ℝ, 2 ≤ w → w ≤ z → -L ≤ Δ γ w z ∧ Δ γ w z ≤ A₂

end PrimeGaps

namespace PrimeGaps.SieveDatum

variable (S : SieveDatum)

noncomputable def gStar (n : ℕ) : ℝ := n.factorization.prod (fun p k ↦ (S.γ p / (p - S.γ p)) ^ k)

theorem gStar_prime (p : ℕ) (hp : p.Prime) : S.gStar p = S.γ p / (p - S.γ p) := by
  unfold gStar
  rw [Nat.Prime.factorization hp, Finsupp.prod_single_index (by simp)]
  simp

theorem gStar_mul (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    S.gStar (m * n) = S.gStar m * S.gStar n := by
  unfold gStar
  rw [Nat.factorization_mul hm hn,
    Finsupp.prod_add_index' (fun a ↦ by simp) (fun a b₁ b₂ ↦ by rw [pow_add])]

theorem gStar_prime_zero (p : ℕ) (hp : p.Prime) (hpE : p ∣ S.V) : S.gStar p = 0 := by
  rw [S.gStar_prime p hp, S.γ_zero_of_dvd p hp hpE, zero_div]

theorem gStar_squarefree_eq_prod (n : ℕ) (hn : Squarefree n) :
    S.gStar n = ∏ p ∈ n.primeFactors, S.gStar p := by
  rw [Finset.prod_congr rfl fun p hp ↦ S.gStar_prime p (Nat.prime_of_mem_primeFactors hp)]
  unfold gStar
  rw [Nat.prod_primeFactors_prod_factorization (f := fun p ↦ S.γ p / (p - S.γ p))]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  rw [Nat.support_factorization] at hp
  rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp), pow_one]

theorem gStar_prime_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ S.gStar p := by
  rw [S.gStar_prime p hp]
  exact div_nonneg (S.γ_nonneg p) (by linarith [S.γ_lt p hp])

noncomputable def h (d : ℕ) : ℝ := ((μ d : ℤ) : ℝ) ^ 2 * S.gStar d

theorem h_nonneg (d : ℕ) : 0 ≤ S.h d := by
  by_cases hsq : Squarefree d
  · refine mul_nonneg (sq_nonneg _) ?_
    rw [S.gStar_squarefree_eq_prod d hsq]
    exact Finset.prod_nonneg fun p hp ↦ S.gStar_prime_nonneg p (Nat.prime_of_mem_primeFactors hp)
  · simp [h, moebius_eq_zero_of_not_squarefree hsq]

noncomputable def H (z : ℝ) : ℝ :=
  ∑ d ∈ (Finset.range ⌈z⌉₊).filter (fun d : ℕ ↦ 0 < d ∧ (d : ℝ) < z), S.h d

theorem h_eq_zero_of_gcd_gt_one (d : ℕ) (hd : 1 < Nat.gcd d S.V) : S.h d = 0 := by
  obtain ⟨p, hp, hpg⟩ := (Nat.gcd d S.V).exists_prime_and_dvd (Nat.ne_of_gt hd)
  have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_left d S.V)
  have hpE : p ∣ S.V := hpg.trans (Nat.gcd_dvd_right d S.V)
  obtain ⟨k, rfl⟩ := hpd
  by_cases hk : k = 0
  · simp [h, hk]
  · unfold h
    rw [S.gStar_mul p k hp.ne_zero hk, S.gStar_prime_zero p hp hpE, zero_mul, mul_zero]

noncomputable def bDefect (n : ℕ) : ℝ :=
  if Squarefree n ∧ Nat.Coprime n S.V then
    n.primeFactors.prod (fun p ↦ S.gStar p - 1 / (p - 1))
  else 0

theorem bDefect_prime (p : ℕ) (hp : p.Prime) (hpE : ¬ p ∣ S.V) :
    S.bDefect p = S.γ p / (p - S.γ p) - 1 / (p - 1) := by
  unfold bDefect
  rw [if_pos]
  · rw [hp.primeFactors, Finset.prod_singleton, S.gStar_prime p hp]
  · exact ⟨hp.squarefree, (hp.coprime_iff_not_dvd).mpr hpE⟩

theorem bDefect_mul (m n : ℕ) (hmn : Nat.Coprime m n) :
    S.bDefect (m * n) = S.bDefect m * S.bDefect n := by
  unfold bDefect
  by_cases hsf : Squarefree (m * n) ∧ Nat.Coprime (m * n) S.V
  · obtain ⟨hsfmn, hcopmn⟩ := hsf
    have hsfm : Squarefree m := ((Nat.squarefree_mul hmn).mp hsfmn).1
    have hsfn : Squarefree n := ((Nat.squarefree_mul hmn).mp hsfmn).2
    have hcopm : Nat.Coprime m S.V := Nat.Coprime.coprime_dvd_left (Dvd.intro n rfl) hcopmn
    have hcopn : Nat.Coprime n S.V := Nat.Coprime.coprime_dvd_left (Dvd.intro_left m rfl) hcopmn
    rw [if_pos ⟨hsfmn, hcopmn⟩, if_pos ⟨hsfm, hcopm⟩, if_pos ⟨hsfn, hcopn⟩,
      hmn.primeFactors_mul, Finset.prod_union hmn.disjoint_primeFactors]
  · rw [if_neg hsf]
    have : ¬ (Squarefree m ∧ Nat.Coprime m S.V) ∨ ¬ (Squarefree n ∧ Nat.Coprime n S.V) := by
      by_contra! hcon
      exact hsf ⟨(Nat.squarefree_mul hmn).mpr ⟨hcon.1.1, hcon.2.1⟩,
        Nat.Coprime.mul_left hcon.1.2 hcon.2.2⟩
    rcases this with h | h <;> rw [if_neg h] <;> ring

theorem bDefect_eq_zero_of_not_coprime (n : ℕ) (h : ¬ Nat.Coprime n S.V) : S.bDefect n = 0 := by
  unfold bDefect
  exact if_neg fun hx ↦ h hx.2

theorem bDefect_eq_zero_of_not_squarefree (n : ℕ) (h : ¬ Squarefree n) : S.bDefect n = 0 := by
  unfold bDefect
  exact if_neg fun hx ↦ h hx.1

theorem bDefect_prime_eq (p : ℕ) (hp : p.Prime) (hpE : ¬ p ∣ S.V) :
    S.bDefect p = (p * (S.γ p - 1)) / ((p - S.γ p) * (p - 1)) := by
  rw [S.bDefect_prime p hp hpE]
  have hγlt : S.γ p < p := S.γ_lt p hp
  have h1 : (0 : ℝ) < (p : ℝ) - S.γ p := by linarith
  have h2 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  field_simp
  ring

theorem toIsGammaDensity (S : SieveDatum) : IsGammaDensity S.γ :=
  ⟨S.γ_nonneg, S.γ_one, S.γ_mul, S.γ_lt⟩

end PrimeGaps.SieveDatum

end
