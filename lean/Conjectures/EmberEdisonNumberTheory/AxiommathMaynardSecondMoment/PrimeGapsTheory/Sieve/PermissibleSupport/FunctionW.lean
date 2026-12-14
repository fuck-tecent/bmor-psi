import Mathlib.NumberTheory.Chebyshev
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment.PrimeGapsTheory.Sieve.PermissibleSupport.FunctionD0

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Sieve.PermissibleSupport.FunctionW (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

namespace PrimeGaps

variable {N : ℕ}

open Real Chebyshev Finset

noncomputable abbrev sieveModulus (N : ℕ) : ℕ := primorial ⌊D₀ N⌋₊

lemma W_def : sieveModulus = primorial ∘ Nat.floor ∘ D₀ ∘ Nat.cast := rfl

lemma W_eq_primorial_D₀ : sieveModulus N = primorial ⌊D₀ N⌋₊ := rfl

lemma W_eq_prod_primes_le : sieveModulus N = ∏ p ∈ range (⌊D₀ N⌋₊ + 1) with p.Prime, p := rfl

lemma W_eq_prod_Icc_two_D₀ : sieveModulus N = ∏ p ∈ Finset.Icc 2 ⌊D₀ N⌋₊ with p.Prime, p := by
  rw [W_eq_prod_primes_le]
  congr 1
  ext p
  simp only [mem_filter, mem_range, Order.lt_add_one_iff, mem_Icc, and_congr_left_iff, iff_and_self]
  exact fun hp _ ↦ hp.two_le

lemma W_zero : sieveModulus 0 = 1 := by simp [W_eq_prod_primes_le, Nat.not_prime_zero, D₀]

lemma W_pos : 0 < sieveModulus N := primorial_pos ⌊D₀ N⌋₊

lemma W_ne_zero : sieveModulus N ≠ 0 := Nat.pos_iff_ne_zero.mp W_pos

lemma one_le_totient_W : (1 : ℝ) ≤ ((sieveModulus N).totient : ℝ) := mod_cast Nat.totient_pos.mpr W_pos

lemma totient_W_pos : (0 : ℝ) < ((sieveModulus N).totient : ℝ) := zero_lt_one.trans_le one_le_totient_W

end PrimeGaps

section
open PrimeGaps
variable {N : ℕ}

lemma Nat.Prime.dvd_W_iff_le_D₀ {p : ℕ} (hp : p.Prime) : p ∣ sieveModulus N ↔ p ≤ D₀ N := by
  rw [W_eq_primorial_D₀, hp.dvd_primorial_iff]
  exact Nat.le_floor_iff' hp.ne_zero

end

namespace PrimeGaps

open Real Chebyshev Finset

variable {N : ℕ}

lemma real_log_W_eq_theta_D₀ : Real.log (sieveModulus N) = θ (D₀ N) := by
  rw [theta_eq_log_primorial, W_eq_primorial_D₀]

lemma W_squarefree : Squarefree (sieveModulus N) := squarefree_primorial ⌊D₀ N⌋₊

private lemma log_four_le_two : log 4 ≤ 2 := by
  have h4 : (4 : ℝ) = 2 * 2 := by norm_num
  rw [log_le_iff_le_exp (by positivity), h4]
  exact two_mul_le_exp (x := 2)

theorem lem_W_size : ∀ᶠ N in Filter.atTop, (sieveModulus N : ℝ) ≤ (log (log N)) ^ 2 := by

  filter_upwards [Filter.eventually_ge_atTop ⌈rexp (rexp 1)⌉₊] with N hN
  rw [Nat.ceil_le] at hN
  have hlog : rexp 1 ≤ log (N : ℝ) := by
    simpa only [log_exp] using log_le_log (exp_pos (rexp 1)) hN
  have ht1 : (1 : ℝ) ≤ log (log N) := by
    simpa only [log_exp] using log_le_log (exp_pos 1) hlog
  have htpos : 0 < log (log (N : ℝ)) := zero_lt_one.trans_le ht1
  have hD₀ : (0 : ℝ) ≤ D₀ N := log_nonneg ht1
  have hbase : (1 : ℝ) ≤ 4 := by norm_num
  calc
    (sieveModulus N : ℝ) ≤ (4 : ℝ) ^ ⌊D₀ N⌋₊ := by
      rw [W_eq_primorial_D₀]
      exact_mod_cast primorial_le_four_pow ⌊D₀ N⌋₊
    _ = (4 : ℝ) ^ (⌊D₀ N⌋₊ : ℝ) := (rpow_natCast _ _).symm
    _ ≤ (4 : ℝ) ^ D₀ N := rpow_le_rpow_of_exponent_le hbase (Nat.floor_le hD₀)
    _ = rexp (log 4 * D₀ N) := rpow_def_of_pos (by norm_num) _
    _ ≤ rexp (2 * D₀ N) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right log_four_le_two hD₀)
    _ = (log (log N)) ^ 2 := by
      rw [two_mul, exp_add, show D₀ (N : ℝ) = log (log (log N)) from rfl,
        exp_log htpos, sq]

end PrimeGaps
