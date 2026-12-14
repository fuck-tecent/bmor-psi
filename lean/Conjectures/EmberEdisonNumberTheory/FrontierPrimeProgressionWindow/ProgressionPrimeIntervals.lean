import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source ProgressionPrimeIntervals (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace GoldbachBridge.RoughReflection

open Finset Filter ArithmeticFunction
open scoped Topology

noncomputable def progressionTheta (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p => p ≡ a [MOD q]), Real.log p

def cumsum (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, f i

noncomputable def progressionPsi (q a : ℕ) (x : ℝ) : ℝ :=
  cumsum (fun n => if n ≡ a [MOD q] then vonMangoldt n else 0) (⌊x⌋₊+1)

theorem progression_prime_power_error (q a : ℕ) (x : ℝ) :
    0 ≤ progressionPsi q a x - progressionTheta q a x ∧
      progressionPsi q a x - progressionTheta q a x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have term (n : ℕ) :
      let e := (if n ≡ a [MOD q] then vonMangoldt n else 0) -
        (if n.Prime then (if n ≡ a [MOD q] then Real.log n else 0) else 0)
      0 ≤ e ∧ e ≤ vonMangoldt n - (if n.Prime then Real.log n else 0) := by
    by_cases hc : n ≡ a [MOD q] <;> by_cases hp : n.Prime <;>
      simp [hc, hp, vonMangoldt_apply_prime, vonMangoldt_nonneg]
  simp only [progressionPsi, cumsum, Nat.range_succ_eq_Icc_zero, progressionTheta,
    Nat.primesLE_eq_filter_Icc_zero, Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
    sum_filter, ← sum_sub_distrib]
  exact ⟨sum_nonneg (fun n _ => (term n).1), sum_le_sum (fun n _ => (term n).2)⟩

end GoldbachBridge.RoughReflection
