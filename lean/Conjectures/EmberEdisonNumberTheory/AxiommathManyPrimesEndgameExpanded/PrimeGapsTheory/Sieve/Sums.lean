import Mathlib.Algebra.Order.Star.Real
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment.PrimeGapsTheory.Sieve.PermissibleSupport.FunctionW

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Sieve.Sums (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

open Finset

namespace PrimeGaps

def weight {k : ℕ} (h : Fin k → ℕ) (l : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  (∑ d ∈ Fintype.piFinset fun i ↦ (n + h i).divisors, l d) ^ 2

noncomputable def S₁ {k : ℕ} (h : Fin k → ℕ) (l : (Fin k → ℕ) → ℝ) (N : ℕ) (w₀ : ZMod (PrimeGaps.sieveModulus N)) : ℝ :=
  ∑ n ∈ Ioc N (2 * N) with (n : ℕ) = w₀, weight h l n

noncomputable def S₂ {k : ℕ} (h : Fin k → ℕ) (l : (Fin k → ℕ) → ℝ) (N : ℕ) (w₀ : ZMod (PrimeGaps.sieveModulus N)) : ℝ :=
  ∑ n ∈ Ioc N (2 * N) with (n : ℕ) = w₀, #{i | (n + h i).Prime} * weight h l n

noncomputable def S₂m {k : ℕ} (h : Fin k → ℕ) (l : (Fin k → ℕ) → ℝ)
    (N : ℕ) (w₀ : ZMod (PrimeGaps.sieveModulus N)) (m : Fin k) : ℝ :=
  ∑ n ∈ Ioc N (2 * N) with (n : ℕ) = w₀, (if (n + h m).Prime then 1 else 0) * weight h l n

variable {k : ℕ} {h : Fin k → ℕ} {l : (Fin k → ℕ) → ℝ} {n N : ℕ} {w₀ : ZMod (PrimeGaps.sieveModulus N)}

lemma w_nonneg : 0 ≤ weight h l n := sq_nonneg _

theorem sum_S₂m_eq_S₂ : ∑ m, S₂m h l N w₀ m = S₂ h l N w₀ := by
  simp_rw +singlePass [S₂, S₂m, sum_comm]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [card_eq_sum_ones, sum_filter, Nat.cast_sum, sum_mul]
  norm_cast

end PrimeGaps
