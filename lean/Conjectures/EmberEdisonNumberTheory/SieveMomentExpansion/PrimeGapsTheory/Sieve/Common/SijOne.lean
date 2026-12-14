import Mathlib.Analysis.RCLike.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Axiom Math. All rights reserved.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Sieve.Common.SijOne (cached v4.36.0 migration).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

namespace PrimeGaps

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem mul_tsum_mobiusSq_weight_mul_self {k : ℕ} (c : ℝ) (w : ℕ → ℝ) (y : (Fin k → ℕ) → ℝ)
    (P : (Fin k → ℕ) → Prop) [DecidablePred P]
    (hy : ∀ u : Fin k → ℕ, (∀ i, Squarefree (u i)) ∨ y u = 0) :
    c * (∑' u : Fin k → ℕ, if P u then
            (∏ i, (μ (u i) : ℝ) ^ 2 / w (u i)) * y u * y u
          else 0)
      =
    c * (∑' u : Fin k → ℕ, if P u then y u ^ 2 / (∏ i, w (u i)) else 0) := by
  congr 1
  refine tsum_congr fun u ↦ ?_
  by_cases h : P u
  · rw [if_pos h, if_pos h]
    rcases hy u with hsq | hzero
    · rw [Finset.prod_div_distrib, Finset.prod_eq_one fun i _ ↦ by
        exact_mod_cast moebius_sq_eq_one_of_squarefree (hsq i)]
      ring
    · rw [hzero]; ring
  · simp [h]

end PrimeGaps
