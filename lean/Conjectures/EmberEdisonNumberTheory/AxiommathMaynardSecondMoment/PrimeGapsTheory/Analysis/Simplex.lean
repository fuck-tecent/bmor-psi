import Mathlib.Analysis.InnerProductSpace.PiL2

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Analysis.Simplex (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

open EuclideanSpace Finset Metric

namespace EuclideanSpace

def scaledStdSimplex (k : ℕ) (s : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ s}

theorem mem_scaledStdSimplex_iff {k : ℕ} {s : ℝ} {x : (EuclideanSpace ℝ (Fin k))} :
    x ∈ (EuclideanSpace.scaledStdSimplex k s) ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ s := Set.mem_ofPred

theorem scaledStdSimplex_subset_closedBall {k : ℕ} {s : ℝ} :
    (EuclideanSpace.scaledStdSimplex k s) ⊆ closedBall 0 s := fun x hx ↦ by
  simp_rw [mem_closedBall_zero_iff, norm_eq, Real.norm_eq_abs, abs_of_nonneg (hx.1 _)]
  grw [sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hx.1 i]
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (sum_nonneg fun i _ ↦ hx.1 i)] using hx.2

theorem isClosed_scaledStdSimplex {k : ℕ} {s : ℝ} : IsClosed ((EuclideanSpace.scaledStdSimplex k s)) := by
  rw [scaledStdSimplex, Set.ofPred_and, Set.ofPred_forall]
  refine .inter (isClosed_iInter fun _ ↦ isClosed_le ?_ ?_) <| isClosed_le ?_ ?_ <;> fun_prop

theorem isCompact_scaledStdSimplex {k : ℕ} {s : ℝ} : IsCompact ((EuclideanSpace.scaledStdSimplex k s)) :=
  isCompact_of_isClosed_isBounded isClosed_scaledStdSimplex <|
    isBounded_closedBall.subset scaledStdSimplex_subset_closedBall

end EuclideanSpace
