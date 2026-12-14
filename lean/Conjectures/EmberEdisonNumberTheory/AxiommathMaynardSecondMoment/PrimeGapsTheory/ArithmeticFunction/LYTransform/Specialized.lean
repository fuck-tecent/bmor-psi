import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment.PrimeGapsTheory.Analysis.Simplex
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardTransforms.PrimeGapsTheory.ArithmeticFunction.LYTransform.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.ArithmeticFunction.LYTransform.Specialized (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

open Nat ArithmeticFunction Moebius Finset

namespace PrimeGaps

noncomputable def y₀ {k : ℕ} (R : ℝ) (W : ℕ) (F : (EuclideanSpace ℝ (Fin k)) → ℝ) : (Fin k → ℕ) →₀ ℝ :=
  .indicator (permissibleSupport k ⌊R⌋₊ W) fun r _ ↦
    F <| WithLp.toLp 2 fun i ↦ Real.log (r i) / Real.log R

noncomputable def l₀ {k : ℕ} (R : ℝ) (W : ℕ) (F : (EuclideanSpace ℝ (Fin k)) → ℝ) :
    (Fin k → ℕ) →₀ ℝ := yToL <| y₀ R W F

variable {k : ℕ} {R : ℝ} {W : ℕ} {F : (EuclideanSpace ℝ (Fin k)) → ℝ} {d r : Fin k → ℕ}

theorem y₀_apply : y₀ R W F r = if r ∈ permissibleSupport k ⌊R⌋₊ W then
    F <| WithLp.toLp 2 fun i ↦ Real.log (r i) / Real.log R else 0 := by
  rw [y₀, Finsupp.indicator_apply, dite_eq_ite]

theorem hasPermissibleSupport_y₀ : (y₀ R W F).HasPermissibleSupport ⌊R⌋₊ W :=
  Finsupp.support_indicator_subset ..

theorem hasPermissibleSupport_l₀ : (l₀ R W F).HasPermissibleSupport ⌊R⌋₊ W :=
  hasPermissibleSupport_y₀.yToL

theorem l₀_apply : l₀ R W F d = (∏ i, μ (d i) * d i) *
    ∑ r ∈ permissibleSupport k ⌊R⌋₊ W with ∀ i, d i ∣ r i, 1 / (∏ i, Nat.totient (r i)) *
      F (WithLp.toLp 2 fun i ↦ Real.log (r i) / Real.log R) := by
  rw [l₀, yToL_apply hasPermissibleSupport_y₀]
  refine congrArg₂ _ rfl ?_
  rw [Finsupp.sum_of_support_subset _ hasPermissibleSupport_y₀ _ (by simp)]
  simp +contextual [y₀_apply, sum_filter, div_eq_mul_inv, mul_comm]

end PrimeGaps
