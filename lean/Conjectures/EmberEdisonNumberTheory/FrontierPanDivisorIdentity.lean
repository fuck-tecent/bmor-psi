import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierPanDivisorIdentity.Goldbach.SingleNPan

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierPanDivisorIdentity :
    (∀ K N : ℕ,
      let Λ := ArithmeticFunction.vonMangoldt
      let μ := ArithmeticFunction.moebius
      (∑ m ∈ Finset.Icc 1 (N - 1), Λ m * Λ (N - m)) =
        (-(∑ d ∈ Finset.Icc 1 (N - 1), (μ d : ℝ) * Real.log d *
          ∑ k ∈ Finset.Ioc K ((N - 1) / d), Λ (N - d * k))) -
        (∑ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 ((N - 1) / k),
          (μ j : ℝ) * Real.log j * Λ (N - k * j))) := by
  exact Goldbach.SingleN.rN_eq_panS_sub_panT
