import Mathlib
import Main
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierPanDivisorIdentity
import Conjectures.EmberEdisonNumberTheory.FrontierPanSingleTargetBound.Goldbach.SingleNPanGRH

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierPanSingleTargetBound :
    (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (N : ℕ), 2 ≤ N →
      let K := ⌊(N : ℝ) ^ (1 / 2 + δ)⌋₊
      let M := -∑ d ∈ Finset.Icc 1 (N - 1), if N.Coprime d then
        (ArithmeticFunction.moebius d : ℝ) * Real.log d *
          (((N - d * (K + 1) : ℕ) : ℝ) / d.totient) else 0
      let T := ∑ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 ((N - 1) / k),
        (ArithmeticFunction.moebius j : ℝ) * Real.log j * ArithmeticFunction.vonMangoldt (N - k * j)
      |(∑ m ∈ Finset.Icc 1 (N - 1), ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m)) -
        (M - T)| ≤ C * (N : ℝ) ^ (1 - δ) * Real.log N ^ 3) := by
  exact Goldbach.SingleN.propA_decomposition LFunction_eq_zero_re
