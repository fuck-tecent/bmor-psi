import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauDyadicPointwiseExponent.Powers

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/LargestPrimeFactorExponent.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauDyadicPointwiseExponent : (∀ x n : ℝ, (2 : ℝ) ^ (13230 : ℕ) < x → 0 ≤ n → n ≤ 2 * x →
      n ^ (1323 / 1000 : ℝ) < x ^ (13231 / 10000 : ℝ)) := by
  intro x n
  exact @Landau.pointwise_of_dyadic_exponents 13230 x n (by norm_num)
