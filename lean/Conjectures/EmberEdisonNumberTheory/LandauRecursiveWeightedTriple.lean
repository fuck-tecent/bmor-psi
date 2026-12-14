import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveWeightedTriple.WeightedThirdPrimeGrid

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveWeightedTriple : (∀ (n b i den width alpha : ℕ) (B : ℕ → ℝ),
      (∀ j, j < b - 1 → (Landau.weightedRowBoxSum n b i den (j + 1) : ℝ) /
        (Landau.scale : ℝ) ≤ B j) →
      let bound := ((width : ℝ) / (Landau.scale : ℝ)) ^ 2 *
        ∑ j ∈ Finset.range (b - 1), B j
      (Landau.weightedTripleLower n b i den width : ℝ) / (Landau.scale : ℝ) ≤ bound ∧
      (Landau.mulDown alpha (Landau.weightedTripleLower n b i den width) : ℝ) /
        (Landau.scale : ℝ) ≤ ((alpha : ℝ) / (Landau.scale : ℝ)) * bound) := by
  intro n b i den width alpha B hrow
  exact ⟨Landau.Port.weightedTripleLower_le_grid n b i den width B hrow,
    Landau.Port.a3Lower_le_grid n b i den width alpha B hrow⟩
