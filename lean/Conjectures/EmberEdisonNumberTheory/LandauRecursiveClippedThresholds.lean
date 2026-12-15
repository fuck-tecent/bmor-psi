import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveClippedThresholds.ClippedThresholds

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveClippedThresholds : (∃ evaluator : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
  ∀ n b i den width start len,
    evaluator n b i den width start len =
      Landau.weightedTripleChunk n b i den width start len) := by
  exact ⟨Landau.weightedTripleChunkPruned,
    Landau.weightedTripleChunkPruned_eq⟩
