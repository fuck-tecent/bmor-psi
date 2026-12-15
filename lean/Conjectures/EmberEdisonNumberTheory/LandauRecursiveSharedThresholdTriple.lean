import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple : (∀ n b i den width start count : ℕ,
    Landau.weightedTripleChunk n b i den width start count =
      ((List.range count).map
        (fun j => Landau.weightedTripleRowTermFast n b i den width (start + j + 1))).sum) := by
  intro n b i den width start count
  rw [← Landau.weightedTripleChunkShared_eq n b i den width start count,
    Landau.weightedTripleChunkShared_eq_fast]
  rfl
