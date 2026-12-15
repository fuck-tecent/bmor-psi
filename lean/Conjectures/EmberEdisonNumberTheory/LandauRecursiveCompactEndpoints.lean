import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSortedEndpointSweep.SortedEndpoints
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints : (∃ dedup : ℕ → List ℕ → List ℕ,
  (∀ prev, dedup prev [] = []) ∧
  (∀ prev x xs, dedup prev (x :: xs) =
    if x = prev then dedup prev xs else x :: dedup x xs) ∧
  (∀ (xs : List Landau.WeightedInterval) (den prev : ℕ) (ends : List ℕ),
    Landau.weightedSegmentsLower xs den prev (dedup prev ends) =
      Landau.weightedSegmentsLower xs den prev ends)) := by
  refine ⟨Landau.dedupFrom, ?_, ?_, ?_⟩
  · intro prev
    simp only [Landau.dedupFrom]
  · intro prev x xs
    simp only [Landau.dedupFrom]
  · intro xs den prev ends
    exact Landau.weightedSegmentsLower_dedupFrom xs den ends prev
