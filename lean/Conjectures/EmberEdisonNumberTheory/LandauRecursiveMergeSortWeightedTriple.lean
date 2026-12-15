import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveMergeSortWeightedTriple.MergeSortWeightedTriple

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveMergeSortWeightedTriple : (∀ (xs : List Landau.WeightedInterval),
  Landau.sortNats (xs.flatMap fun x => [x.lo, x.hi]) =
    List.mergeSort (xs.flatMap fun x => [x.lo, x.hi]) (fun a b => decide (a ≤ b))) := by
  intro xs
  exact Landau.sortNats_eq_mergeSort _
