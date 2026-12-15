import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau700TripleR265to282.Rows265
import Conjectures.EmberEdisonNumberTheory.Landau700TripleR265to282.Rows271
import Conjectures.EmberEdisonNumberTheory.Landau700TripleR265to282.Rows277

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau700TripleR265to282 : ((Landau.weightedTripleChunkShared 1200 300 700 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 700 - 3) (72 * 1200 * 300)) 264 6 = 67589761088) ∧
  (Landau.weightedTripleChunkShared 1200 300 700 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 700 - 3) (72 * 1200 * 300)) 270 6 = 67599027996) ∧
  (Landau.weightedTripleChunkShared 1200 300 700 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 700 - 3) (72 * 1200 * 300)) 276 6 = 67649860439)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau700TripleR265to282.Rows265.replay, Conjectures.EmberEdisonNumberTheory.Landau700TripleR265to282.Rows271.replay, Conjectures.EmberEdisonNumberTheory.Landau700TripleR265to282.Rows277.replay⟩
