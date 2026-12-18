import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84.Rows51
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84.Rows59
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84.Rows67
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84.Rows75
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84.Rows83

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84 : ((Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 50 8 = 16086657746) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 58 8 = 19396421775) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 66 8 = 22686332897) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 74 8 = 25976009079) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 82 2 = 7016685243)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84.Rows51.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84.Rows59.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84.Rows67.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84.Rows75.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84.Rows83.replay⟩
