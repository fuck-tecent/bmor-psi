import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR206to232.Rows206
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR206to232.Rows213
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR206to232.Rows220
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR206to232.Rows227

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau676TripleR206to232 : ((Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 205 7 = 58576911270) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 212 7 = 60266860886) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 219 7 = 61847422315) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 226 6 = 54196601136)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau676TripleR206to232.Rows206.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR206to232.Rows213.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR206to232.Rows220.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR206to232.Rows227.replay⟩
