import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR5to8.Rows5
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR5to8.Rows7

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau676TripleR5to8 : ((Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 4 2 = 64601678) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 6 2 = 123042074)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau676TripleR5to8.Rows5.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR5to8.Rows7.replay⟩
