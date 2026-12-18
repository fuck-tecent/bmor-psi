import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50.Rows13
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50.Rows21
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50.Rows29
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50.Rows37
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50.Rows45

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50 : ((Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 12 8 = 2292841723) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 20 8 = 4598092307) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 28 8 = 7357960278) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 36 8 = 10405682290) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 44 6 = 9908215242)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50.Rows13.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50.Rows21.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50.Rows29.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50.Rows37.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50.Rows45.replay⟩
