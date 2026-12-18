import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150.Rows120
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150.Rows127
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150.Rows134
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150.Rows141
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150.Rows148

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150 : ((Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 119 7 = 39440196920) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 126 7 = 41796331936) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 133 7 = 43903022139) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 140 7 = 45765359200) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 147 3 = 20124099979)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150.Rows120.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150.Rows127.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150.Rows134.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150.Rows141.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150.Rows148.replay⟩
