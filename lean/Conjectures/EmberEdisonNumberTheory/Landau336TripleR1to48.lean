import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR1to48.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR1to48.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR1to48.Rows33

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau336TripleR1to48 : ((Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 0 16 = 132323696) ∧
  (Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 16 16 = 845925890) ∧
  (Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 32 16 = 2046497805)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau336TripleR1to48.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau336TripleR1to48.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau336TripleR1to48.Rows33.replay⟩
