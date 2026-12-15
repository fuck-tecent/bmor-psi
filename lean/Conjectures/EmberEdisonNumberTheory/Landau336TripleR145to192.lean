import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR145to192.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR145to192.Rows161
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR145to192.Rows177

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau336TripleR145to192 : ((Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 144 16 = 15722229991) ∧
  (Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 160 16 = 17745028309) ∧
  (Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 176 16 = 19714428275)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau336TripleR145to192.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau336TripleR145to192.Rows161.replay, Conjectures.EmberEdisonNumberTheory.Landau336TripleR145to192.Rows177.replay⟩
