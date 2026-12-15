import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR97to144.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR97to144.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR97to144.Rows129

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau336TripleR97to144 : ((Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 96 16 = 9425833787) ∧
  (Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 112 16 = 11569201867) ∧
  (Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 128 16 = 13658641465)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau336TripleR97to144.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau336TripleR97to144.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau336TripleR97to144.Rows129.replay⟩
