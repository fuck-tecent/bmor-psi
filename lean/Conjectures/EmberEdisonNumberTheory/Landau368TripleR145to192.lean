import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau368TripleR145to192.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau368TripleR145to192.Rows161
import Conjectures.EmberEdisonNumberTheory.Landau368TripleR145to192.Rows177

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau368TripleR145to192 : ((Landau.weightedTripleChunkShared 1200 300 368 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 368 - 3) (72 * 1200 * 300)) 144 16 = 18733815628) ∧
  (Landau.weightedTripleChunkShared 1200 300 368 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 368 - 3) (72 * 1200 * 300)) 160 16 = 21073584553) ∧
  (Landau.weightedTripleChunkShared 1200 300 368 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 368 - 3) (72 * 1200 * 300)) 176 16 = 23338131005)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau368TripleR145to192.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau368TripleR145to192.Rows161.replay, Conjectures.EmberEdisonNumberTheory.Landau368TripleR145to192.Rows177.replay⟩
