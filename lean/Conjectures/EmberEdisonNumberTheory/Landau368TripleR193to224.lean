import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau368TripleR193to224.Rows193
import Conjectures.EmberEdisonNumberTheory.Landau368TripleR193to224.Rows209

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau368TripleR193to224 : ((Landau.weightedTripleChunkShared 1200 300 368 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 368 - 3) (72 * 1200 * 300)) 192 16 = 25519660912) ∧
  (Landau.weightedTripleChunkShared 1200 300 368 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 368 - 3) (72 * 1200 * 300)) 208 16 = 27613029185)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau368TripleR193to224.Rows193.replay, Conjectures.EmberEdisonNumberTheory.Landau368TripleR193to224.Rows209.replay⟩
