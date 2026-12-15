import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell350Tail00.Replay

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell350Tail00 : (Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 0 8 = 47360689173) := by
  exact Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 0 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell350Tail00.replay
