import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail : (∀ (ab : Landau.RecursiveAlphaBounds) (steps start left right : ℕ),
      Landau.recursiveTailChunk ab steps start (left + right) =
        Landau.recursiveTailChunk ab steps start left +
          Landau.recursiveTailChunk ab steps (start + left) right) := by
  intro ab steps start left right
  simpa only [Landau.recursiveTailChunkFast_eq] using
    Landau.recursiveTailChunkFast_add ab steps start left right
