import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau350TailR41to72.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau350TailR41to72.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau350TailR41to72.Rows57
import Conjectures.EmberEdisonNumberTheory.Landau350TailR41to72.Rows65

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau350TailR41to72 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 40 8 = 31085610831) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 48 8 = 27768846414) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 56 8 = 24520466192) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 64 8 = 21188412514)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau350TailR41to72.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau350TailR41to72.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau350TailR41to72.Rows57.replay, Conjectures.EmberEdisonNumberTheory.Landau350TailR41to72.Rows65.replay⟩
