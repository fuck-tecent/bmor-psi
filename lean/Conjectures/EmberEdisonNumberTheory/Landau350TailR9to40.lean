import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau350TailR9to40.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau350TailR9to40.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau350TailR9to40.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau350TailR9to40.Rows33

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau350TailR9to40 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 8 8 = 44084576954) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 16 8 = 40855028783) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 24 8 = 37576556119) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 32 8 = 34353751054)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau350TailR9to40.Rows9.replay, Conjectures.EmberEdisonNumberTheory.Landau350TailR9to40.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau350TailR9to40.Rows25.replay, Conjectures.EmberEdisonNumberTheory.Landau350TailR9to40.Rows33.replay⟩
