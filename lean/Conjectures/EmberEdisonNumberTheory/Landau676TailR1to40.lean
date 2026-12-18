import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau676TailR1to40.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau676TailR1to40.Rows11
import Conjectures.EmberEdisonNumberTheory.Landau676TailR1to40.Rows21
import Conjectures.EmberEdisonNumberTheory.Landau676TailR1to40.Rows31

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau676TailR1to40 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 0 10 = 119967572513) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 10 10 = 102218740343) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 20 10 = 84211534110) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 30 10 = 65616412244)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau676TailR1to40.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau676TailR1to40.Rows11.replay, Conjectures.EmberEdisonNumberTheory.Landau676TailR1to40.Rows21.replay, Conjectures.EmberEdisonNumberTheory.Landau676TailR1to40.Rows31.replay⟩
