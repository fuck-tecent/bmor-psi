import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau766TailR1to32.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau766TailR1to32.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau766TailR1to32.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau766TailR1to32.Rows25

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau766TailR1to32 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 766 1200) 160 0 8 = 105806230524) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 766 1200) 160 8 8 = 91536047069) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 766 1200) 160 16 8 = 76875299247) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 766 1200) 160 24 8 = 62145685256)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau766TailR1to32.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau766TailR1to32.Rows9.replay, Conjectures.EmberEdisonNumberTheory.Landau766TailR1to32.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau766TailR1to32.Rows25.replay⟩
