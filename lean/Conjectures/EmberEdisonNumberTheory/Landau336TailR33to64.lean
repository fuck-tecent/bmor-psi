import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau336TailR33to64.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau336TailR33to64.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau336TailR33to64.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau336TailR33to64.Rows57

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau336TailR33to64 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 336 1200) 160 32 8 = 33204224068) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 336 1200) 160 40 8 = 30192755788) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 336 1200) 160 48 8 = 27174871473) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 336 1200) 160 56 8 = 24154098697)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau336TailR33to64.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau336TailR33to64.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau336TailR33to64.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau336TailR33to64.Rows57.replay⟩
