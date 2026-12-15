import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau368TailR33to64.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau368TailR33to64.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau368TailR33to64.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau368TailR33to64.Rows57

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau368TailR33to64 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 368 1200) 160 32 8 = 35783357626) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 368 1200) 160 40 8 = 32138022265) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 368 1200) 160 48 8 = 28514851305) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 368 1200) 160 56 8 = 24836091978)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau368TailR33to64.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau368TailR33to64.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau368TailR33to64.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau368TailR33to64.Rows57.replay⟩
