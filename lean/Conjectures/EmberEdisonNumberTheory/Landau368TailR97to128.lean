import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau368TailR97to128.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau368TailR97to128.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau368TailR97to128.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau368TailR97to128.Rows121

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau368TailR97to128 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 368 1200) 160 96 8 = 6182426603) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 368 1200) 160 104 8 = 2264984602) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 368 1200) 160 112 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 368 1200) 160 120 8 = 0)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau368TailR97to128.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau368TailR97to128.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau368TailR97to128.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau368TailR97to128.Rows121.replay⟩
