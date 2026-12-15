import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows57
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows153

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 0 8 = 73608297668) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 8 8 = 66565138508) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 16 8 = 59421257833) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 24 8 = 52460101016) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 32 8 = 45346856437) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 40 8 = 38385893017) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 48 8 = 31258402361) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 56 8 = 24095786975) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 64 8 = 16677334186) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 72 8 = 9187675369) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 80 8 = 1875208671) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 88 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 96 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 104 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 112 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 120 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 128 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 136 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 144 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 508 1200) 160 152 8 = 0)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows9.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows25.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows57.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows129.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows137.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau508TailR1to160.Rows153.replay⟩
