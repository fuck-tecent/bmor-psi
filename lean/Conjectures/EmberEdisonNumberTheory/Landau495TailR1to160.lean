import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows57
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows153

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 0 8 = 71339883465) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 8 8 = 64610082075) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 16 8 = 58051188247) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 24 8 = 51135511274) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 32 8 = 44747220089) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 40 8 = 37934235600) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 48 8 = 31208165575) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 56 8 = 24346491779) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 64 8 = 17506233604) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 72 8 = 10418053607) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 80 8 = 3199618990) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 88 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 96 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 104 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 112 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 120 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 128 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 136 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 144 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 495 1200) 160 152 8 = 0)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows9.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows25.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows57.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows129.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows137.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau495TailR1to160.Rows153.replay⟩
