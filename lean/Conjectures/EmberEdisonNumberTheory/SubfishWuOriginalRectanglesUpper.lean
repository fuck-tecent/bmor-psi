import Mathlib
import Main
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart070
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart074
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart078
import Conjectures.EmberEdisonNumberTheory.SubfishWuOriginalRectanglesUpper.WuOriginalBounds

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/subfish-zhou/goldbach-lean/blob/591d56c105533ea4416870944e63dbdb6edc124e/research/wu2008/src/ActualLogGainFinal.lean#L47
-/

theorem Conjectures.EmberEdisonNumberTheory.SubfishWuOriginalRectanglesUpper :
    (∀ (δ : ℝ), 0 < δ → δ ≤ 50 * HighBoxRecovery.highEta →
  ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
    1 + Real.log (N : ℝ) ^ (-4 : ℝ) ≤ Δ → Δ < 1 + 2 * Real.log (N : ℝ) ^ (-4 : ℝ) →
    ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ) ^ (100 / 1327 : ℝ) ≤ V j) →
      HighBoxRecovery.OriginalRectangles N V →
    0 < Wu2008DoubleSieve.boxTheta N ((N : ℝ) ^ (1 / 2 - δ))
          (Wu2008DoubleSieve.convolutionWuWindows N Δ V) ∧
    Wu2008DoubleSieve.wuBoxPhi N δ (Wu2008DoubleSieve.convolutionWuWindows N Δ V) (29 / 10) ≤
      (Wu2008DoubleSieve.wuUpperCoefficient (29 / 10) - 1 / 10000) *
        Wu2008DoubleSieve.boxTheta N ((N : ℝ) ^ (1 / 2 - δ))
          (Wu2008DoubleSieve.convolutionWuWindows N Δ V) ∧
    Wu2008DoubleSieve.wuBoxPhi N δ (Wu2008DoubleSieve.convolutionWuWindows N Δ V) (29 / 10) <
      Wu2008DoubleSieve.wuUpperCoefficient (29 / 10) *
        Wu2008DoubleSieve.boxTheta N ((N : ℝ) ^ (1 / 2 - δ))
          (Wu2008DoubleSieve.convolutionWuWindows N Δ V)) := by
  intro δ hδ hδhi
  exact ActualLogGain.original_upper hδ hδhi
