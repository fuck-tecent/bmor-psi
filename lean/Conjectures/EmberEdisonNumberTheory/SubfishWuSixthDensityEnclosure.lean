import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthPanelIntegralLower.Density
import Conjectures.EmberEdisonNumberTheory.SubfishWuSourceLogTailPanels.WR2SourceLogLower
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthDensityEnclosure.DensityPanel

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) the subfish-zhou/goldbach-lean authors. Adapted for Goldbach Proofs.
https://github.com/subfish-zhou/goldbach-lean/blob/591d56c105533ea4416870944e63dbdb6edc124e/research/wu2008/src/WR2XiSixthDensityPanel.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.SubfishWuSixthDensityEnclosure :
    ∀ (a b : ℝ), 2 ≤ a → a ≤ b → b ≤ WuSource.SrcSixthGain.endpoint →
      let za := 1 / 2 - QuarterTrim.alpha * a
      let zb := 1 / 2 - QuarterTrim.alpha * b
      let lo := WuPaper.R2Xi.SixthContinuous.lowerX
      let hi := WuSource.SrcSixthGain.upperX
      let r := hi zb * (zb - lo zb) / (lo za * (za - hi za))
      let d := WuPaper.SourceLogRational.lower (max 1 r) / (b * (1 - 2 * QuarterTrim.alpha * a))
      0 ≤ d ∧ ∀ s ∈ Set.Icc a b, d ≤ WuPaper.R2Xi.SixthContinuous.density s := by
  intro a b ha hab hb
  change 0 ≤ WuPaper.R2Xi.SixthContinuous.densityLower a b ∧
    ∀ s ∈ Set.Icc a b, WuPaper.R2Xi.SixthContinuous.densityLower a b ≤ WuPaper.R2Xi.SixthContinuous.density s
  exact ⟨WuPaper.R2Xi.SixthContinuous.densityLower_nonneg ha hab hb,
    fun _ hs => WuPaper.R2Xi.SixthContinuous.densityLower_le ha hb hs⟩
