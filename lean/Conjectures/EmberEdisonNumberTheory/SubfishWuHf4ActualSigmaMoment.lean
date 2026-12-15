import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart102
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.SigmaMomentLower

/-
SPDX-License-Identifier: Apache-2.0
Based on subfish-zhou/goldbach-lean, including the constructive Wu Hf4 certificate.
https://github.com/subfish-zhou/goldbach-lean/blob/591d56c105533ea4416870944e63dbdb6edc124e/research/wu2008/src/WR2XiSourceSigmaRational.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment :
    (1105570288 / 1000000000000 : ℝ) ≤
  NodeExtension.aProfile (NodeExtension.nineProfile ![11133/500000, 21591/1000000, 20159/1000000, 563/31250, 3939/250000, 6447/500000, 9961/1000000, 3841/500000, 7139/1000000]) :=
  WuHf4Actual.sigma_moment_lower
