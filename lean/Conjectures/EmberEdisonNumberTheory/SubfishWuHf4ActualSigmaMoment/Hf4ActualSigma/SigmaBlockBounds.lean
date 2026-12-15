import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.SigmaBoundsHelpers
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.SigmaTermBounds0To2
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.SigmaTermBounds3To5
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.SigmaTermBounds6To8

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

noncomputable section
namespace WuHf4Actual
open Real NodeExtension
open scoped BigOperators

theorem sigmaBlock0_ge :
    (69102640605 / 100000000000000 : ℝ) ≤
      Moment.sigmaCoeff 0 * WuPaper.R2Xi.RationalCandidate.lowerH 0 +
      Moment.sigmaCoeff 1 * WuPaper.R2Xi.RationalCandidate.lowerH 1 +
      Moment.sigmaCoeff 2 * WuPaper.R2Xi.RationalCandidate.lowerH 2 := by
  apply le_trans _ (sigmaTerms_add3_le sigmaTerm0_ge sigmaTerm1_ge sigmaTerm2_ge)
  norm_num

theorem sigmaBlock1_ge :
    (25515730762 / 100000000000000 : ℝ) ≤
      Moment.sigmaCoeff 3 * WuPaper.R2Xi.RationalCandidate.lowerH 3 +
      Moment.sigmaCoeff 4 * WuPaper.R2Xi.RationalCandidate.lowerH 4 +
      Moment.sigmaCoeff 5 * WuPaper.R2Xi.RationalCandidate.lowerH 5 := by
  apply le_trans _ (sigmaTerms_add3_le sigmaTerm3_ge sigmaTerm4_ge sigmaTerm5_ge)
  norm_num

theorem sigmaBlock2_ge :
    (15938657466 / 100000000000000 : ℝ) ≤
      Moment.sigmaCoeff 6 * WuPaper.R2Xi.RationalCandidate.lowerH 6 +
      Moment.sigmaCoeff 7 * WuPaper.R2Xi.RationalCandidate.lowerH 7 +
      Moment.sigmaCoeff 8 * WuPaper.R2Xi.RationalCandidate.lowerH 8 := by
  apply le_trans _ (sigmaTerms_add3_le sigmaTerm6_ge sigmaTerm7_ge sigmaTerm8_ge)
  norm_num

end WuHf4Actual
