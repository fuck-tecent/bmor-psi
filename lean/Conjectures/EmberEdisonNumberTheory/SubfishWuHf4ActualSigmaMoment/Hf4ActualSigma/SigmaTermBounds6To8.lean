import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.SigmaTermArithmetic6To8
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.CandidateData
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.MomentData

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

namespace WuHf4Actual

private theorem sigmaCoeff6_ge :
    (6162429439788 / 1000000000000000 : ℝ) ≤ Moment.sigmaCoeff 6 := by
  rw [Moment.sigmaCoeff_eq_6]
  exact SigmaTermArithmetic.sigmaCoeff6_ge

private theorem sigmaCoeff7_ge :
    (6470094603640 / 1000000000000000 : ℝ) ≤ Moment.sigmaCoeff 7 := by
  rw [Moment.sigmaCoeff_eq_7]
  exact SigmaTermArithmetic.sigmaCoeff7_ge

private theorem sigmaCoeff8_ge :
    (6765562163179 / 1000000000000000 : ℝ) ≤ Moment.sigmaCoeff 8 := by
  rw [Moment.sigmaCoeff_eq_8]
  exact SigmaTermArithmetic.sigmaCoeff8_ge

theorem sigmaTerm6_ge :
    (6138395964 / 100000000000000 : ℝ) ≤
      Moment.sigmaCoeff 6 * WuPaper.R2Xi.RationalCandidate.lowerH 6 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right sigmaCoeff6_ge
    (WuPaper.R2Xi.RationalCandidate.lowerH_nonneg (6 : Fin 9)))
  rw [WuPaper.R2Xi.RationalCandidate.lowerH_eq_6]
  exact SigmaTermArithmetic.sigmaTerm6_ge

theorem sigmaTerm7_ge :
    (4970326674 / 100000000000000 : ℝ) ≤
      Moment.sigmaCoeff 7 * WuPaper.R2Xi.RationalCandidate.lowerH 7 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right sigmaCoeff7_ge
    (WuPaper.R2Xi.RationalCandidate.lowerH_nonneg (7 : Fin 9)))
  rw [WuPaper.R2Xi.RationalCandidate.lowerH_eq_7]
  exact SigmaTermArithmetic.sigmaTerm7_ge

theorem sigmaTerm8_ge :
    (4829934828 / 100000000000000 : ℝ) ≤
      Moment.sigmaCoeff 8 * WuPaper.R2Xi.RationalCandidate.lowerH 8 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right sigmaCoeff8_ge
    (WuPaper.R2Xi.RationalCandidate.lowerH_nonneg (8 : Fin 9)))
  rw [WuPaper.R2Xi.RationalCandidate.lowerH_eq_8]
  exact SigmaTermArithmetic.sigmaTerm8_ge

end WuHf4Actual
