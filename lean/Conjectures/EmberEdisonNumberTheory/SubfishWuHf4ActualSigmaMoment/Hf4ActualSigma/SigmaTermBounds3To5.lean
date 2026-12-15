import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.SigmaTermArithmetic3To5
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.CandidateData
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.MomentData

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

namespace WuHf4Actual

private theorem sigmaCoeff3_ge :
    (5163368480827 / 1000000000000000 : ℝ) ≤ Moment.sigmaCoeff 3 := by
  rw [Moment.sigmaCoeff_eq_3]
  exact SigmaTermArithmetic.sigmaCoeff3_ge

private theorem sigmaCoeff4_ge :
    (5509277556706 / 1000000000000000 : ℝ) ≤ Moment.sigmaCoeff 4 := by
  rw [Moment.sigmaCoeff_eq_4]
  exact SigmaTermArithmetic.sigmaCoeff4_ge

private theorem sigmaCoeff5_ge :
    (5842243205460 / 1000000000000000 : ℝ) ≤ Moment.sigmaCoeff 5 := by
  rw [Moment.sigmaCoeff_eq_5]
  exact SigmaTermArithmetic.sigmaCoeff5_ge

theorem sigmaTerm3_ge :
    (9302324655 / 100000000000000 : ℝ) ≤
      Moment.sigmaCoeff 3 * WuPaper.R2Xi.RationalCandidate.lowerH 3 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right sigmaCoeff3_ge
    (WuPaper.R2Xi.RationalCandidate.lowerH_nonneg (3 : Fin 9)))
  rw [WuPaper.R2Xi.RationalCandidate.lowerH_eq_3]
  exact SigmaTermArithmetic.sigmaTerm3_ge

theorem sigmaTerm4_ge :
    (8680417718 / 100000000000000 : ℝ) ≤
      Moment.sigmaCoeff 4 * WuPaper.R2Xi.RationalCandidate.lowerH 4 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right sigmaCoeff4_ge
    (WuPaper.R2Xi.RationalCandidate.lowerH_nonneg (4 : Fin 9)))
  rw [WuPaper.R2Xi.RationalCandidate.lowerH_eq_4]
  exact SigmaTermArithmetic.sigmaTerm4_ge

theorem sigmaTerm5_ge :
    (7532988389 / 100000000000000 : ℝ) ≤
      Moment.sigmaCoeff 5 * WuPaper.R2Xi.RationalCandidate.lowerH 5 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right sigmaCoeff5_ge
    (WuPaper.R2Xi.RationalCandidate.lowerH_nonneg (5 : Fin 9)))
  rw [WuPaper.R2Xi.RationalCandidate.lowerH_eq_5]
  exact SigmaTermArithmetic.sigmaTerm5_ge

end WuHf4Actual
