import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.SigmaTermArithmetic0To2
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.CandidateData
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.MomentData

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

namespace WuHf4Actual

private theorem sigmaCoeff0_ge :
    (22386804223460 / 1000000000000000 : ℝ) ≤ Moment.sigmaCoeff 0 := by
  rw [Moment.sigmaCoeff_eq_0]
  exact SigmaTermArithmetic.sigmaCoeff0_ge

private theorem sigmaCoeff1_ge :
    (4432782442265 / 1000000000000000 : ℝ) ≤ Moment.sigmaCoeff 1 := by
  rw [Moment.sigmaCoeff_eq_1]
  exact SigmaTermArithmetic.sigmaCoeff1_ge

private theorem sigmaCoeff2_ge :
    (4804485218293 / 1000000000000000 : ℝ) ≤ Moment.sigmaCoeff 2 := by
  rw [Moment.sigmaCoeff_eq_2]
  exact SigmaTermArithmetic.sigmaCoeff2_ge

theorem sigmaTerm0_ge :
    (49846458283 / 100000000000000 : ℝ) ≤
      Moment.sigmaCoeff 0 * WuPaper.R2Xi.RationalCandidate.lowerH 0 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right sigmaCoeff0_ge
    (WuPaper.R2Xi.RationalCandidate.lowerH_nonneg (0 : Fin 9)))
  rw [WuPaper.R2Xi.RationalCandidate.lowerH_eq_0]
  exact SigmaTermArithmetic.sigmaTerm0_ge

theorem sigmaTerm1_ge :
    (9570820571 / 100000000000000 : ℝ) ≤
      Moment.sigmaCoeff 1 * WuPaper.R2Xi.RationalCandidate.lowerH 1 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right sigmaCoeff1_ge
    (WuPaper.R2Xi.RationalCandidate.lowerH_nonneg (1 : Fin 9)))
  rw [WuPaper.R2Xi.RationalCandidate.lowerH_eq_1]
  exact SigmaTermArithmetic.sigmaTerm1_ge

theorem sigmaTerm2_ge :
    (9685361751 / 100000000000000 : ℝ) ≤
      Moment.sigmaCoeff 2 * WuPaper.R2Xi.RationalCandidate.lowerH 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right sigmaCoeff2_ge
    (WuPaper.R2Xi.RationalCandidate.lowerH_nonneg (2 : Fin 9)))
  rw [WuPaper.R2Xi.RationalCandidate.lowerH_eq_2]
  exact SigmaTermArithmetic.sigmaTerm2_ge

end WuHf4Actual
