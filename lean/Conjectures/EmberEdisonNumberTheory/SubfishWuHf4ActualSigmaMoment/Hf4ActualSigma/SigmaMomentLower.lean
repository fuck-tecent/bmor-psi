import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.SigmaBlockBounds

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

theorem sigma_moment_lower :
    (1105570288 / 1000000000000 : ℝ) ≤
      aProfile (nineProfile WuPaper.R2Xi.RationalCandidate.lowerH) := by
  apply le_trans _ (Moment.sigmaLower_le_aProfile
    WuPaper.R2Xi.RationalCandidate.lowerH_nonneg)
  rw [sigmaLower_eq_nineTerms]
  apply le_trans _ (add_le_add (add_le_add sigmaBlock0_ge sigmaBlock1_ge) sigmaBlock2_ge)
  norm_num

end WuHf4Actual
