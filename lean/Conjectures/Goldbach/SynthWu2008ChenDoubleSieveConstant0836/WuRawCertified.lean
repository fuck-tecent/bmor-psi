import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuFullSeries
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart102

namespace WuRawCertified

open WuTarget Wu2008DoubleSieve Wu08TerminalAlignment Wu08OriginalFourWeights

theorem paid_gt_0837 : (837/1000 : ℝ) < W11CreditAccepted.paidCoefficient := by
  have hnum :
      (837/1000 : ℝ) <
        (E01Baseline.sixthLower - 7/10 + E01Baseline.gammaLower)/4 + 50659/800000 := by
    norm_num [E01Baseline.sixthLower, E01Baseline.gammaLower]
  unfold W11CreditAccepted.paidCoefficient W11CreditAccepted.remainingCoefficient
  linarith only [hnum, E01Baseline.sixth_lower, E01Baseline.node_lower,
    E10FourMajor.original_pair_target, W14Accepted.retainedSlack_nonneg,
    W12Accepted.debitSlack_pos, W11CreditAccepted.paymentSlack_pos]

theorem ordinary_0837 :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (837/1000 : ℝ) * (WuCountTransfer.fullSeries N * N / Real.log N ^ 2) ≤
        ((WuCountTransfer.ordinary N).card : ℝ) := by
  have hε : 0 < W11CreditAccepted.paidCoefficient - 837/1000 :=
    sub_pos.mpr paid_gt_0837
  obtain ⟨_, _, _, _, T, hT, hc⟩ := W11CreditAccepted.ordinary_P2_paid hε
    (show (0:ℝ) < 1 by norm_num)
  refine ⟨T, hT, ?_⟩
  intro N hN hE
  have h := hc N hN hE
  rw [sub_sub_cancel] at h
  convert h using 1 <;> rfl

theorem frozen : WuCountTransfer.FrozenCount :=
  WuFullSeries.of_ordinary_0837 ordinary_0837

end WuRawCertified
