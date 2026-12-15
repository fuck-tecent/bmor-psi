import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.SigmaCrossProducts

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

namespace WuHf4Actual.SigmaTermArithmetic

theorem sigmaCoeff6_ge :
    (6162429439788 / 1000000000000000 : ℝ) ≤
    (10208761954023 / 2000000000000000) / (1 - 858467 / 5000000) := by
  exact WuHf4Actual.div_le_div_sub_of_crossProd (a := 6162429439788) (b := 1000000000000000) (c := 10208761954023)
    (d := 2000000000000000) (e := 858467) (f := 5000000) (by decide) (by decide) (by decide)
    (show
      6162429439788 * (2000000000000000 * (5000000 - 858467)) ≤
        (10208761954023 * 5000000) * 1000000000000000 from Nat.le_of_ble_eq_true rfl)

theorem sigmaCoeff7_ge :
    (6470094603640 / 1000000000000000 : ℝ) ≤
    (267961103141 / 50000000000000) / (1 - 858467 / 5000000) := by
  exact WuHf4Actual.div_le_div_sub_of_crossProd (a := 6470094603640) (b := 1000000000000000) (c := 267961103141)
    (d := 50000000000000) (e := 858467) (f := 5000000) (by decide) (by decide) (by decide)
    (show
      6470094603640 * (50000000000000 * (5000000 - 858467)) ≤
        (267961103141 * 5000000) * 1000000000000000 from Nat.le_of_ble_eq_true rfl)

theorem sigmaCoeff8_ge :
    (6765562163179 / 1000000000000000 : ℝ) ≤
    (700494974059 / 125000000000000) / (1 - 858467 / 5000000) := by
  exact WuHf4Actual.div_le_div_sub_of_crossProd (a := 6765562163179) (b := 1000000000000000) (c := 700494974059)
    (d := 125000000000000) (e := 858467) (f := 5000000) (by decide) (by decide) (by decide)
    (show
      6765562163179 * (125000000000000 * (5000000 - 858467)) ≤
        (700494974059 * 5000000) * 1000000000000000 from Nat.le_of_ble_eq_true rfl)

theorem sigmaTerm6_ge :
    (6138395964 / 100000000000000 : ℝ) ≤
    (6162429439788 / 1000000000000000) * (9961 / 1000000) := by
  exact WuHf4Actual.div_le_div_mul_of_crossProd (a := 6138395964) (b := 100000000000000) (c := 6162429439788)
    (d := 1000000000000000) (e := 9961) (f := 1000000) (by decide) (by decide) (by decide)
    (show
      6138395964 * (1000000000000000 * 1000000) ≤
        (6162429439788 * 9961) * 100000000000000 from Nat.le_of_ble_eq_true rfl)

theorem sigmaTerm7_ge :
    (4970326674 / 100000000000000 : ℝ) ≤
    (6470094603640 / 1000000000000000) * (3841 / 500000) := by
  exact WuHf4Actual.div_le_div_mul_of_crossProd (a := 4970326674) (b := 100000000000000) (c := 6470094603640)
    (d := 1000000000000000) (e := 3841) (f := 500000) (by decide) (by decide) (by decide)
    (show
      4970326674 * (1000000000000000 * 500000) ≤
        (6470094603640 * 3841) * 100000000000000 from Nat.le_of_ble_eq_true rfl)

theorem sigmaTerm8_ge :
    (4829934828 / 100000000000000 : ℝ) ≤
    (6765562163179 / 1000000000000000) * (7139 / 1000000) := by
  exact WuHf4Actual.div_le_div_mul_of_crossProd (a := 4829934828) (b := 100000000000000) (c := 6765562163179)
    (d := 1000000000000000) (e := 7139) (f := 1000000) (by decide) (by decide) (by decide)
    (show
      4829934828 * (1000000000000000 * 1000000) ≤
        (6765562163179 * 7139) * 100000000000000 from Nat.le_of_ble_eq_true rfl)

end WuHf4Actual.SigmaTermArithmetic
