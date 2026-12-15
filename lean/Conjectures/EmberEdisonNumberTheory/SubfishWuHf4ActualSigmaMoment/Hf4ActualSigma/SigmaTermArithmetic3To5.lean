import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.SigmaCrossProducts

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

namespace WuHf4Actual.SigmaTermArithmetic

theorem sigmaCoeff3_ge :
    (5163368480827 / 1000000000000000 : ℝ) ≤
    (400954892897 / 93750000000000) / (1 - 858467 / 5000000) := by
  exact WuHf4Actual.div_le_div_sub_of_crossProd (a := 5163368480827) (b := 1000000000000000) (c := 400954892897)
    (d := 93750000000000) (e := 858467) (f := 5000000) (by decide) (by decide) (by decide)
    (show
      5163368480827 * (93750000000000 * (5000000 - 858467)) ≤
        (400954892897 * 5000000) * 1000000000000000 from Nat.le_of_ble_eq_true rfl)

theorem sigmaCoeff4_ge :
    (5509277556706 / 1000000000000000 : ℝ) ≤
    (27380225768713 / 6000000000000000) / (1 - 858467 / 5000000) := by
  exact WuHf4Actual.div_le_div_sub_of_crossProd (a := 5509277556706) (b := 1000000000000000) (c := 27380225768713)
    (d := 6000000000000000) (e := 858467) (f := 5000000) (by decide) (by decide) (by decide)
    (show
      5509277556706 * (6000000000000000 * (5000000 - 858467)) ≤
        (27380225768713 * 5000000) * 1000000000000000 from Nat.le_of_ble_eq_true rfl)

theorem sigmaCoeff5_ge :
    (5842243205460 / 1000000000000000 : ℝ) ≤
    (75612009467 / 15625000000000) / (1 - 858467 / 5000000) := by
  exact WuHf4Actual.div_le_div_sub_of_crossProd (a := 5842243205460) (b := 1000000000000000) (c := 75612009467)
    (d := 15625000000000) (e := 858467) (f := 5000000) (by decide) (by decide) (by decide)
    (show
      5842243205460 * (15625000000000 * (5000000 - 858467)) ≤
        (75612009467 * 5000000) * 1000000000000000 from Nat.le_of_ble_eq_true rfl)

theorem sigmaTerm3_ge :
    (9302324655 / 100000000000000 : ℝ) ≤
    (5163368480827 / 1000000000000000) * (563 / 31250) := by
  exact WuHf4Actual.div_le_div_mul_of_crossProd (a := 9302324655) (b := 100000000000000) (c := 5163368480827)
    (d := 1000000000000000) (e := 563) (f := 31250) (by decide) (by decide) (by decide)
    (show
      9302324655 * (1000000000000000 * 31250) ≤
        (5163368480827 * 563) * 100000000000000 from Nat.le_of_ble_eq_true rfl)

theorem sigmaTerm4_ge :
    (8680417718 / 100000000000000 : ℝ) ≤
    (5509277556706 / 1000000000000000) * (3939 / 250000) := by
  exact WuHf4Actual.div_le_div_mul_of_crossProd (a := 8680417718) (b := 100000000000000) (c := 5509277556706)
    (d := 1000000000000000) (e := 3939) (f := 250000) (by decide) (by decide) (by decide)
    (show
      8680417718 * (1000000000000000 * 250000) ≤
        (5509277556706 * 3939) * 100000000000000 from Nat.le_of_ble_eq_true rfl)

theorem sigmaTerm5_ge :
    (7532988389 / 100000000000000 : ℝ) ≤
    (5842243205460 / 1000000000000000) * (6447 / 500000) := by
  exact WuHf4Actual.div_le_div_mul_of_crossProd (a := 7532988389) (b := 100000000000000) (c := 5842243205460)
    (d := 1000000000000000) (e := 6447) (f := 500000) (by decide) (by decide) (by decide)
    (show
      7532988389 * (1000000000000000 * 500000) ≤
        (5842243205460 * 6447) * 100000000000000 from Nat.le_of_ble_eq_true rfl)

end WuHf4Actual.SigmaTermArithmetic
