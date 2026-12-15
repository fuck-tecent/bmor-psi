import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.SigmaCrossProducts

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

namespace WuHf4Actual.SigmaTermArithmetic

theorem sigmaCoeff0_ge :
    (22386804223460 / 1000000000000000 : ℝ) ≤
    (111258826147199 / 6000000000000000) / (1 - 858467 / 5000000) := by
  exact WuHf4Actual.div_le_div_sub_of_crossProd (a := 22386804223460) (b := 1000000000000000) (c := 111258826147199)
    (d := 6000000000000000) (e := 858467) (f := 5000000) (by decide) (by decide) (by decide)
    (show
      22386804223460 * (6000000000000000 * (5000000 - 858467)) ≤
        (111258826147199 * 5000000) * 1000000000000000 from Nat.le_of_ble_eq_true rfl)

theorem sigmaCoeff1_ge :
    (4432782442265 / 1000000000000000 : ℝ) ≤
    (11015108859877 / 3000000000000000) / (1 - 858467 / 5000000) := by
  exact WuHf4Actual.div_le_div_sub_of_crossProd (a := 4432782442265) (b := 1000000000000000) (c := 11015108859877)
    (d := 3000000000000000) (e := 858467) (f := 5000000) (by decide) (by decide) (by decide)
    (show
      4432782442265 * (3000000000000000 * (5000000 - 858467)) ≤
        (11015108859877 * 5000000) * 1000000000000000 from Nat.le_of_ble_eq_true rfl)

theorem sigmaCoeff2_ge :
    (4804485218293 / 1000000000000000 : ℝ) ≤
    (795917363183 / 200000000000000) / (1 - 858467 / 5000000) := by
  exact WuHf4Actual.div_le_div_sub_of_crossProd (a := 4804485218293) (b := 1000000000000000) (c := 795917363183)
    (d := 200000000000000) (e := 858467) (f := 5000000) (by decide) (by decide) (by decide)
    (show
      4804485218293 * (200000000000000 * (5000000 - 858467)) ≤
        (795917363183 * 5000000) * 1000000000000000 from Nat.le_of_ble_eq_true rfl)

theorem sigmaTerm0_ge :
    (49846458283 / 100000000000000 : ℝ) ≤
    (22386804223460 / 1000000000000000) * (11133 / 500000) := by
  exact WuHf4Actual.div_le_div_mul_of_crossProd (a := 49846458283) (b := 100000000000000) (c := 22386804223460)
    (d := 1000000000000000) (e := 11133) (f := 500000) (by decide) (by decide) (by decide)
    (show
      49846458283 * (1000000000000000 * 500000) ≤
        (22386804223460 * 11133) * 100000000000000 from Nat.le_of_ble_eq_true rfl)

theorem sigmaTerm1_ge :
    (9570820571 / 100000000000000 : ℝ) ≤
    (4432782442265 / 1000000000000000) * (21591 / 1000000) := by
  exact WuHf4Actual.div_le_div_mul_of_crossProd (a := 9570820571) (b := 100000000000000) (c := 4432782442265)
    (d := 1000000000000000) (e := 21591) (f := 1000000) (by decide) (by decide) (by decide)
    (show
      9570820571 * (1000000000000000 * 1000000) ≤
        (4432782442265 * 21591) * 100000000000000 from Nat.le_of_ble_eq_true rfl)

theorem sigmaTerm2_ge :
    (9685361751 / 100000000000000 : ℝ) ≤
    (4804485218293 / 1000000000000000) * (20159 / 1000000) := by
  exact WuHf4Actual.div_le_div_mul_of_crossProd (a := 9685361751) (b := 100000000000000) (c := 4804485218293)
    (d := 1000000000000000) (e := 20159) (f := 1000000) (by decide) (by decide) (by decide)
    (show
      9685361751 * (1000000000000000 * 1000000) ≤
        (4804485218293 * 20159) * 100000000000000 from Nat.le_of_ble_eq_true rfl)

end WuHf4Actual.SigmaTermArithmetic
