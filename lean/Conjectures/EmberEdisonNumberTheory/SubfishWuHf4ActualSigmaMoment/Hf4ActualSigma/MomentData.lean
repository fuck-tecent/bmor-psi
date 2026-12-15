import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

noncomputable section
namespace WuHf4Actual.Moment

def massLower : Fin 9 → ℝ :=
  ![111258826147199 / 6000000000000000, 11015108859877 / 3000000000000000,
    795917363183 / 200000000000000, 400954892897 / 93750000000000,
    27380225768713 / 6000000000000000, 75612009467 / 15625000000000,
    10208761954023 / 2000000000000000, 267961103141 / 50000000000000,
    700494974059 / 125000000000000]

def denominatorLower : ℝ := 858467 / 5000000

def sigmaCoeff (k : Fin 9) : ℝ := massLower k / (1 - denominatorLower)

theorem sigmaCoeff_eq_0 :
    sigmaCoeff 0 = (111258826147199 / 6000000000000000 : ℝ) / (1 - 858467 / 5000000) := rfl

theorem sigmaCoeff_eq_1 :
    sigmaCoeff 1 = (11015108859877 / 3000000000000000 : ℝ) / (1 - 858467 / 5000000) := rfl

theorem sigmaCoeff_eq_2 :
    sigmaCoeff 2 = (795917363183 / 200000000000000 : ℝ) / (1 - 858467 / 5000000) := rfl

theorem sigmaCoeff_eq_3 :
    sigmaCoeff 3 = (400954892897 / 93750000000000 : ℝ) / (1 - 858467 / 5000000) := rfl

theorem sigmaCoeff_eq_4 :
    sigmaCoeff 4 = (27380225768713 / 6000000000000000 : ℝ) / (1 - 858467 / 5000000) := rfl

theorem sigmaCoeff_eq_5 :
    sigmaCoeff 5 = (75612009467 / 15625000000000 : ℝ) / (1 - 858467 / 5000000) := rfl

theorem sigmaCoeff_eq_6 :
    sigmaCoeff 6 = (10208761954023 / 2000000000000000 : ℝ) / (1 - 858467 / 5000000) := rfl

theorem sigmaCoeff_eq_7 :
    sigmaCoeff 7 = (267961103141 / 50000000000000 : ℝ) / (1 - 858467 / 5000000) := rfl

theorem sigmaCoeff_eq_8 :
    sigmaCoeff 8 = (700494974059 / 125000000000000 : ℝ) / (1 - 858467 / 5000000) := rfl

end WuHf4Actual.Moment
