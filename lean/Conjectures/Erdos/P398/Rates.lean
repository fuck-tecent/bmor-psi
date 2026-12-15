import Conjectures.Erdos.P398.Weight
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.IntervalCases

-- Alex Berish, Azerite Labs
-- SPDX-License-Identifier: Apache-2.0

/-! Prime-by-prime accounting for the two signed rational points. -/

namespace Brocard.FiberCalc

open Finset Real Brocard.Kernel
noncomputable section

/-- The six-sheet unit-gain formula after collecting the M-independent
exponential and square-root factors into a. -/
def score₀ (M a : ℝ) : ℝ :=
  2 * (a * √(((M-1)/M) * (2*1 - (M-1)/M)) - 1) / (31/8 - 1)

theorem rates {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h3 : 2 * 0.40026 ≤ score₀ 3 a + score₀ 3 b) :
    2 * 0.44 ≤ score₀ 5 a + score₀ 5 b ∧
    2 * 0.46 ≤ score₀ 12 a + score₀ 12 b := by
  have u : √((8:ℝ)/9) ≤ 0.94281 := sqrt_le_iff.mpr (by norm_num)
  have v : 0.97979 ≤ √((24:ℝ)/25) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have w : 0.995 ≤ √((143:ℝ)/144) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have ab := add_nonneg ha hb
  norm_num [score₀] at h3 u v w ⊢
  have lo : 3.3418 ≤ a + b := by
    linarith only [h3, mul_le_mul_of_nonneg_left u ab]
  constructor
  · linarith only [lo, mul_le_mul_of_nonneg_left v ab]
  · linarith only [lo, mul_le_mul_of_nonneg_left w ab]


end
end Brocard.FiberCalc
