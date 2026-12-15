import Conjectures.Erdos.P398.Weight
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.IntervalCases

-- Alex Berish, Azerite Labs
-- SPDX-License-Identifier: Apache-2.0

/-! Prime-by-prime accounting for the two signed rational points. -/

namespace Brocard.FiberCalc

open Finset Real Brocard.Kernel
noncomputable section

/-- Reward for a signed integer whose value and shift have orders x and t. -/
def award (x t : ℕ) : ℝ :=
  if x = 0 then
    if 12 ≤ t then 0.46 * t else
    if 5 ≤ t then 0.44 * t else
    if 3 ≤ t then 0.4 * t else 0
  else min 0 ((x:ℝ)/6 - 1)

lemma paired_large (k : ℕ) (hk : 12 ≤ k) :
    0.46 * k ≤ award 0 k + award k 0 := by
  have h : (12:ℝ) ≤ k := by exact_mod_cast hk
  have e : (0:ℝ) ≤ (k:ℝ)/6 - 1 := by linarith only [h]
  simp [award, hk, show k ≠ 0 by omega, min_eq_left e]

lemma paired_small (k : ℕ) (hk : k < 12) :
    0.46 * k ≤ award 0 k + award k 0 + W k := by
  interval_cases k <;> norm_num [award, W, min_def]


end
end Brocard.FiberCalc
