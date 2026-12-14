import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanPerronFiniteBudget.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauPerronTruncationBudget : (∀ (X : ℝ) (A B C H : ℕ),
      2 ≤ X → A + B + C + 1 ≤ H →
      X ^ (B : ℝ) * (2 * X ^ ((C : ℝ) - (H : ℝ))) ≤ X ^ (-(A : ℝ))) := by
  intro X A B C H hX hH
  have hpos : 0 < X := by linarith
  have hcast : ((A + B + C + 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  push_cast at hcast
  have hExp : (B : ℝ) + (C - (H : ℝ) + 1) ≤ -(A : ℝ) := by linarith
  have hTwo : 2 * X ^ ((C : ℝ) - (H : ℝ)) ≤
      X ^ ((C : ℝ) - (H : ℝ) + 1) := by
    rw [Real.rpow_add hpos, Real.rpow_one, mul_comm (X ^ _)]
    exact mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hpos.le _)
  calc
    _ ≤ X ^ (B : ℝ) * X ^ ((C : ℝ) - (H : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hTwo (Real.rpow_nonneg hpos.le _)
    _ = X ^ ((B : ℝ) + ((C : ℝ) - (H : ℝ) + 1)) := (Real.rpow_add hpos _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hExp
