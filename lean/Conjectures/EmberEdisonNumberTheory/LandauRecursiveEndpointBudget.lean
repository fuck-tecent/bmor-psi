import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveEndpoint.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveEndpointBudget : (by
  exact
    let budget : ℚ → ℚ := fun save =>
      1 / 6 + 287 / 10000 + 8622 / 100000 + 3107 / 100000 + 11 / 100000 +
        29 / 72 - 149403 / 2500000 - save + 2 * ((13231 / 10000 : ℚ) ^ 2 - (5 / 4 : ℚ) ^ 2)
    (budget (4 / 125) = 449986709 / 450000000) ∧
      (∀ save : ℚ, 4 / 125 ≤ save → budget save < 1) ∧
      (1317 / 1000 : ℚ) < 1323 / 1000 ∧ (1323 / 1000 : ℚ) < 13231 / 10000) := by
  dsimp only
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  intro save hs
  norm_num at hs ⊢ <;> linarith
