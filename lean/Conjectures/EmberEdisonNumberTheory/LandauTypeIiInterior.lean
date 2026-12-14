import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanTypeIIInterior.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauTypeIiInterior : (∀ α ν : ℚ, 7 / 6 < α → α < 61 / 50 →
      let a := α - 1
      let σ := (2 - α) / 3
      let γ := (5 - 4 * α) / 3
      let ξ := 3 / 2 - α
      0 < ν → 5 * ν < γ →
      (a + 2 * ν < a + 3 * ν ∧ a + 3 * ν < σ - 2 * ν ∧
        σ - 2 * ν < σ - 4 * ν / 3) ∧
      (0 < γ - 4 * ν ∧ γ - 4 * ν < (ξ - 3 * ν) / 2 ∧
        (ξ - 3 * ν) / 2 < a ∧ a < σ) ∧
      (a + 2 * ν + ξ - 3 * ν = 1 / 2 - ν ∧
        a + 2 * ν + γ - 4 * ν = σ - 2 * ν)) := by
  intro α ν hα₁ hα₂
  dsimp only
  intro hν hgap
  exact ⟨⟨by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by ring, by ring⟩⟩
