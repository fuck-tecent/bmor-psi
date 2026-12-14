import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Conjectures.EmberEdisonNumberTheory.OaiVojtaLinearFormsProbeDimensions.Unbounded_LinearForms_ProbePlan_SizeBounds

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaLinearFormsProbeDimensions :
    (∀ {β σ : Type} [Fintype β] [Nonempty β] [Fintype σ]
          (k : ℕ) (rowDegree : ℕ → ℕ → β → ℕ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
        (∀ T J b, rowDegree T J b ≤ (k + 1) * T) →
        ∃ (growth : ℕ) (ratio : ℝ), Filter.Eventually
          (fun T : ℕ => let J := ⌊ρ * T⌋₊
            let rows := Fintype.card (Σ b : β, OAI.NumberTheory.Transcendence.PolyAction.Mon σ (rowDegree T J b))
            let cols := Fintype.card (OAI.NumberTheory.Transcendence.PolyAction.Mon σ J)
            rows ≤ T ^ growth ∧ cols ≤ T ^ growth ∧
              Real.log rows ≤ ratio + Real.log cols) Filter.atTop) := by
  intro β σ _ _ _ k rowDegree ρ hρ hρ' hdegree
  exact OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.row_dimensions k rowDegree hρ hρ' hdegree
