import Conjectures.EmberEdisonNumberTheory.OaiCubicGaussSquarefreeNorm
import Conjectures.EmberEdisonNumberTheory.OaiCubicGaussSharpLargeSieve.CubicGauss_LargeSieve

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicGaussSharpLargeSieve :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (A B : ℝ) (S T : Finset OAI.CubicFirstMoment.Eisenstein) (u : OAI.CubicFirstMoment.Eisenstein → ℂ),
        1 ≤ A → 1 ≤ B →
        (∀ a, a ∈ S ↔ OAI.CubicFirstMoment.primary a ∧ Squarefree a ∧ OAI.CubicFirstMoment.norm a ≤ A) →
        (∀ b, b ∈ T ↔ OAI.CubicFirstMoment.primary b ∧ Squarefree b ∧ OAI.CubicFirstMoment.norm b ≤ B) →
        S.sum (fun a => ‖T.sum (fun b => u b * OAI.CubicFirstMoment.cubicSymbol a b)‖^2) ≤
          C * (A*B)^ε * (A + B + (A*B)^(2/3 : ℝ)) * T.sum (fun b => ‖u b‖^2)) := by
  intro ε hε
  obtain ⟨C, hC, bound⟩ := OAI.CubicFirstMoment.cubic_large_sieve ε hε
  refine ⟨C, hC, ?_⟩
  intro A B S T u hA hB hS hT
  have hS' : S = OAI.CubicFirstMoment.squarefreePrimaryBall A :=
    Finset.ext fun a => (hS a).trans OAI.CubicFirstMoment.mem_squarefreePrimaryBall.symm
  have hT' : T = OAI.CubicFirstMoment.squarefreePrimaryBall B :=
    Finset.ext fun b => (hT b).trans OAI.CubicFirstMoment.mem_squarefreePrimaryBall.symm
  subst S
  subst T
  exact bound A B u hA hB
