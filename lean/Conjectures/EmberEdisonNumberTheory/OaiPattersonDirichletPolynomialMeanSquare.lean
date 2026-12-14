import Conjectures.EmberEdisonNumberTheory.OaiPattersonPrimeMomentFromAngularComparison.Angular_AngularAlgebra
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramEisensteinCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiPattersonDirichletPolynomialMeanSquare.Estimates_MontgomeryVaughanProof

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPattersonDirichletPolynomialMeanSquare :
    (∃ C : ℝ, 0 < C ∧
      (∀ (Z : ℕ) (v : ℕ → ℂ) (a b : ℝ), a ≤ b →
        (∫ t in a..b, ‖∑ n ∈ Finset.Icc 1 Z,
          v n * Complex.exp ((t * Real.log (n : ℝ) : ℝ) * Complex.I)‖ ^ 2) ≤
          C * (b - a + (Z : ℝ)) * ∑ n ∈ Finset.Icc 1 Z, ‖v n‖ ^ 2) ∧
      (∀ (s : Finset OAI.CubicFirstMoment.Eisenstein) (v : OAI.CubicFirstMoment.Eisenstein → ℂ) (Z : ℕ) (M : ℝ),
        (∀ c ∈ s, OAI.CubicFirstMoment.normNat c ∈ Finset.Icc 1 Z) → (∀ c ∈ s, c ≠ 0) →
        (∀ n ∈ Finset.Icc 1 Z, ((s.filter (fun c => OAI.CubicFirstMoment.normNat c = n)).card : ℝ) ≤ M) →
        ∀ (ℓ : ℤ) (u a b : ℝ), a ≤ b →
          (∫ t in a..b, ‖∑ c ∈ s, v c * OAI.CubicFirstMoment.theta ℓ c *
            Complex.exp (((t + u) * Real.log (OAI.CubicFirstMoment.norm c) : ℝ) * Complex.I)‖ ^ 2) ≤
            C * (b - a + (Z : ℝ)) * M * ∑ c ∈ s, ‖v c‖ ^ 2)) := by
  refine ⟨OAI.CubicFirstMoment.ordinaryMeanValueConstant, OAI.CubicFirstMoment.ordinaryMeanValueConstant_pos, ?_, ?_⟩
  · intro Z v a b hab
    simpa only [OAI.CubicFirstMoment.integerNormPolynomial, OAI.CubicFirstMoment.mellinPhase] using
      OAI.CubicFirstMoment.montgomeryVaughanBound_proved Z v a b hab
  · intro s v Z M hs hzero hM ℓ u a b hab
    simpa only [OAI.CubicFirstMoment.mellinPhase] using OAI.CubicFirstMoment.fixedAngular_translated_meanSquare
      OAI.CubicFirstMoment.montgomeryVaughanBound_proved OAI.CubicFirstMoment.ordinaryMeanValueConstant_pos.le s v Z M hs hzero hM ℓ u hab
