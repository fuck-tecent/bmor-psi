import Conjectures.EmberEdisonNumberTheory.OaiCubicGramEisensteinCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaAngularFrequency.Theta_CubicThetaAngularFrequency

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicThetaAngularFrequency :
    (∀ (a : OAI.CubicFirstMoment.Eisenstein → ℂ) (k : ℕ) (n : OAI.CubicFirstMoment.Eisenstein),
      let μ : ℂ := (n : ℂ) / (1 + 2 * OAI.CubicFirstMoment.omega)^4
      let θ : ℤ → ℂ := fun ℓ => ((n : ℂ) / (‖(n : ℂ)‖ : ℂ)) ^ ℓ
      μ = (n : ℂ) / 9 ∧
      (‖μ‖ : ℂ)^k * θ (k : ℤ) * a n = μ^k * a n ∧
      (‖μ‖ : ℂ)^k * θ (-(k : ℤ)) * a n = (star μ)^k * a n) := by
  intro a k n
  refine ⟨OAI.CubicFirstMoment.cubicThetaFrequency_div_nine n,
    OAI.CubicFirstMoment.cubicThetaAngularCoefficient_nat a k n, ?_⟩
  simpa only [OAI.CubicFirstMoment.cubicThetaAngularCoefficient, Int.natAbs_neg, Int.natAbs_natCast,
    OAI.CubicFirstMoment.theta, OAI.CubicFirstMoment.cubicThetaFrequency, OAI.CubicFirstMoment.traceLambda] using
    OAI.CubicFirstMoment.cubicThetaAngularCoefficient_neg_nat a k n
