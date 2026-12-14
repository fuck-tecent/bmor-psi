import Conjectures.EmberEdisonNumberTheory.OaiCubicGramEisensteinCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiPattersonPrimeMomentFromAngularComparison.Angular_AngularAlgebra

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPattersonPrimeMomentFromAngularComparison :
    (OAI.CubicFirstMoment.AngularComparisonStatement →
      Asymptotics.IsLittleO Filter.atTop
        (fun X : ℝ => OAI.CubicFirstMoment.primeCutoffSum
          (fun p => ((OAI.CubicFirstMoment.cStar * OAI.CubicFirstMoment.norm p ^ (-1 / 6 : ℝ) : ℝ) : ℂ)) X -
          (((6 / 5 : ℝ) * OAI.CubicFirstMoment.cStar * OAI.CubicFirstMoment.firstMomentScale X : ℝ) : ℂ))
        OAI.CubicFirstMoment.firstMomentScale →
      (∀ ℓ : ℤ, ℓ ≠ 0 → Asymptotics.IsLittleO Filter.atTop
        (OAI.CubicFirstMoment.primeCutoffSum (fun p =>
          OAI.CubicFirstMoment.theta ℓ p * ((OAI.CubicFirstMoment.cStar * OAI.CubicFirstMoment.norm p ^ (-1 / 6 : ℝ) : ℝ) : ℂ)))
        OAI.CubicFirstMoment.firstMomentScale) →
      OAI.CubicFirstMoment.FirstMomentStatement ∧ OAI.CubicFirstMoment.AngularCancellationStatement) := by
  intro comparison radial angular
  refine ⟨OAI.CubicFirstMoment.firstMoment_of_comparison_and_model comparison ?_, ?_⟩
  · have weight_eq : OAI.CubicFirstMoment.angularPrimeModel 0 =
        fun p => ((OAI.CubicFirstMoment.cStar * OAI.CubicFirstMoment.norm p ^ (-1 / 6 : ℝ) : ℝ) : ℂ) := by
      funext p
      simp only [OAI.CubicFirstMoment.angularPrimeModel, OAI.CubicFirstMoment.theta_zero, one_mul]
    rwa [weight_eq]
  · exact OAI.CubicFirstMoment.angularCancellation_of_comparison comparison angular
