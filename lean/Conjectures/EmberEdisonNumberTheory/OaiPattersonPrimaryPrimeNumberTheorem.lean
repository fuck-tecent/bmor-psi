import Conjectures.EmberEdisonNumberTheory.OaiCubicGramEisensteinCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiPattersonPrimaryPrimeNumberTheorem.Estimates_PrimaryPrimePNTProof

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPattersonPrimaryPrimeNumberTheorem :
    (Filter.Tendsto
      (fun X : ℝ => ((OAI.CubicFirstMoment.primeCutoff X).card : ℝ) * Real.log X / X)
      Filter.atTop (nhds 1) ∧
    Asymptotics.IsLittleO Filter.atTop
      (fun X : ℝ => OAI.CubicFirstMoment.primeCutoffSum
        (fun p => ((OAI.CubicFirstMoment.cStar * OAI.CubicFirstMoment.norm p ^ (-1 / 6 : ℝ) : ℝ) : ℂ)) X -
        (((6 / 5 : ℝ) * OAI.CubicFirstMoment.cStar * OAI.CubicFirstMoment.firstMomentScale X : ℝ) : ℂ))
      OAI.CubicFirstMoment.firstMomentScale) := by
  refine ⟨OAI.CubicFirstMoment.primaryPrimePNT_proved, ?_⟩
  have h := OAI.CubicFirstMoment.primeModel_asymptotic_of_PNT OAI.CubicFirstMoment.primaryPrimePNT_proved
  have he : OAI.CubicFirstMoment.angularPrimeModel 0 =
      fun p => ((OAI.CubicFirstMoment.cStar * OAI.CubicFirstMoment.norm p ^ (-1 / 6 : ℝ) : ℝ) : ℂ) := by
    funext p
    simp only [OAI.CubicFirstMoment.angularPrimeModel, OAI.CubicFirstMoment.theta_zero, one_mul]
  rwa [he] at h
