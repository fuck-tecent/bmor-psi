import Conjectures.EmberEdisonNumberTheory.OaiCubicGramEisensteinCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiPattersonPrimeMomentFromAngularComparison.Angular_AngularAlgebra
import Conjectures.EmberEdisonNumberTheory.OaiPattersonAngularModelFromChebyshev.Angular_AngularModel

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPattersonAngularModelFromChebyshev :
    (∀ ℓ : ℤ, Filter.Tendsto
      (fun X : ℝ => ‖OAI.CubicFirstMoment.primeCutoffSum
        (fun p => OAI.CubicFirstMoment.theta ℓ p * (Real.log (OAI.CubicFirstMoment.norm p) : ℂ)) X‖ / X)
      Filter.atTop (nhds 0) →
      Asymptotics.IsLittleO Filter.atTop
        (OAI.CubicFirstMoment.primeCutoffSum (OAI.CubicFirstMoment.angularPrimeModel ℓ)) OAI.CubicFirstMoment.firstMomentScale) := by
  exact OAI.CubicFirstMoment.angularPrimeModel_isLittleO
