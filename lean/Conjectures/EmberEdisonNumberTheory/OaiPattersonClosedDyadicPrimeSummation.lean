import Conjectures.EmberEdisonNumberTheory.OaiPattersonPrimeMomentFromAngularComparison.Angular_AngularAlgebra
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramEisensteinCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiPattersonClosedDyadicPrimeSummation.Estimates_PrimeDyadicComparison

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPattersonClosedDyadicPrimeSummation :
    (by
  classical
  exact ∀ (c : OAI.CubicFirstMoment.Eisenstein → ℂ) (M : ℝ),
    0 ≤ M → (∀ p : OAI.CubicFirstMoment.Eisenstein, OAI.CubicFirstMoment.primaryPrime p → ‖c p‖ ≤ M) →
    Asymptotics.IsLittleO Filter.atTop (fun X : ℝ =>
      ∑ p ∈ OAI.CubicFirstMoment.primeCutoff (4 * X),
        c p * (((if OAI.CubicFirstMoment.norm p ∈ Set.Icc X (2 * X) then 1 else 0) : ℝ) : ℂ))
      OAI.CubicFirstMoment.firstMomentScale →
    Asymptotics.IsLittleO Filter.atTop (OAI.CubicFirstMoment.primeCutoffSum c) OAI.CubicFirstMoment.firstMomentScale) := by
  classical
  intro c M hM hc hd
  exact OAI.CubicFirstMoment.primeCutoffSum_isLittleO_of_dyadic c hM hc hd
