import Conjectures.EmberEdisonNumberTheory.OaiVojtaJointRadicalFiniteSupport.Unbounded_LinearForms_JointRadical
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Unbounded_Transfer_JacobianInequalities
import Conjectures.EmberEdisonNumberTheory.OaiVojtaSeparatedJacobianFromJointRadical.Vojta_Unbounded_Switch_SeparatedJacobianBound
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianAndSharpHigherAbc.Compatible_Vojta_Unbounded_Switch_SwitchPrinciple
import Conjectures.EmberEdisonNumberTheory.OaiVojtaJacobianChartInterpolation.Unbounded_Switch_ElementaryInterpolation
import Conjectures.EmberEdisonNumberTheory.OaiVojtaJacobianChartInterpolation.Unbounded_Switch_MonicInterpolation
import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianTransport.Unbounded_Switch_GeneratedJacobianBound
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianAndSharpHigherAbc.Compatible_Vojta_Unbounded_Switch_ValuativeDomination
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRationalJacobianFromJointRadical.Vojta_Unbounded_Switch_RationalCharts

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.Vojta.Unbounded
open Switch

private theorem has_interpolation (s : Stage) : s.HasInterpolation := by
  intro ι _ _ x z d n hx hm
  by_cases h : n = 1
  · subst n
    exact interpolation_one hx hm
  · cases hm with
    | monic i p monic deg coeff => exact interpolation_monic i p monic deg coeff
    | _ => exact (h rfl).elim

 
theorem rationalJacobianBound_of_jointRadical (hj : LinearForms.JointRadicalBound) :
    RationalJacobianBound :=
  rationalJacobianBound_of_generated valuativeDomination fun s hc =>
    Stage.generatedJacobianBound (separatedJacobianBound hj s hc) (s.canSwitch hc) (has_interpolation s)

end OAI.NumberTheory.Vojta.Unbounded
