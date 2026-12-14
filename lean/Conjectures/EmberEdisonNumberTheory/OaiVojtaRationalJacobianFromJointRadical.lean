import Conjectures.EmberEdisonNumberTheory.OaiVojtaJointRadicalFiniteSupport.Unbounded_LinearForms_JointRadical
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Unbounded_Transfer_JacobianInequalities
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRationalJacobianFromJointRadical.Vojta_Unbounded_Switch_RationalJacobianBound

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaRationalJacobianFromJointRadical :
    (OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadicalBound → OAI.NumberTheory.Vojta.Unbounded.RationalJacobianBound) := by
  exact OAI.NumberTheory.Vojta.Unbounded.rationalJacobianBound_of_jointRadical
