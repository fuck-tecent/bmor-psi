import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Unbounded_Transfer_JacobianInequalities
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Unbounded_Transfer_RelativeBound

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase :
    (OAI.NumberTheory.Vojta.Unbounded.RationalJacobianBound → OAI.NumberTheory.Vojta.Unbounded.RelativeJacobianBound) := by
  exact OAI.NumberTheory.Vojta.Unbounded.relativeJacobianBound_of_rationalJacobian
