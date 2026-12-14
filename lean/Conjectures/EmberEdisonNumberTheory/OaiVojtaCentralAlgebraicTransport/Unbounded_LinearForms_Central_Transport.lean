import Conjectures.EmberEdisonNumberTheory.OaiVojtaCentralAlgebraicTransport.Unbounded_LinearForms_Central_CentralShift
import Conjectures.EmberEdisonNumberTheory.OaiVojtaCentralAlgebraicTransport.Unbounded_LinearForms_Central_Construction
import Conjectures.EmberEdisonNumberTheory.OaiVojtaAlgebraicHermiteTransport.Unbounded_LinearForms_AlgebraicTransport_HermiteBounds

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

theorem shiftBound : ShiftBound :=
  of_hermite AlgebraicTransport.Hermite.interpolationBound

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
