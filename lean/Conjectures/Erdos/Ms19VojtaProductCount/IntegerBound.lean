import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaIntegerJacobianTower.Jacobian_IntegerEstimate
import Conjectures.Erdos.Ms19VojtaProductCount.ChartBound
import Conjectures.Erdos.Ms19VojtaProductCount.SingleTargetGluing
import Conjectures.Erdos.Ms19VojtaProductCount.OneTarget

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Integer Bound

namespace OAI.NumberTheory.EffectiveVojta.Jacobian

theorem integer_jacobian_bound : IntegerJacobianBound :=
  Charts.bound_of_noSeed (noSeed_of_noJetAgreement Obstruction.no_jet_agreement)

end OAI.NumberTheory.EffectiveVojta.Jacobian
