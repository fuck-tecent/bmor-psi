import Conjectures.Erdos.Ms19VojtaProductCount.JetAgreement
import Conjectures.Erdos.Ms19VojtaProductCount.ProbesOfJetAgreement
import Conjectures.Erdos.Ms19VojtaProductCount.ObstructionOfNetworks
import Conjectures.Erdos.Ms19VojtaProductCount.NetworkExistence

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- One Target

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

theorem no_jet_agreement : NoJetAgreement :=
  no_jet_agreement_of_probe_obstruction
    (probe_obstruction_of_networks PrimeTransport.networks_exist)

end OAI.NumberTheory.EffectiveVojta.Obstruction
