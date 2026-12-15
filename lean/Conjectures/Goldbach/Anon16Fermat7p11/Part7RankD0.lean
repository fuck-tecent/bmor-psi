import Conjectures.Goldbach.Anon16Fermat7p11.Part12Relay
import Conjectures.Goldbach.Anon16Fermat7p11.Part13Products
import Conjectures.Goldbach.Anon16Fermat7p11.Part13Units
import Conjectures.Goldbach.Anon16Fermat7p11.Part13Local
import Conjectures.Goldbach.Anon16Fermat7p11.Part13Height

namespace F711

theorem rankD0 (P : Jac d0) : Torsion P := by
  exact Relay.d_bound Relay.primeProducts.2.1 Relay.unitRanks.2.1 Relay.localImages.2.1 Relay.models.2.1 P

end F711
