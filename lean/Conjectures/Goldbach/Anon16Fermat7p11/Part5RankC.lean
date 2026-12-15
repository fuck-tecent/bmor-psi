import Conjectures.Goldbach.Anon16Fermat7p11.Part12Relay
import Conjectures.Goldbach.Anon16Fermat7p11.Part13Products
import Conjectures.Goldbach.Anon16Fermat7p11.Part13Units
import Conjectures.Goldbach.Anon16Fermat7p11.Part13Local
import Conjectures.Goldbach.Anon16Fermat7p11.Part13Height

namespace F711

theorem rankC (P Q : Jac c3) : Dependent P Q := by
  exact Relay.c_bound Relay.primeProducts.1 Relay.unitRanks.1 Relay.localImages.1 Relay.models.1 P Q

end F711
