import Conjectures.Goldbach.Anon16Fermat7p11.Part12Relay
import Conjectures.Goldbach.Anon16Fermat7p11.Part13Products
import Conjectures.Goldbach.Anon16Fermat7p11.Part13Units
import Conjectures.Goldbach.Anon16Fermat7p11.Part13Local
import Conjectures.Goldbach.Anon16Fermat7p11.Part13Height

namespace F711

theorem rankD4 (P Q : Jac d4) :
    ∃ a b : ℤ, (¬ (7 : ℤ) ∣ a ∨ ¬ (7 : ℤ) ∣ b) ∧ a • P + b • Q = 0 := by
  exact Relay.j_bound Relay.primeProducts.2.2 Relay.unitRanks.2.2 Relay.localImages.2.2 Relay.models.2.2 P Q

end F711
