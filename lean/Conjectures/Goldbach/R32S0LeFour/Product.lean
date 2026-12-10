import Conjectures.Goldbach.R32S0LeFour.Raw
import Mathlib.Data.Nat.Factorial.Basic

namespace FourPrime.Raw

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem prime_data_sound :
    Nat.factorialBinarySplitting 790571 ∣ primeData ^ 790571 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.powMod_def]
  decide +kernel

end FourPrime.Raw
