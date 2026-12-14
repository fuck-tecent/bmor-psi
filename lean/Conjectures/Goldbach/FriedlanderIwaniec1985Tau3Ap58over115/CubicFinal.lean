import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.CubicAssembly
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchBound
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.StationPower

/-! Complete sums with general composite modulus. -/

namespace Dwork.Tau

theorem prime_cubic : PrimeCubicEstimate :=
  prime_estimate_of_local Birch.norm_B_bound K3_power_bound S_power_bound

theorem cubic : CubicEstimate :=
  cubicEstimate_of_prime prime_cubic

end Dwork.Tau
