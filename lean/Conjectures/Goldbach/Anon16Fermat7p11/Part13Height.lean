import Conjectures.Goldbach.Anon16Fermat7p11.Part14Det
import Conjectures.Goldbach.Anon16Fermat7p11.Part14Principal
import Conjectures.Goldbach.Anon16Fermat7p11.Part12Relay
import Conjectures.Goldbach.Anon16Fermat7p11.Part13Products
import Conjectures.Goldbach.Anon16Fermat7p11.Part13Units
import Conjectures.Goldbach.Anon16Fermat7p11.Part13Local

namespace F711.Relay
open HeightData.Geo Polynomial

theorem from_two
    (hd : ∀ q : K[X], Irreducible q → q.natDegree = 11 → DetLaw q)
    (hl : ∀ q : K[X], Irreducible q → q.natDegree = 11 → LocalLaw q) :
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^7 + y^7 ≠ z^11 :=
  conditional primeProducts unitRanks localImages (models_of_two hd hl)

theorem models :
    Nonempty (HeightData.Model c3) ∧ Nonempty (HeightData.Model d0) ∧
      Nonempty (HeightData.Model d4) :=
  models_of_two determinant_law principal_law

end F711.Relay
