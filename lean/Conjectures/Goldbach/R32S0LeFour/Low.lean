import Conjectures.Goldbach.R32S0LeFour.Product
import Conjectures.Goldbach.R32S0LeFour.Bitmap
import Conjectures.Goldbach.R32S0LeFour.Initial
import Conjectures.Goldbach.R32S0LeFour.First
import Conjectures.Goldbach.R32S0LeFour.Aggregate

namespace FourPrime

-- Compare the two natural power instances before specializing the operands.
private theorem with_monoid_power {a b d : ℕ}
    (h : d ∣ @HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) a b) :
    d ∣ a ^ b := h

theorem lower_pairs (e : ℕ) (he : Even e) (hl : 4 ≤ e) (hu : e ≤ 625000000000) :
    Pair e ∨ Pair (e-2) := by
  by_cases hs : e ≤ 8388612
  · exact .inl (binary4194304 e he hl hs)
  rcases lt_or_ge e 11534342 with h | h
  · have he' := Nat.even_iff.mp he
    exact Raw.range_sound Raw.rangeFirst Raw.spread_data_sound (with_monoid_power Raw.prime_data_sound)
      e he (by omega) (by omega)
  · exact Raw.range_sound Raw.positive_range Raw.spread_data_sound (with_monoid_power Raw.prime_data_sound)
      e he h (by omega)

end FourPrime
