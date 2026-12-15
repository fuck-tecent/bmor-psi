import Conjectures.Goldbach.Anon16Fermat5p47.Part9Arithmetic
import Conjectures.Goldbach.Anon16Fermat5p47.Part9Ordinary
import Conjectures.Goldbach.Anon16Fermat5p47.Part9Ramified

/-- Conditional reduction with the dyadic certificate for the ramified field explicit. -/
theorem Fermat547.of_certificates (hu : Fermat547.D47.LocalData)
    (hC : F547Half.COverlap.NoTwo) (hD : Fermat547.D47.NoTwo) :
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^47 := by
  intro x y z hg hne he
  by_cases h5 : (5 : ℤ) ∣ x+y
  · exact Fermat547.noRamified (F547D.noD47 hu hD) hg hne he h5
  · exact Fermat547.noUnramified (fun _ _ h => F547Half.COverlap.c47 hC h) hg hne he h5

