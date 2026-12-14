import Conjectures.Goldbach.Anon16Fermat5p7.Part076
import Conjectures.Goldbach.Anon16Fermat5p7.Part124

theorem Conjectures.Goldbach.Anon16Fermat5p7 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^7) :=
  Fermat57.from_C7_only F57Half.CPole.c7_affine
