import Conjectures.Goldbach.Anon16Fermat5p11.Part106
import Conjectures.Goldbach.Anon16Fermat5p11.Part118

theorem Conjectures.Goldbach.Anon16Fermat5p11 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^11) :=
  Fermat511.from_C11_and_branch
    (fun u v hv => F511Half.COverlap.c11 (x := u) (y := v/5) (by linear_combination hv / 5))
    F511Quintic.noRamified
