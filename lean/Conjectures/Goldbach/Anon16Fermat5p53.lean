import Conjectures.Goldbach.Anon16Fermat5p53.Finish
import Conjectures.Goldbach.Anon16Fermat5p53.Relations
import Conjectures.Goldbach.Anon16Fermat5p53.Descent
import Conjectures.Goldbach.Anon16Fermat5p53.RealClass
import Conjectures.Goldbach.Anon16Fermat5p53.Primary

/- The two descents follow quietsmile's exponent 43 proof (77218fb19),
   using the methods of kkkkkkyle and bangbangcow for smaller exponents.
   The curve branch uses the integral model Z² + 5²⁶ Z = X⁵³ + 5⁵².
   The ramified branch uses the real field of conductor 53. -/

theorem Conjectures.Goldbach.Anon16Fermat5p53 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^53) := by
  exact Fermat553.from_C53_and_branch
    (fun u v h => F553Half.COverlap.c53 Fermat553.C53.class_certificate
      (x := u) (y := v / 5) (by linear_combination h / 5))
    (F553Real.noRamified ⟨F553Real.pid, F553Real.primary, F553Real.Digits.rational_pow⟩)
