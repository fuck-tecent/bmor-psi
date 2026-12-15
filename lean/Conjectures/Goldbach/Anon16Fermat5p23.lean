import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p23.Part14Assembly
import Conjectures.Goldbach.Anon16Fermat5p23.Part13CFull
import Conjectures.Goldbach.Anon16Fermat5p23.Part13DFull

/- Primitive signed signature (5,5,23). The two curve maps follow
   Dahmen–Siksek and Stoll. The local descent adapts Anon16Fermat5p11.
   Analytic detection and the packed norm checks build on the verified
   exponent 29 and 43 modules. PARI supplies candidate vectors only. -/

theorem Conjectures.Goldbach.Anon16Fermat5p23 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^23) := by
  exact Fermat523.of_coverage Fermat523.Pack.coverC Fermat523.Pack.coverD
