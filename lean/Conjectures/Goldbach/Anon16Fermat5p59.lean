import Conjectures.Goldbach.Anon16Fermat5p59.Part2Factors
import Conjectures.Goldbach.Anon16Fermat5p59.Part3Primary
import Conjectures.Goldbach.Anon16Fermat5p59.Part8Dyadic
import Conjectures.Goldbach.Anon16Fermat5p59.Part9Class
import Conjectures.Goldbach.Anon16Fermat5p59.Part10Tests

/- The two branches follow the verified exponents 37 and 43.
   The finite tests in the ordinary branch are the four elements
   of section 9.2 of the manuscript on signature (5,5,59). -/
namespace F559Curve
local instance : Fact (Irreducible f) := ⟨irr⟩

theorem c59 {x y : ℚ} (h : 5*y^2 = 4*x^59+1) : x = 1 := by
  by_contra hx
  obtain ⟨k,d,hs⟩ := start_exists h hx
  obtain ⟨P,hns,hd⟩ := terminal hs
  obtain ⟨hv,hw,hu⟩ := reciprocity odd_class P.value P.ne P.support P.norm
  obtain ⟨zi,hi⟩ := LocalTests.excludeInf
  obtain ⟨zo,ho⟩ := LocalTests.excludeV
  obtain ⟨zt,ht⟩ := LocalTests.excludeW
  rcases hd with hd|hd
  · exact hns (unramified_square odd_class _ P.ne P.norm (hu hd) hd)
  have hf (hh : IsSquare (loc P.value / loc (if k = 1 then zOne else zTwo))) : False := by
    split at hh
    · exact ho (transfer P.ne zo hh hv)
    · exact ht (transfer P.ne zt hh hw)
  cases d with
  | pole => exact hi (transfer P.ne zi hd hv)
  | pos => exact hf hd
  | neg => exact hf hd

end F559Curve

namespace F559Real

theorem ramified : Fermat559.NoRamified :=
  Fermat559.from_D_integral (noWitness ⟨places_exist, class59, factorize, primary_test, force_rows⟩)

end F559Real

theorem Conjectures.Goldbach.Anon16Fermat5p59 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^59) := by
  exact Fermat559.from_C59_and_branch
    (fun u v h => F559Curve.c59 (x := u) (y := v / 5) (by linear_combination h / 5))
    F559Real.ramified
