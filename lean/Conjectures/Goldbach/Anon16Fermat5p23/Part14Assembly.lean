import Conjectures.Goldbach.Anon16Fermat5p23.Part10Assembly
import Conjectures.Goldbach.Anon16Fermat5p23.Part14Linear

/- The two tables certify every possible degree-one obstruction
   left by the analytic bound and the small prime certificates. -/
open Fermat523.Pack F523Half.COverlap Fermat523.C23
local instance : Fact (Irreducible c23f) := ⟨F523C23.irreducible_twisted⟩

theorem Fermat523.of_coverage (hC : Covered 0 139 19401) (hD : Covered 14 139 51101) :
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^23 := by
  obtain ⟨b,hb,_⟩ := pure_exists
  exact Fermat523.of_no_two
    (Fermat523.Cert.no_two_of_linear cd hb (linear (Or.inl rfl) hC))
    (Fermat523.D23.no_two_of_linear (linear (Or.inr rfl) hD))
