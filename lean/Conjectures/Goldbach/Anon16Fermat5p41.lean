import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p41.Part7DCertificate
import Conjectures.Goldbach.Anon16Fermat5p41.Part9Reduction
import Conjectures.Goldbach.Anon16Fermat5p41.Part10Assembly

namespace F541Half.COverlap
open Fermat541.Cert
local instance : Fact (Irreducible c41f) := ⟨F541C41.irreducible_twisted⟩

theorem class_certificate : NoTwo := by
  obtain ⟨b,hb,_⟩ := pure_exists
  exact no_two_of_bounds cd hb (generation_bound cd hb) (small_relations cd hb)

end F541Half.COverlap

namespace Fermat541.D41

theorem class_certificate : NoTwo :=
  no_two_of_bounds generation_bound small_relations

end Fermat541.D41

theorem Conjectures.Goldbach.Anon16Fermat5p41 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^41) := by
  exact Fermat541.of_certificates Fermat541.D41.unit_certificate
    F541Half.COverlap.class_certificate Fermat541.D41.class_certificate
