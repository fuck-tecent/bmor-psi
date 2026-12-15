import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p31.Part9Reduction
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLinear
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DHigher
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinear
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CHigher

noncomputable section
namespace Fermat531.D31
open NumberField Ideal Fermat531.Certificate
open scoped nonZeroDivisors

theorem small_relations
    (P : (Ideal (𝓞 K))⁰) (hc : Candidate 18 P)
    (hle : absNorm (P : Ideal (𝓞 K)) ≤ 500000) : Relation P := by
  rcases small_form hc hle with hp|hn
  · exact linear_relations P hc hle hp
  · exact higher_relations P hc hn

end Fermat531.D31
end

noncomputable section
namespace Fermat531.Cert
open NumberField Ideal Fermat531.Certificate
open scoped nonZeroDivisors
variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}

theorem small_relations (hd : Module.finrank ℚ E = 31) (hb : b^31 = 2)
    (P : (Ideal (𝓞 E))⁰) (hc : Candidate 0 P)
    (hle : absNorm (P : Ideal (𝓞 E)) ≤ 500000) : Relation P := by
  rcases small_form hc hle with hp|hn
  · exact linear_relations hd hb P hc hle hp
  · exact higher_relations hd hb P hc hn

end Fermat531.Cert
end

namespace F531Half.COverlap
open Fermat531.Cert
local instance : Fact (Irreducible c31f) := ⟨F531C31.irreducible_twisted⟩

theorem class_certificate : NoTwo := by
  obtain ⟨b,hb,_⟩ := pure_exists
  exact no_two_of_bounds cd hb (generation_bound cd hb) (small_relations cd hb)

end F531Half.COverlap

namespace Fermat531.D31

theorem class_certificate : NoTwo :=
  no_two_of_bounds generation_bound small_relations

end Fermat531.D31

theorem Conjectures.Goldbach.Anon16Fermat5p31 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^31) := by
  exact Fermat531.of_no_two F531Half.COverlap.class_certificate Fermat531.D31.class_certificate
