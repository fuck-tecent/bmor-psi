import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p47.Part7DPivots
import Conjectures.Goldbach.Anon16Fermat5p47.Part9Reduction
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLinear
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DHigher
import Conjectures.Goldbach.Anon16Fermat5p47.Part10CLinear
import Conjectures.Goldbach.Anon16Fermat5p47.Part10CHigher

noncomputable section
namespace Fermat547.D47
open NumberField Ideal Fermat547.Certificate
open scoped nonZeroDivisors

theorem small_relations (d : Fermat547.DLinearCert.Covered 3 300001)
    (q : Fermat547.DLinearCert.High 281 (281^2))
    (P : (Ideal (𝓞 K))⁰) (hc : Candidate 26 P)
    (hle : absNorm (P : Ideal (𝓞 K)) ≤ 300000) : Relation P := by
  rcases small_form hc hle with hp|hn
  · exact linear_relations d P hc hle hp
  · exact higher_relations q P hc hn

end Fermat547.D47
end

noncomputable section
namespace Fermat547.Cert
open NumberField Ideal Fermat547.Certificate
open scoped nonZeroDivisors
variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}

theorem small_relations (c : Fermat547.CPack.Good 103 140001)
    (hd : Module.finrank ℚ E = 47) (hb : b^47 = 2)
    (P : (Ideal (𝓞 E))⁰) (hc : Candidate 0 P)
    (hle : absNorm (P : Ideal (𝓞 E)) ≤ 140000) : Relation P := by
  rcases small_form hc (hle.trans (by decide)) with hp|hn
  · exact linear_relations c hd hb P hc hle hp
  · exact higher_relations hd hb P hc hn

end Fermat547.Cert
end

namespace F547Half.COverlap
open Fermat547.Cert
local instance : Fact (Irreducible c47f) := ⟨F547C47.irreducible_twisted⟩

theorem class_certificate (c : Fermat547.CPack.Good 103 140001) : NoTwo := by
  obtain ⟨b,hb,_⟩ := pure_exists
  exact no_two_of_bounds cd hb (generation_bound cd hb) (small_relations c cd hb)

end F547Half.COverlap

namespace Fermat547.D47

theorem class_certificate (d : Fermat547.DLinearCert.Covered 3 300001)
    (q : Fermat547.DLinearCert.High 281 (281^2)) : NoTwo :=
  no_two_of_bounds generation_bound (small_relations d q)

end Fermat547.D47

/-- The signed primitive equation follows from four independent arithmetic certificates. -/
theorem Fermat547.of_tables (u : Fermat547.D47.LocalData)
    (c : Fermat547.CPack.Good 103 140001)
    (d : Fermat547.DLinearCert.Covered 3 300001)
    (q : Fermat547.DLinearCert.High 281 (281^2)) :
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^47 :=
  Fermat547.of_certificates u (F547Half.COverlap.class_certificate c)
    (Fermat547.D47.class_certificate d q)

theorem Conjectures.Goldbach.Anon16Fermat5p47 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^47) := by
  exact Fermat547.of_tables Fermat547.D47.pivots Fermat547.CPack.remainingRows
    Fermat547.DLinearCert.linear_coverage Fermat547.DLinearCert.high281
