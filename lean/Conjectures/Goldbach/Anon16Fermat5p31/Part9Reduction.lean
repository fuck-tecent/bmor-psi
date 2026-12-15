import Conjectures.Goldbach.Anon16Fermat5p31.Part9Arithmetic
import Conjectures.Goldbach.Anon16Fermat5p31.Part9Ordinary
import Conjectures.Goldbach.Anon16Fermat5p31.Part9Ramified
import Conjectures.Goldbach.Anon16Fermat5p31.Part7CFive
import Conjectures.Goldbach.Anon16Fermat5p31.Part7Count


/- The two field hypotheses only concern ideal classes of order dividing two.
   The descent adapts the verified exponent-eleven and exponent-thirteen proofs
   and the local exponent-twenty-nine draft to eleven coefficients at infinity. -/
namespace F531Half.COverlap
open NumberField Fermat531.C31 Fermat531.UnitCert
local instance : Fact (Irreducible c31f) := ⟨F531C31.irreducible_twisted⟩

def NoTwo : Prop := ∀ c : ClassGroup (𝓞 T), c^2 = 1 → c = 1

theorem ordinary (hc : NoTwo) {x y : ℚ} (hy : 5*y^2=4*x^31+1) : x=1 := by
  apply c31 _ hy
  intro b hb
  exact profile (prime_root cd hb) hb (classify hc cd hb) (pivots cd b hb)

end F531Half.COverlap

theorem Fermat531.of_no_two
    (hC : F531Half.COverlap.NoTwo) (hD : Fermat531.D31.NoTwo) :
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^31 := by
  intro x y z hg hne he
  by_cases h5 : (5 : ℤ) ∣ x+y
  · exact Fermat531.noRamified (F531D.noD31 hD) hg hne he h5
  · exact Fermat531.noUnramified (fun _ _ h => F531Half.COverlap.ordinary hC h) hg hne he h5

