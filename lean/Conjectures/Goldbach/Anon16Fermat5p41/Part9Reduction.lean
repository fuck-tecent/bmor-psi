import Conjectures.Goldbach.Anon16Fermat5p41.Part9Arithmetic
import Conjectures.Goldbach.Anon16Fermat5p41.Part9Ordinary
import Conjectures.Goldbach.Anon16Fermat5p41.Part9Ramified
import Conjectures.Goldbach.Anon16Fermat5p41.Part7CFive
import Conjectures.Goldbach.Anon16Fermat5p41.Part7Count


/- The two field hypotheses only concern ideal classes of order dividing two.
   The descent adapts the verified exponent-eleven and exponent-thirteen proofs
   and the exponent-31 construction to four coefficients at infinity. -/
namespace F541Half.COverlap
open NumberField Fermat541.C41 Fermat541.UnitCert
local instance : Fact (Irreducible c41f) := ⟨F541C41.irreducible_twisted⟩

def NoTwo : Prop := ∀ c : ClassGroup (𝓞 T), c^2 = 1 → c = 1

theorem ordinary (hc : NoTwo) {x y : ℚ} (hy : 5*y^2=4*x^41+1) : x=1 := by
  apply c41 _ hy
  intro b hb
  exact profile (prime_root cd hb) hb (classify hc cd hb) (pivots cd b hb)

end F541Half.COverlap

theorem Fermat541.of_certificates (data : Fermat541.D41.UnitData)
    (hC : F541Half.COverlap.NoTwo) (hD : Fermat541.D41.NoTwo) :
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^41 := by
  intro x y z hg hne he
  by_cases h5 : (5 : ℤ) ∣ x+y
  · exact Fermat541.noRamified (F541D.noD41 data hD) hg hne he h5
  · exact Fermat541.noUnramified (fun _ _ h => F541Half.COverlap.ordinary hC h) hg hne he h5

