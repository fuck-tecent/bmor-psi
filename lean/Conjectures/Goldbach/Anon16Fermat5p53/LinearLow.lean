import Conjectures.Goldbach.Anon16Fermat5p53.LowRows00
import Conjectures.Goldbach.Anon16Fermat5p53.LowRows01
import Conjectures.Goldbach.Anon16Fermat5p53.LowRows02
import Conjectures.Goldbach.Anon16Fermat5p53.LowRows03
import Conjectures.Goldbach.Anon16Fermat5p53.LowRows04
import Conjectures.Goldbach.Anon16Fermat5p53.LowRows05
import Conjectures.Goldbach.Anon16Fermat5p53.LowRows06
import Conjectures.Goldbach.Anon16Fermat5p53.LowRows07
import Conjectures.Goldbach.Anon16Fermat5p53.LowRows08
import Conjectures.Goldbach.Anon16Fermat5p53.LowRows09
import Conjectures.Goldbach.Anon16Fermat5p53.LowRows10
import Conjectures.Goldbach.Anon16Fermat5p53.LowRows11
import Conjectures.Goldbach.Anon16Fermat5p53.LowRows12
import Conjectures.Goldbach.Anon16Fermat5p53.Candidates

namespace Fermat553.CPack

/-- Each nonempty prime record encodes a generator and its cofactor
in ℤ[X] modulo X^53 − 2. The batches check the product, the residue
root and the exclusions at 53 and at primes with no linear factor. -/
theorem lowRows : Good 3 72001 :=
  join
    (join (join low3 (join low4403 low9203))
      (join low14403 (join low19603 low25203)))
    (join (join low30803 (join low36403 low42003))
      (join (join low48003 low54003) (join low60003 low66403)))

end Fermat553.CPack

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/
namespace Fermat553.Cert
open NumberField Ideal Fermat553.Certificate
open Fermat529.Certificate (Relation obstruction_exists)
open scoped nonZeroDivisors

theorem linear_low {E : Type*} [Field E] [NumberField E]
    (hd : Module.finrank ℚ E = 53) {b : 𝓞 E} (hb : b^53 = 2)
    {P : (Ideal (𝓞 E))⁰} {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h53 : p ≠ 53)
    (hl : p ≤ 72000) (hP : Prime (P:Ideal (𝓞 E))) (hm : (p:𝓞 E) ∈ (P:Ideal (𝓞 E)))
    (hn : absNorm (P:Ideal (𝓞 E)) = p) (hx : Fermat553.Certificate.possible 0 p p) : Relation P := by
  have hmin := hp.two_le
  have ho : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  exact CPack.linearPrincipal (CPack.lowRows p (by omega) (by omega) ho)
    hd hb hp h2 h53 (by omega) hP hm hn hx

end Fermat553.Cert
