import Conjectures.Goldbach.Anon16Fermat5p53.HighRows00
import Conjectures.Goldbach.Anon16Fermat5p53.HighRows01
import Conjectures.Goldbach.Anon16Fermat5p53.HighRows02
import Conjectures.Goldbach.Anon16Fermat5p53.HighRows03
import Conjectures.Goldbach.Anon16Fermat5p53.HighRows04
import Conjectures.Goldbach.Anon16Fermat5p53.HighRows05
import Conjectures.Goldbach.Anon16Fermat5p53.HighRows06
import Conjectures.Goldbach.Anon16Fermat5p53.HighRows07
import Conjectures.Goldbach.Anon16Fermat5p53.HighRows08
import Conjectures.Goldbach.Anon16Fermat5p53.HighRows09
import Conjectures.Goldbach.Anon16Fermat5p53.HighRows10
import Conjectures.Goldbach.Anon16Fermat5p53.HighRows11
import Conjectures.Goldbach.Anon16Fermat5p53.HighRows12
import Conjectures.Goldbach.Anon16Fermat5p53.HighRows13
import Conjectures.Goldbach.Anon16Fermat5p53.Candidates

namespace Fermat553.CPack

/-- The tables cover every odd integer in the half-open interval.
The generator pairs were obtained by factoring norms of sparse polynomials
over smaller primes and reducing by units. Each pair is checked by batch.
At 91373, 104729 and 151051 the records list all 53 roots in order. -/
theorem highRows : Good 72001 152101 :=
  join
    (join
      (join high72001 (join high77601 high83601))
      (join (join high89601 high94801) (join high100801 high106401)))
    (join
      (join high112401 (join high118401 high124401))
      (join (join high130401 high136401) (join high142401 high148801)))

end Fermat553.CPack

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/
namespace Fermat553.Cert
open NumberField Ideal Fermat553.Certificate
open Fermat529.Certificate (Relation obstruction_exists)
open scoped nonZeroDivisors

theorem linear_high {E : Type*} [Field E] [NumberField E]
    (hd : Module.finrank ℚ E = 53) {b : 𝓞 E} (hb : b^53 = 2)
    {P : (Ideal (𝓞 E))⁰} {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h53 : p ≠ 53)
    (hlo : 72000 < p) (hl : p ≤ 152100) (hP : Prime (P:Ideal (𝓞 E))) (hm : (p:𝓞 E) ∈ (P:Ideal (𝓞 E)))
    (hn : absNorm (P:Ideal (𝓞 E)) = p) (hx : Fermat553.Certificate.possible 0 p p) : Relation P := by
  have ho : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  exact CPack.linearPrincipal (CPack.highRows p hlo (Nat.lt_succ_of_le hl) ho)
    hd hb hp h2 h53 hl hP hm hn hx

end Fermat553.Cert
