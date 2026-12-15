import Conjectures.Goldbach.Anon16Fermat5p53.LinearLow
import Conjectures.Goldbach.Anon16Fermat5p53.LinearHigh

namespace Fermat553.Cert
open NumberField Ideal Fermat553.Certificate
open Fermat529.Certificate (Relation obstruction_exists)
open scoped nonZeroDivisors

theorem linear_relation {E : Type*} [Field E] [NumberField E]
    (hd : Module.finrank ℚ E = 53) {b : 𝓞 E} (hb : b^53 = 2)
    {P : (Ideal (𝓞 E))⁰} {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h53 : p ≠ 53)
    (hl : p ≤ 152100) (hP : Prime (P:Ideal (𝓞 E))) (hm : (p:𝓞 E) ∈ (P:Ideal (𝓞 E)))
    (hn : absNorm (P:Ideal (𝓞 E)) = p) (hx : Fermat553.Certificate.possible 0 p p) : Relation P := by
  by_cases h : p ≤ 72000
  · exact linear_low hd hb hp h2 h53 h hP hm hn hx
  · exact linear_high hd hb hp h2 h53 (lt_of_not_ge h) hl hP hm hn hx

end Fermat553.Cert
