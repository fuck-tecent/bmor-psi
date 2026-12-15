import Conjectures.Goldbach.Anon16Fermat5p41.Part10Tools
import Conjectures.Goldbach.Anon16Fermat5p41.Part7Class
import Conjectures.Goldbach.Anon16Fermat5p41.Part10CLProof
import Conjectures.Goldbach.Anon16Fermat5p41.Part10CLCoverage

/- The witness for (p, b - r) comes from applying PARI/GP bnfisprincipal
to that ideal in the field defined by X^41 - 2. For a generator g we
take h = p/g and encode the coefficients of g and the floors of those
of h divided by p. The leading coefficient of h modulo p determines
all remaining residues via the geometric sum.

The tables cover every odd integer in [3, 166465). A proper divisor,
the prime 41, or a failed power test excludes each omitted case.
For the other 14828 primes the checker verifies 15108 witnesses,
including all 41 distinct roots at each of the seven split primes. -/

noncomputable section
namespace Fermat541.Cert
open NumberField Ideal Fermat541.Certificate
open scoped nonZeroDivisors
variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}

theorem linear_relations (hd : Module.finrank ℚ E = 41) (hb : b^41 = 2)
    (P : (Ideal (𝓞 E))⁰) (hc : Candidate 0 P)
    (hle : absNorm (P : Ideal (𝓞 E)) ≤ 166464)
    (hp : (absNorm (P : Ideal (𝓞 E))).Prime) : Relation P := by
  obtain ⟨hP,h41,h2,p,f,hprime,hm,hn,_,_,_,hpos⟩ := hc
  rw [hn] at hp
  have hf := Nat.Prime.eq_one_of_pow hp
  subst f
  rw [pow_one] at hn hpos
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact h2 (by simpa [radicand] using hm)
  have hp41 : p ≠ 41 := by
    rintro rfl
    exact h41 (by simpa using hm)
  exact CLinearPack.linearPrincipal CLinearPack.allRows hd hb hprime hp2 hp41
    (hn ▸ hle) hP hm hn hpos

end Fermat541.Cert
end
