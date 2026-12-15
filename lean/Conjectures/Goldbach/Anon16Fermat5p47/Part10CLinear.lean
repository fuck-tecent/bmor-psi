import Conjectures.Goldbach.Anon16Fermat5p47.Part10CInterval3
import Conjectures.Goldbach.Anon16Fermat5p47.Part10CInterval103
import Conjectures.Goldbach.Anon16Fermat5p47.Part10CInterval32903
import Conjectures.Goldbach.Anon16Fermat5p47.Part10CInterval68103
import Conjectures.Goldbach.Anon16Fermat5p47.Part10CInterval104103

namespace Fermat547.CPack

theorem remainingRows : Good 103 140001 :=
  join (join interval103 interval32903) (join interval68103 interval104103)

end Fermat547.CPack


noncomputable section
namespace Fermat547.Cert
open NumberField Ideal Fermat547.Certificate
open scoped nonZeroDivisors
variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}

theorem linear_relations (rows : CPack.Good 103 140001)
    (hd : Module.finrank ℚ E = 47) (hb : b^47 = 2)
    (P : (Ideal (𝓞 E))⁰) (hc : Candidate 0 P)
    (hle : absNorm (P : Ideal (𝓞 E)) ≤ 140000)
    (hp : (absNorm (P : Ideal (𝓞 E))).Prime) : Relation P := by
  obtain ⟨hP,hq,h2,p,f,hprime,hm,hn,hf,_,_,hpos⟩ := hc
  have hne : p ≠ 2 := by
    rintro rfl
    exact h2 (by simpa [radicand] using hm)
  have h47 : p ≠ 47 := by
    rintro rfl
    exact hq (by simpa using hm)
  rw [hn] at hp hle
  have hf1 : f = 1 := by
    rcases hf with rfl|rfl|rfl
    · rfl
    · exact (not_prime_pow (by decide) (Nat.prime_iff.mp hp)).elim
    · exact (not_prime_pow (by decide) (Nat.prime_iff.mp hp)).elim
  rw [hf1,pow_one] at hle hn hpos
  exact CPack.linearPrincipal (CPack.join CPack.interval3 rows) hd hb hprime hne h47 hle hP hm hn hpos

end Fermat547.Cert
end
