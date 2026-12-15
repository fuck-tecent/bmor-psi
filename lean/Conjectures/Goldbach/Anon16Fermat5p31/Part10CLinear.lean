import Conjectures.Goldbach.Anon16Fermat5p31.Part10Tools
import Conjectures.Goldbach.Anon16Fermat5p31.Part7Class
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearProof
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable00
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable01
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable02
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable03
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable04
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable05
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable06
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable07
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable08
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable09
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable10
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable11
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable12
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable13
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable14
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable15
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable16
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable17
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable18
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable19
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable20
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable21
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable22
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable23
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable24
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable25
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable26
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable27
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable28
import Conjectures.Goldbach.Anon16Fermat5p31.Part10CLinearTable29

namespace Fermat531.CLinear

/-- The tables check 41,200 roots. At a split prime all 31 roots
occur in strictly increasing order. The remaining odd integers have
a proper factor, are 31, or fail the necessary power test. -/
theorem allRows : Good 3 500001 :=
  (join
    (join
      (join
        (join rows3 (join rows12483 rows27363))
        (join (join rows42723 rows58563) (join rows75363 rows92163)))
      (join
        (join (join rows108963 rows125283) (join rows141603 rows158883))
        (join (join rows176643 rows193923) (join rows211203 rows228483))))
    (join
      (join
        (join rows244803 (join rows262563 rows280323))
        (join (join rows298083 rows315363) (join rows332643 rows350403)))
      (join
        (join (join rows368163 rows385923) (join rows403683 rows421923))
        (join (join rows439683 rows457923) (join rows476163 rows494403)))))

end Fermat531.CLinear

noncomputable section
namespace Fermat531.Cert
open NumberField Ideal Fermat531.Certificate
open scoped nonZeroDivisors
variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}

theorem linear_relations (hd : Module.finrank ℚ E = 31) (hb : b^31 = 2)
    (P : (Ideal (𝓞 E))⁰) (hc : Candidate 0 P)
    (hle : absNorm (P : Ideal (𝓞 E)) ≤ 500000)
    (hp : (absNorm (P : Ideal (𝓞 E))).Prime) : Relation P := by
  obtain ⟨hP,hq,h2,p,f,hprime,hm,hn,_,_,_,hpos⟩ := hc
  have hne : p ≠ 2 := by
    rintro rfl
    exact h2 (by simpa [radicand] using hm)
  have h31 : p ≠ 31 := by
    rintro rfl
    exact hq (by simpa using hm)
  rw [hn] at hp hle
  have hf : f = 1 := by
    by_contra h
    exact not_prime_pow h (Nat.prime_iff.mp hp)
  rw [hf,pow_one] at hle hn hpos
  exact CLinear.linearPrincipal CLinear.allRows hd hb hprime hne h31 hle hP hm hn hpos

end Fermat531.Cert
end
