import Conjectures.Goldbach.Anon16Fermat5p41.Part2Generation
import Conjectures.Goldbach.Anon16Fermat5p41.Part10CHigher
import Conjectures.Goldbach.Anon16Fermat5p41.Part10CLinear
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DHigher
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLinear

noncomputable section
namespace Fermat541.D41
open NumberField Ideal Fermat541.Certificate
open scoped nonZeroDivisors

theorem small_relations
    (P : (Ideal (𝓞 K))⁰) (hc : Candidate 23 P)
    (hle : absNorm (P : Ideal (𝓞 K)) ≤ 166464) : Relation P := by
  rcases small_form hc hle with hp|hn
  · exact linear_relations P hc hle hp
  · exact higher_relations P hc hn

end Fermat541.D41
end

noncomputable section
namespace Fermat541.Cert
open NumberField Ideal Fermat541.Certificate
open scoped nonZeroDivisors
variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}

theorem small_relations (hd : Module.finrank ℚ E = 41) (hb : b^41 = 2)
    (P : (Ideal (𝓞 E))⁰) (hc : Candidate 0 P)
    (hle : absNorm (P : Ideal (𝓞 E)) ≤ 166464) : Relation P := by
  rcases small_form hc hle with hp|hn
  · exact linear_relations hd hb P hc hle hp
  · exact higher_relations hd hb P hc hn

end Fermat541.Cert
end

