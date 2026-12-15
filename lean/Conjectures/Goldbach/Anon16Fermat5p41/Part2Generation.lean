import Conjectures.Goldbach.Anon16Fermat5p41.Part2Detect
import Conjectures.Goldbach.Anon16Fermat5p41.Part2Class
import Conjectures.Goldbach.Anon16Fermat5p41.Part7Class

noncomputable section
namespace Fermat541.D41
open NumberField Ideal Fermat541.Certificate
open scoped nonZeroDivisors
theorem generation_bound
    (P : (Ideal (𝓞 K))⁰) (h : Obstruction P) (_hc : Candidate 23 P)
    (_hn : absNorm (P : Ideal (𝓞 K)) ≤ 363548397632332245573719167683213496999) :
    absNorm (P : Ideal (𝓞 K)) ≤ 166464 :=
  HalfPlane.least_bound field_degree discr_bound h

end Fermat541.D41
end

noncomputable section
namespace Fermat541.Cert
open NumberField Ideal Fermat541.Certificate
open scoped nonZeroDivisors
theorem generation_bound {E : Type} [Field E] [NumberField E] {b : 𝓞 E}
    (hd : Module.finrank ℚ E = 41) (hb : b^41 = 2)
    (P : (Ideal (𝓞 E))⁰) (h : Obstruction P) (_hc : Candidate 0 P)
    (_hn : absNorm (P : Ideal (𝓞 E)) ≤ 3812081245957204167347081) :
    absNorm (P : Ideal (𝓞 E)) ≤ 166464 :=
  HalfPlane.least_bound hd ((discr_bound hd hb).trans (by norm_num)) h

end Fermat541.Cert
end

