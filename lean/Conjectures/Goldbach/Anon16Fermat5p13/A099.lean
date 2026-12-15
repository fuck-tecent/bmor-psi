import Conjectures.Goldbach.Anon16Fermat5p13.A070
import Conjectures.Goldbach.Anon16Fermat5p13.QClass

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part099.
   The degree-13 generators and identities are verified below formally. -/

namespace Fermat513.UnitCert
open NumberField IsDedekindDomain HeightOneSpectrum Fermat513.C13

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem square_classes (hd : Module.finrank ℚ K = 13) (he : b^13=2)
    (z : K) (hz : z ≠ 0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ v.asIdeal → IsSquare (v.valuation K z))
    (hn : IsSquare (Algebra.norm ℚ z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K),
      SupportedClass b c ∧ z=(u.val:K)*(c:K)*x^2 := by
  have hclass := Fermat513.NormCert.class_one_of_thirteenth_root hd
      (show (b:K)^13=2 by rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,he,map_ofNat])
  exact square_classes_aux hclass hd he z hz hv hn

end Fermat513.UnitCert
