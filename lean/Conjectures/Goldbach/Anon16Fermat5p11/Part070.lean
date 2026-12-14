import Conjectures.Goldbach.Anon16Fermat5p11.Part062
import Conjectures.Goldbach.Anon16Fermat5p11.Part055

namespace Fermat511.NormCert
open NumberField
variable {K : Type*} [Field K] [NumberField K]

theorem class_one_of_eleventh_root (hd : Module.finrank ℚ K = 11)
    {x : K} (hx : x^11=2) : NumberField.classNumber K = 1 := by
  obtain ⟨pb,hpd,hpg⟩ := has_power_basis hd hx
  let b : 𝓞 K := ⟨x,integral_generator hx⟩
  have hb : b^11 = 2 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,
      map_pow,map_ofNat]
    exact hx
  exact class_one_general pb hpd b hpg hb

theorem class_one_of_twist (hd : Module.finrank ℚ K = 11)
    {x : K} (hx : x^11 = -(5^11/4)) : NumberField.classNumber K = 1 :=
  class_one_of_eleventh_root hd (twist_to_pure hx)

theorem pid_of_twist (hd : Module.finrank ℚ K = 11)
    {x : K} (hx : x^11 = -(5^11/4)) : IsPrincipalIdealRing (𝓞 K) :=
  NumberField.classNumber_eq_one_iff.mp (class_one_of_twist hd hx)

end Fermat511.NormCert
