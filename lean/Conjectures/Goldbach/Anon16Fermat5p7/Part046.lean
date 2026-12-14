import Conjectures.Goldbach.Anon16Fermat5p7.Part044
import Conjectures.Goldbach.Anon16Fermat5p7.Part026
import Conjectures.Goldbach.Anon16Fermat5p7.Part045

namespace Fermat57.DSeptic
open NumberField Polynomial Module Algebra Fermat57.Descent IsDedekindDomain
open scoped NumberField
local instance dprimeGlobal : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩


theorem global_span {x : D7Field} (hn : IsSquare (Algebra.norm ℚ x))
    (hv : ∀ v : HeightOneSpectrum (𝓞 D7Field), ∃ z : D7Field,
      v.valuation D7Field x = v.valuation D7Field z ^ 2) :
    ∃ s : Bits, ∃ y : D7Field, x = ((rep s:𝓞 D7Field):D7Field) * y^2 := by
  let _ := d7_pid
  exact field_span (Fermat57.PID.norm_one_unit_square hn hv)


theorem global_independent {s t : Bits} {z : D7Field}
    (h : ((rep s:𝓞 D7Field):D7Field) = ((rep t:𝓞 D7Field):D7Field) * z^2) :
    s = t := by
  have hsq : IsSquare ((rep t)⁻¹ * rep s) := by
    apply (unit_square_iff _).mp
    refine ⟨z,?_⟩
    have he : (((↑((rep t)⁻¹):𝓞 D7Field):D7Field) * ((rep t:𝓞 D7Field):D7Field)) = 1 := by
      have hmul : (↑((rep t)⁻¹):𝓞 D7Field) * (rep t:𝓞 D7Field) = 1 := Units.inv_mul _
      exact congrArg ((↑) : 𝓞 D7Field → D7Field) hmul
    change (((↑((rep t)⁻¹):𝓞 D7Field):D7Field) * ((rep s:𝓞 D7Field):D7Field)) = z*z
    rw [h, ← mul_assoc, he, one_mul, sq]
  obtain ⟨w,hw⟩ := hsq
  apply rep_independent (z:=w)
  rw [sq,←hw,←mul_assoc,mul_inv_cancel,one_mul]

end Fermat57.DSeptic
