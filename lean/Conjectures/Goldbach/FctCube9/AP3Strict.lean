import Conjectures.Goldbach.FctCube9.AP3Pass
import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID

namespace FctCube9
open NumberField Algebra IsCyclotomicExtension IsCyclotomicExtension.Rat

theorem norm_cube_param (a b c : ℤ) (hodd : (a+b) % 2 = 1)
    (hab : IsCoprime a b) (hc : IsCoprime c 12)
    (hN : a^2+3*b^2=c^3) :
    ∃ r s : ℤ, a = r*(r^2-9*s^2) ∧ b = 3*s*(r^2-s^2) ∧ c = r^2+3*s^2 := by
  let F := CyclotomicField 3 ℚ
  let _ : IsCyclotomicExtension {3} ℚ F := CyclotomicField.isCyclotomicExtension 3 ℚ
  let _ : NumberField F := IsCyclotomicExtension.numberField {3} ℚ _
  let _ : IsPrincipalIdealRing (𝓞 F) := three_pid F
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let hζ := IsCyclotomicExtension.zeta_spec 3 ℚ F
  let η := (IsPrimitiveRoot.isUnit (hζ.toInteger_isPrimitiveRoot) (by decide)).unit
  have hw : (η:𝓞 F)^2+(η:𝓞 F)+1=0 := Three.eta_sq_add_eta_add_one hζ
  have hs := eisenstein_surj_integral (η:𝓞 F) hw (isIntegralClosure_adjoin_singleton_of_prime hζ)
  have hu := eisenstein_units η (fun u => Three.Units.mem hζ u)
  exact norm_cube_param_generic (η:𝓞 F) hw hs hu a b c hodd hab hc hN

end FctCube9

