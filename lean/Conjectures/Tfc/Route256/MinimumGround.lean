import Conjectures.Tfc.Route256.SetStationarity
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Conjectures.Tfc.Tf000.ConstraintConsequences
namespace GroundTilt
open MeasureTheory TfcRoute251 RedRadius
theorem ground_of_minimum {u : X3 → ℝ} (hu : admissibleFun u) (hn : ∀ᵐ x ∂volume, 0 ≤ u x)
    (he : TfcRoute251.EFun u = minimumEnergy) : groundFun u := by
  refine ⟨hu,hn,?_,fun w hw => he.trans_le (minimumEnergy_le hw)⟩
  have h2 := integrable_sq_of_memLp hu.1
  have h4 : Integrable (fun x => |u x|^(4:ℕ)) volume := by
    simpa only [Real.rpow_ofNat] using (integrable_rpow_of_memLp (q := 4) (by norm_num) hu.2.1)
  have hD : Integrable (fun x => potentialFun u x*density u x) volume := ((admissible_iff _).mpr hu).outer_integrable params_ok
  have hae : (fun x => |u x|^2 + |u x|^(4:ℕ)) =ᵐ[volume] (fun x => potentialFun u x*density u x) := by
    apply (h2.add h4).ae_eq_of_forall_setIntegral_eq _ _ hD
    intro s hs _
    simp only [Pi.add_apply]
    rw [integral_add h2.integrableOn h4.integrableOn]
    exact stationarity_on_set hu he hs
  filter_upwards [hn,hae] with x hy hx
  change |u x|^2 + |u x|^(4:ℕ) = potentialFun u x * |u x|^((3:ℝ)/2) at hx
  rw [abs_of_nonneg hy] at hx
  by_cases hzero : u x = 0
  · simp [hzero,Real.zero_rpow]
    <;> norm_num
  · have hhalf : (u x)^((3:ℝ)/2) = u x * (u x)^((3:ℝ)/2-1) := by
      conv_rhs => lhs; rw [←Real.rpow_one (u x)]
      rw [←Real.rpow_add (lt_of_le_of_ne hy (Ne.symm hzero))]
      congr 1; ring
    rw [hhalf] at hx
    rw [show (4:ℝ)-1=3 from by norm_num,Real.rpow_ofNat]
    apply mul_left_cancel₀ hzero
    linarith only [hx]
end GroundTilt
