import Conjectures.Tfc.Route256.ReconstructedMass
import Conjectures.Tfc.Route251.Part4Positivity
namespace GroundTilt
open TfcRoute251 MeasureTheory
theorem field_polynomial (c : Fin 5 → ℝ) (x : X3) :
    vfFun x * field 5 c (tpFun x) = phi (amplitude c x) := by
  unfold phi
  let t := tpFun x
  have he : Route256Part02Helpers.YYFun c t + vI t ^ 4 * Route256Part02Helpers.YYFun c t ^ 5 =
      field 5 c t := Route256Part02Helpers.phiV_inv _ _
  change _ + vI (tpFun x) ^ 4 * _ = field 5 c (tpFun x) at he
  rw [v_tp] at he
  rw [←he]
  unfold amplitude
  dsimp only [t]
  ring
theorem ground_eq_reconstruction {u : X3 → ℝ} (hu : groundFun u) (c : Fin 5 → ℝ)
    (he : embedFun u (field 5 c)) : u =ᵐ[volume] fun x => amplitude c x ^ 2 := by
  filter_upwards [ground_pos_ae hu,hu.2.2.1,he] with x hup hELu hx
  have hphi_u : phi ((u x) ^ ((1 : ℝ) / 2)) = potentialFun u x := by
    unfold phi
    have hrt : 0 < (u x) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hup _
    have h1 : ((u x) ^ ((1 : ℝ) / 2)) ^ 5 = (u x) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hup.le]; congr 1; norm_num
    rw [h1]
    have h2 : ((u x) ^ ((1 : ℝ) / 2) + (u x) ^ ((5 : ℝ) / 2)) * (u x) ^ ((1 : ℝ) / 2) =
        u x + (u x) ^ ((4 : ℝ) - 1) := by
      rw [add_mul, ← Real.rpow_add hup, ← Real.rpow_add hup]
      congr 1
      · rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
      · congr 1; norm_num
    have h3 : potentialFun u x * (u x) ^ (((3 : ℝ) / 2) - 1) = potentialFun u x * (u x) ^ ((1 : ℝ) / 2) := by
      congr 2; norm_num
    rw [h3] at hELu
    exact mul_right_cancel₀ hrt.ne' (h2.trans hELu)
  have hrt := phi_strictMono.injective (hphi_u.trans (hx.trans (field_polynomial c x)))
  calc u x = ((u x)^((1:ℝ)/2))^(2:ℕ) := by
         rw [← Real.rpow_natCast _ 2,←Real.rpow_mul hup.le]
         norm_num
       _ = _ := congrArg (fun a : ℝ => a^2) hrt
end GroundTilt
