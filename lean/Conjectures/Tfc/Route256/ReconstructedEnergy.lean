import Conjectures.Tfc.Route256.ReconstructedMass
namespace GroundTilt
open MeasureTheory TfcRoute251
theorem potential_poly (c : Fin 5 → ℝ) (h : Route256Part02Helpers.legalFun c) (x : X3) :
    potentialFun (fun z => amplitude c z ^ 2) x = amplitude c x + amplitude c x ^ 5 := by
  let t := tpFun x
  have he : Route256Part02Helpers.YYFun c t + vI t ^ 4 * Route256Part02Helpers.YYFun c t ^ 5 =
      field 5 c t := Route256Part02Helpers.phiV_inv _ _
  change _ + vI (tpFun x) ^ 4 * _ = field 5 c (tpFun x) at he
  rw [v_tp] at he
  rw [reconstructed_potential c h,←he]
  unfold amplitude
  dsimp only [t]
  ring
theorem reconstructed_energy (c : Fin 5 → ℝ) (h : Route256Part02Helpers.legalFun c) :
    let u := fun z => amplitude c z ^ 2
    TfcRoute251.PFun u = 0 ∧ TfcRoute251.EFun u = Route256Part02Helpers.AFun c / 7 := by
  dsimp only
  have eqD : DFun (fun z => amplitude c z ^ 2) = Route256Part02Helpers.AFun c + Route256Part02Helpers.BFun c := by
    have hp (x : X3) : potentialFun (fun z => amplitude c z ^ 2) x * |amplitude c x ^ 2| ^ ((3 : ℝ)/2) =
        amplitude c x ^ 4 + amplitude c x ^ 8 := by
      have hv : 0 ≤ vfFun x := (vfFun_eq_vFun x).symm ▸ (vFun_pos x).le
      have hz : 0 ≤ amplitude c x := mul_nonneg hv (yy_nonnegative c h _)
      rw [potential_poly c h,abs_of_nonneg (sq_nonneg _),←Real.rpow_natCast (amplitude c x) 2,←Real.rpow_mul hz]
      norm_num
      ring
    unfold DFun
    simp_rw [hp]
    rw [integral_add (amplitude_moments c 1).1 (amplitude_moments c 5).1]
    have e1 := (amplitude_moments c 1).2
    simp only [pow_one] at e1
    exact congrArg₂ (· + ·) e1 (amplitude_moments c 5).2
  unfold TfcRoute251.PFun TfcRoute251.EFun TfcRoute251.CFun
  rw [eqD,(two_masses c).1,(two_masses c).2,h.2.2.2]
  constructor <;> ring
end GroundTilt
