import Conjectures.Tfc.Route256.ReconstructedLp
import Conjectures.Tfc.Route256.ReconstructedEnergy
import Conjectures.Tfc.Route256.ReconstructedNonzero
namespace GroundTilt
open TfcRoute251 MeasureTheory Set
theorem reconstructed_admissible (c : Fin 5 → ℝ) (h : Route256Part02Helpers.legalFun c) :
    admissibleFun (fun x => amplitude c x^2) :=
  ⟨(reconstructed_lp c).1,(reconstructed_lp c).2,reconstructed_nonzero c h,(reconstructed_energy c h).1⟩
theorem reconstructed_ground_of_min (c : Fin 5 → ℝ) (h : Route256Part02Helpers.legalFun c)
    (hm : ∀ w, admissibleFun w → Route256Part02Helpers.AFun c/7 ≤ TfcRoute251.EFun w) :
    groundFun (fun x => amplitude c x^2) := by
  refine ⟨reconstructed_admissible c h,ae_of_all _ (fun x => sq_nonneg _),ae_of_all _ ?_,?_⟩
  · intro x
    have hv : 0 ≤ vfFun x := (vfFun_eq_vFun x).symm ▸ (vFun_pos x).le
    have hz : 0 ≤ amplitude c x := mul_nonneg hv (yy_nonnegative c h _)
    rw [potential_poly c h]
    dsimp only
    rw [←Real.rpow_natCast (amplitude c x) 2,←Real.rpow_mul hz,←Real.rpow_mul hz]
    norm_num
    ring
  · rw [(reconstructed_energy c h).2]
    exact hm
end GroundTilt
