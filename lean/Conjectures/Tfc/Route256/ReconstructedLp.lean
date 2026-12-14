import Conjectures.Tfc.Route256.ReconstructedMass
namespace GroundTilt
open TfcRoute251 MeasureTheory
theorem reconstructed_lp (c : Fin 5 → ℝ) :
    let u := fun z => amplitude c z ^ 2
    MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal 4) volume := by
  dsimp only
  have hc : Continuous (amplitude c) := Route254Helpers.continuous_vfFun.mul
    ((Route256Part02Helpers.continuous_YY_t c).comp Route254Helpers.continuous_tpFun)
  have hm := (hc.pow 2).aestronglyMeasurable (μ := (volume : Measure X3))
  constructor
  · apply (memLp_two_iff_integrable_sq hm).mpr
    change Integrable (fun x : X3 => (amplitude c x ^ 2)^2)
    simp_rw [←pow_mul]
    exact (amplitude_moments c 1).1
  · apply (integrable_norm_rpow_iff hm (by norm_num) (by simp)).mp
    have hab (x : X3) : ‖amplitude c x ^ 2‖ = amplitude c x ^ 2 := abs_of_nonneg (sq_nonneg _)
    change Integrable (fun x : X3 => ‖amplitude c x ^ 2‖ ^ (ENNReal.ofReal 4).toReal)
    simp_rw [hab]
    norm_num only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 4),Real.rpow_ofNat,←pow_mul]
    exact (amplitude_moments c 5).1
end GroundTilt
