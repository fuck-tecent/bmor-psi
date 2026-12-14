import Conjectures.Tfc.Route256.OriginalGround
import Conjectures.Tfc.RedRadiusCompactGraph.Basic
namespace GroundTilt
open TfcRoute251 RedRadius MeasureTheory
noncomputable def density (u : X3 → ℝ) := fun x => |u x|^((3:ℝ)/2)
theorem density_mem {u : X3 → ℝ} (h2 : MemLp u 2 volume) (h4 : MemLp u (ENNReal.ofReal 4) volume) :
    MemLp (density u) tHLS μ := by
  rw [tHLS_eq]
  apply memLp_of_integrable_rpow (by norm_num) ((continuous_abs.comp_aestronglyMeasurable h2.aestronglyMeasurable).aemeasurable.pow_const ((3:ℝ)/2)).aestronglyMeasurable
  apply (integrable_rpow_between (r := (9/4:ℝ)) (by norm_num) (by norm_num) h2 h4).congr
  filter_upwards with x
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),←Real.rpow_mul (abs_nonneg _)]
  norm_num
theorem density_pair (u : X3 → ℝ) : TfcRoute251.DFun u = pair (density u) (density u) := by
  unfold TfcRoute251.DFun RedRadius.pair
  apply integral_congr_ae
  exact ae_of_all _ fun x => mul_comm _ _
theorem norm_density {u : X3 → ℝ} (h2 : MemLp u 2 volume) (h4 : MemLp u (ENNReal.ofReal 4) volume) :
    normT (density u) = (∫ x : X3, |u x|^(9/4:ℝ))^(2/3:ℝ) := by
  rw [normT_eq_integral (density_mem h2 h4)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  dsimp [density]
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),←Real.rpow_mul (abs_nonneg _)]
  norm_num
end GroundTilt
