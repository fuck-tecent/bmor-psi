import Conjectures.Tfc.Route256.DensityRoot
namespace GroundTilt
open TfcRoute251 RedRadius TfcTf000 MeasureTheory
theorem density_Lp {u : X3 → ℝ} {r : ℝ} (hr : 0 < r) (hu : MemLp u (ENNReal.ofReal ((3/2)*r)) volume) :
    MemLp (density u) (ENNReal.ofReal r) volume := by
  have hi := integrable_rpow_of_memLp (show 0 < (3/2:ℝ)*r by positivity) hu
  apply memLp_of_integrable_rpow hr ((continuous_abs.comp_aestronglyMeasurable hu.aestronglyMeasurable).aemeasurable.pow_const ((3:ℝ)/2)).aestronglyMeasurable
  apply hi.congr
  filter_upwards with x
  change |u x|^((3/2:ℝ)*r) = |density u x|^r
  rw [density,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),←Real.rpow_mul (abs_nonneg _)]
theorem root_Lp {f : X3 → ℝ} (hn : ∀ x, 0 ≤ f x) {r : ℝ} (hr : 0 < r)
    (hf : MemLp f (ENNReal.ofReal ((2/3)*r)) volume) : MemLp (rootProfile f) (ENNReal.ofReal r) volume := by
  have hi := integrable_rpow_of_memLp (show 0 < (2/3:ℝ)*r by positivity) hf
  apply memLp_of_integrable_rpow hr (hf.aestronglyMeasurable.aemeasurable.pow_const ((2:ℝ)/3)).aestronglyMeasurable
  apply hi.congr
  filter_upwards with x
  change |f x|^((2/3:ℝ)*r) = |rootProfile f x|^r
  rw [rootProfile,abs_of_nonneg (Real.rpow_nonneg (hn x) _),abs_of_nonneg (hn x),←Real.rpow_mul (hn x)]
theorem source_cost (u : X3 → ℝ) : TfcRoute251.CFun u =
    localLq (4/3) (density u)/2 + localLq (8/3) (density u)/4 := by
  rw [density_moment,density_moment]
  norm_num
  simp [TfcRoute251.CFun,localLq,absPow,lebesgue]
end GroundTilt
