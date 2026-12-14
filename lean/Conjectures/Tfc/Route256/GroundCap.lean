import Conjectures.Tfc.Route254.TrialAndHolder
import Conjectures.Tfc.Route256.PhysicalGap
import Conjectures.Tfc.Route251.Part4Band
namespace GroundTilt
open TfcRoute251 MeasureTheory
theorem ground_cap {u : X3 → ℝ} (hu : groundFun u) :
    7 * EFun u ≤ 250 * Real.pi ^ 2 * Route256Part02Helpers.capConst := by
  obtain ⟨w,h2,h4,hn,hP,he⟩ := Route254Helpers.exists_admissible_trial_le
  have hmin := hu.2.2.2 w ⟨h2,h4,hn,hP⟩
  change 7 * EFun w / (250 * Real.pi ^ 2) < 431 / 10000 at he
  have hb := (div_lt_iff₀ (by positivity : 0 < 250 * Real.pi ^ 2)).mp he
  have hc : (431:ℝ)/10000 ≤ Route256Part02Helpers.capConst := by norm_num [Route256Part02Helpers.capConst]
  linarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 250 * Real.pi ^ 2)]
end GroundTilt
