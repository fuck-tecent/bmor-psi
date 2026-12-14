import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/- DSFourierNeg -/
section SourceDSFourierNeg

namespace WangDS.DoubleSieve5LocalFourier
open MeasureTheory Set

theorem integrable_real_neg {f : ℝ → ℝ} (hi : Integrable f) :
    Integrable (fun u => f (-u)) := by
  have hm : MeasurePreserving (fun u : ℝ => -u) (volume : Measure ℝ) (volume : Measure ℝ) :=
    Measure.measurePreserving_neg volume
  exact hm.integrable_comp_of_integrable hi

end WangDS.DoubleSieve5LocalFourier

end SourceDSFourierNeg
