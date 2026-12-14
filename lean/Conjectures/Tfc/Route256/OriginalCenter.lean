import Conjectures.Tfc.Route256.OriginalGround
import Conjectures.Tfc.Route256.BoundedCenter
import Conjectures.Tfc.Route256.CenterReduction
import Conjectures.Tfc.Tf000.OriginalRearrangement
import Conjectures.Tfc.Tf004.SolutionRegularity
namespace GroundTilt
open MeasureTheory TfcRoute251 TfcTf000
theorem original_center : canCenter := by
  intro u hu
  have horg := (ground_bridge u).2 hu
  obtain ⟨hw,hrep,a,ha⟩ := OriginalRearrangement.original_ground_rearrangement horg
  obtain ⟨f,hf,_,hpoint⟩ := hrep.target_radial
  exact ⟨_,(ground_bridge _).1 hw,bounded_center (hw.isSolution.memLp_top params_ok) hf hpoint,a,ha⟩
end GroundTilt
