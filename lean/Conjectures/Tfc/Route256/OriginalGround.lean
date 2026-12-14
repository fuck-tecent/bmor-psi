import Conjectures.Tfc.Tf000.Definitions
import Conjectures.Tfc.Route256.ReconstructedGround
namespace GroundTilt
open TfcTf000 TfcRoute251 MeasureTheory
noncomputable def params : Parameters := ⟨3,1,3/2,4⟩
theorem params_ok : params.IsAdmissible := by norm_num [params,Parameters.IsAdmissible]
theorem p_eq (u : X3 → ℝ) : pohozaev params u = TfcRoute251.PFun u := by
  change 3 * (∫ x : X3, |u x|^2)/2 + 3*(∫ x : X3, |u x|^(4:ℝ))/4 - _ =
    3*((∫ x : X3, |u x|^2)/2 + (∫ x : X3, |u x|^(4:ℝ))/4) - _
  congr 1
  ring
theorem admissible_iff (u : X3 → ℝ) : IsPohozaevCompetitor params u ↔ admissibleFun u := by
  change ((_ ∧ _) ∧ _ ∧ pohozaev params u = 0) ↔ (_ ∧ _ ∧ _ ∧ TfcRoute251.PFun u = 0)
  rw [p_eq]
  tauto
theorem ground_bridge (u : X3 → ℝ) : IsGroundState params u ↔ groundFun u := by
  constructor
  · rintro ⟨_,hs,hc,hm⟩
    exact ⟨(admissible_iff _).mp hc,hs.2.1,hs.2.2.2,fun w hw => hm _ ((admissible_iff _).mpr hw)⟩
  · intro h
    exact ⟨params_ok,⟨⟨h.1.1,h.1.2.1⟩,h.2.1,h.1.2.2.1,h.2.2.1⟩,(admissible_iff _).mpr h.1,
      fun w hw => h.2.2.2 w ((admissible_iff _).mp hw)⟩
end GroundTilt
