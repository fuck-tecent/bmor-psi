import Conjectures.Tfc.Route256.ReconstructedGround
import Conjectures.Tfc.Route256.GroundCap
namespace GroundTilt
open TfcRoute251 MeasureTheory Set
noncomputable def minimumEnergy := sInf (TfcRoute251.EFun '' {w | admissibleFun w})
theorem admissible_nonneg {u : X3 → ℝ} (hu : admissibleFun u) : 0 ≤ TfcRoute251.EFun u := by
  have hc : 0 ≤ TfcRoute251.CFun u := by
    unfold TfcRoute251.CFun
    positivity
  have hp := hu.2.2.2
  unfold TfcRoute251.PFun at hp
  unfold TfcRoute251.EFun
  linarith
theorem minimumEnergy_le {w : X3 → ℝ} (hw : admissibleFun w) : minimumEnergy ≤ TfcRoute251.EFun w :=
  csInf_le ⟨0,fun _ ⟨_,hh,he⟩ => he ▸ admissible_nonneg hh⟩ ⟨w,hw,rfl⟩
theorem ground_eq_minimum {u : X3 → ℝ} (hu : groundFun u) : TfcRoute251.EFun u = minimumEnergy := by
  apply le_antisymm _ (minimumEnergy_le hu.1)
  exact le_csInf ⟨_,u,hu.1,rfl⟩ (fun _ ⟨w,hw,he⟩ => he ▸ hu.2.2.2 w hw)
theorem legal_action_ge {c : Fin 5 → ℝ} (hc : Route256Part02Helpers.legalFun c) :
    7*minimumEnergy ≤ Route256Part02Helpers.AFun c := by
  have hh := minimumEnergy_le (reconstructed_admissible c hc)
  rw [(reconstructed_energy c hc).2] at hh
  linarith
end GroundTilt
