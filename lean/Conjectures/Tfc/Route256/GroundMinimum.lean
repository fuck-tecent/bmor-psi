import Conjectures.Tfc.Route256.EnergyInfimum
import Conjectures.Tfc.Route256.GroundFeasible
namespace GroundTilt
open TfcRoute251 MeasureTheory Set Route256Part02Helpers
theorem min_action_of_centered {u : X3 → ℝ} (hu : groundFun u) (hd : decFun 0 u) :
    K0Set.Nonempty ∧ IsLeast (AFun '' K0Set) (7*minimumEnergy) := by
  obtain ⟨c,hc,_,hA⟩ := ground_feasible hu hd
  rw [ground_eq_minimum hu] at hA
  exact ⟨⟨c,hc⟩,⟨c,hc,hA⟩,fun _ ⟨d,h,he⟩ => he ▸ legal_action_ge h.1⟩
theorem centered_to_argmin {u : X3 → ℝ} (hu : groundFun u) (hd : decFun 0 u) :
    ∃ c ∈ K0Set, AFun c = sInf (AFun '' K0Set) ∧ embedFun u (field 5 c) := by
  obtain ⟨c,hc,he,ha⟩ := ground_feasible hu hd
  rw [ground_eq_minimum hu] at ha
  exact ⟨c,hc,ha.trans (min_action_of_centered hu hd).2.csInf_eq.symm,he⟩
theorem argmin_ground {j : X3 → ℝ} (hj : groundFun j) (hd : decFun 0 j)
    {c : Fin 5 → ℝ} (hc : c ∈ K0Set) (ha : AFun c = sInf (AFun '' K0Set)) :
    groundFun (fun x => amplitude c x ^ 2) ∧ embedFun (fun x => amplitude c x ^ 2) (field 5 c) := by
  rw [(min_action_of_centered hj hd).2.csInf_eq] at ha
  refine ⟨reconstructed_ground_of_min c hc.1 (fun w hw => ?_),ae_of_all _ (reconstructed_potential c hc.1)⟩
  linarith [minimumEnergy_le hw]
end GroundTilt
