import Conjectures.Tfc.Route256.EnergyInfimum
import Conjectures.Tfc.Route256.ExistenceBounds
namespace GroundTilt
open MeasureTheory TfcRoute251 Set Filter
open scoped Topology
theorem sequence_to_infimum :
    ∃ w : ℕ → X3 → ℝ, (∀ n, admissibleFun (w n)) ∧ Tendsto (fun n => TfcRoute251.EFun (w n)) atTop (𝓝 minimumEnergy) := by
  obtain ⟨u,h2,h4,hn,hP,_⟩ := Route254Helpers.exists_admissible_trial_le
  have hn : (TfcRoute251.EFun '' {w | admissibleFun w}).Nonempty := ⟨_,u,⟨h2,h4,hn,hP⟩,rfl⟩
  have ex (n : ℕ) : ∃ w, admissibleFun w ∧ TfcRoute251.EFun w < minimumEnergy+1/((n:ℝ)+1) := by
    have hl : minimumEnergy < minimumEnergy+1/((n:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨_,⟨w,hw,rfl⟩,hx⟩ := exists_lt_of_csInf_lt hn hl
    exact ⟨w,hw,hx⟩
  choose w hw he using ex
  refine ⟨w,hw,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => minimumEnergy_le (hw n)) (fun n => (he n).le)⟩
  simpa using (tendsto_const_nhds (x := minimumEnergy)).add tendsto_one_div_add_atTop_nhds_zero_nat
end GroundTilt
