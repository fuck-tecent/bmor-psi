import Conjectures.Tfc.Route256.RadialSelection
import Conjectures.Tfc.Route256.MinimumGround
namespace GroundTilt
open TfcRoute251 TfcTf000 RedRadius MeasureTheory Filter
open scoped Topology
theorem ground_from_radial_approx (ha : radialApprox) : ∃ u, groundFun u := by
  obtain ⟨w,hw,hlim⟩ := sequence_to_infimum
  have ex (j : ℕ) := select_radial ha (hw j) (ε := 1/((j:ℝ)+1)) (by positivity)
  choose f hf had he using ex
  have hl : Tendsto (fun j => TfcRoute251.EFun (radialFn (f j))) atTop (𝓝 minimumEnergy) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun j => minimumEnergy_le (had j)) (fun j => (he j).le)
  obtain ⟨M,hM⟩ := hl.bddAbove_range
  let B := 16*(|M|+1)
  have hb (j : ℕ) : mass2 (radialFn (f j)) ≤ B ∧ massQ 4 (radialFn (f j)) ≤ B := by
    let u := radialFn (f j)
    have hm : TfcRoute251.EFun u ≤ M := hM ⟨j,rfl⟩
    have hP := (had j).2.2.2
    change 3*TfcRoute251.CFun u-(3+1)*TfcRoute251.DFun u/(2*(3/2))=0 at hP
    change TfcRoute251.CFun u-TfcRoute251.DFun u/(2*(3/2)) ≤ M at hm
    change mass2 u/2 +massQ 4 u/4 - _ ≤ _ at hm
    change 3*(mass2 u/2 +massQ 4 u/4)-_ = 0 at hP
    change mass2 u ≤ B ∧ massQ 4 u ≤ B
    dsimp only [B]
    constructor <;> linarith [mass2_nonneg u, show 0 ≤ massQ 4 u from integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _,le_abs_self M]
  obtain ⟨u,hu,hpos,hm⟩ := radial_minimum f B (by dsimp [B]; positivity) (fun j => (hf j).1)
    (fun j => (hf j).2.1) (fun j => (hf j).2.2) had (fun j => (hb j).1) (fun j => (hb j).2) hl
  exact ⟨u,ground_of_minimum hu (ae_of_all _ hpos) hm⟩
end GroundTilt
