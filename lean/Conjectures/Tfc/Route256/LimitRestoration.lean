import Conjectures.Tfc.Route256.Coercivity
import Conjectures.Tfc.Tf000.RestorationConsumer
namespace GroundTilt
open MeasureTheory TfcRoute251 TfcTf000
theorem restored_bound {u : X3 → ℝ} (h : AdmissibleFunction params u) (hn : NonzeroAE u)
    (hD : 0 < TfcRoute251.DFun u) :
    minimumEnergy ≤ (TfcRoute251.CFun u / 4) * (9*TfcRoute251.CFun u/(4*TfcRoute251.DFun u))^3 := by
  have hc := h.localEnergy_pos params_ok hn
  have had := original_restoration_competitor params_ok u h hn hc hD
  have hm := minimumEnergy_le ((admissible_iff _).mp had)
  change minimumEnergy ≤ energy params _ at hm
  rw [original_restoration_energy params_ok u hc hD] at hm
  unfold Restoration.restoredEnergy Restoration.restoringRatio at hm
  change minimumEnergy ≤ 1/(3+1)*TfcRoute251.CFun u *
      ((2*(3/2)*3*TfcRoute251.CFun u)/((3+1)*TfcRoute251.DFun u))^((3:ℝ)/1) at hm
  convert hm using 1 <;> norm_num <;> ring_nf <;> simp
theorem limit_attains {u : X3 → ℝ} (h : AdmissibleFunction params u) (hn : NonzeroAE u)
    (hC : TfcRoute251.CFun u ≤ 4*minimumEnergy) (hD : TfcRoute251.DFun u = 9*minimumEnergy) :
    admissibleFun u ∧ TfcRoute251.EFun u = minimumEnergy := by
  have hg := minimum_energy_pos
  have hp : 0 < TfcRoute251.DFun u := by linarith
  have hc : 0 < TfcRoute251.CFun u := h.localEnergy_pos params_ok hn
  have hr : 9*TfcRoute251.CFun u/(4*TfcRoute251.DFun u) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hx : (9*TfcRoute251.CFun u/(4*TfcRoute251.DFun u))^3 ≤ 1 := pow_le_one₀ (div_nonneg (by positivity) (by positivity)) hr
  have hh := restored_bound h hn hp
  have hle := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ TfcRoute251.CFun u/4)
  have he : TfcRoute251.CFun u = 4*minimumEnergy := by linarith
  refine ⟨⟨h.1,h.2,hn,?_⟩,?_⟩
  · unfold TfcRoute251.PFun; rw [hD,he]; ring
  · unfold TfcRoute251.EFun; rw [hD,he]; ring
end GroundTilt
