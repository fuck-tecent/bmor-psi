import Conjectures.Tfc.Route256.VariationIdentities
import Conjectures.Tfc.Route256.ScalarVariation
import Conjectures.Tfc.Tf000.InteractionPositivity
namespace GroundTilt
open MeasureTheory TfcRoute251 RedRadius Set Filter
open scoped Topology
theorem stationarity_on_set {u : X3 → ℝ} (hu : admissibleFun u) (he : TfcRoute251.EFun u = minimumEnergy)
    {s : Set X3} (hs : MeasurableSet s) :
    (∫ x in s, |u x|^2) + (∫ x in s, |u x|^(4:ℕ)) = ∫ x in s, potentialFun u x*density u x := by
  let A := ∫ x in s, |u x|^2
  let B := ∫ x in s, |u x|^(4:ℕ)
  let I := pair (s.indicator (density u)) (density u)
  let J := pair (s.indicator (density u)) (s.indicator (density u))
  let C (t : ℝ) := TfcRoute251.CFun u + (t^4-1)*A/2 + (t^8-1)*B/4
  let D (t : ℝ) := TfcRoute251.DFun u + 2*(t^3-1)*I + (t^3-1)^2*J
  rw [←restricted_interaction u hs]
  change A+B=I
  have hP := hu.2.2.2
  unfold TfcRoute251.PFun at hP
  unfold TfcRoute251.EFun at he
  apply scalar_variation minimum_energy_pos C D
  · dsimp [C]; linarith
  · dsimp [D]; linarith
  · have da := ((((hasDerivAt_id (1:ℝ)).pow 4).sub_const 1).mul_const A).div_const 2
    have db := ((((hasDerivAt_id (1:ℝ)).pow 8).sub_const 1).mul_const B).div_const 4
    convert ((hasDerivAt_const (1:ℝ) (TfcRoute251.CFun u)).add da).add db using 1 <;> first | rfl | (funext x; dsimp [C,D]; ring) | (norm_num <;> ring)
  · have dp := ((hasDerivAt_id (1:ℝ)).pow 3).sub_const 1
    convert ((hasDerivAt_const (1:ℝ) (TfcRoute251.DFun u)).add ((dp.const_mul 2).mul_const I)).add ((dp.pow 2).mul_const J) using 1 <;> first | rfl | (funext x; dsimp [C,D]; ring) | (norm_num <;> ring)
  · filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ)<1)] with t ht
    let w := vary s u t
    have hw : TfcTf000.AdmissibleFunction params w := ⟨vary_mem hu.1 hs t,vary_mem hu.2.1 hs t⟩
    have hn := vary_nonzero hu.2.2.1 s ht
    have hp : 0 < TfcRoute251.DFun w := hw.interaction_pos params_ok hn
    have hh := restored_bound hw hn hp
    change minimumEnergy ≤ TfcRoute251.CFun (vary s u t)/4*(9*TfcRoute251.CFun (vary s u t)/(4*TfcRoute251.DFun (vary s u t)))^3 at hh
    rw [cost_vary hu hs,interaction_vary hu hs ht] at hh
    exact hh
end GroundTilt
