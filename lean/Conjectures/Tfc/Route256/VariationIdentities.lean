import Conjectures.Tfc.Route256.SetVariation
import Conjectures.Tfc.Route256.PairPerturb
namespace GroundTilt
open MeasureTheory TfcRoute251 Set RedRadius
theorem cost_vary {u : X3 → ℝ} (hu : admissibleFun u) {s : Set X3} (hs : MeasurableSet s) (t : ℝ) :
    TfcRoute251.CFun (vary s u t) = TfcRoute251.CFun u +
      (t^4-1)*(∫ x in s, |u x|^2)/2 + (t^8-1)*(∫ x in s, |u x|^(4:ℕ))/4 := by
  have h2 := vary_mass u hs (integrable_sq_of_memLp hu.1) t
  have h4 : Integrable (fun x => |u x|^(4:ℕ)) volume := by
    have hh := integrable_rpow_of_memLp (q := 4) (by norm_num) hu.2.1
    simpa only [Real.rpow_ofNat] using hh
  have hh := vary_mass u hs h4 t
  unfold TfcRoute251.CFun
  simp only [Real.rpow_ofNat]
  rw [h2,hh]
  ring
theorem interaction_vary {u : X3 → ℝ} (hu : admissibleFun u) {s : Set X3} (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t) :
    let f := density u
    let z := s.indicator f
    TfcRoute251.DFun (vary s u t) = TfcRoute251.DFun u + 2*(t^3-1)*pair z f + (t^3-1)^2*pair z z := by
  dsimp only
  have hf := density_mem hu.1 hu.2.1
  rw [density_pair,density_pair,vary_density _ _ ht]
  exact pair_quadratic hf (hf.indicator hs.nullMeasurableSet) _
theorem restricted_interaction (u : X3 → ℝ) {s : Set X3} (hs : MeasurableSet s) :
    pair (s.indicator (density u)) (density u) = ∫ x in s, potentialFun u x*density u x := by
  unfold RedRadius.pair
  rw [←integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ s
  · simp only [indicator_of_mem hx]; exact mul_comm _ _
  · simp [hx]
end GroundTilt
