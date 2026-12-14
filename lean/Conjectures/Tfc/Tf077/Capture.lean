import Conjectures.Tfc.Q4OrbitEntrance
import Conjectures.Tfc.Tf077.Joint

namespace Tf77

open Filter TfcRoute251
open scoped Topology

/-- On a neighborhood of four, centered ground states exist and every such
state has normalized potential close to the certified quartic field. -/
theorem centered_near {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℝ in 𝓝 4, (∃ u : X3 → ℝ, Nearby.State q u ∧ Q4C.Center u) ∧
      (∀ u : X3 → ℝ, Nearby.State q u → Q4C.Center u → Nearby.Close u ε) := by
  obtain ⟨δ, hδ, hδhalf, hc⟩ := Orbit120.uniform hε
  filter_upwards [Metric.ball_mem_nhds (4 : ℝ) hδ] with q hq
  have hq' : |q - 4| < δ := by simpa only [Metric.mem_ball, Real.dist_eq] using hq
  have hb : Orbit120.Band q := by
    obtain ⟨h₁, h₂⟩ := abs_lt.mp (hq'.trans_le hδhalf)
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  obtain ⟨w, hw⟩ := Orbit120.existence hb
  obtain ⟨a, ha⟩ := Orbit120.recenter hw
  refine ⟨⟨_, ha.1, ha.2⟩, ?_⟩
  intro u hu hcenter
  obtain ⟨v, hv, huv⟩ := hc q hq' u ⟨hu, hcenter⟩
  exact Nearby.close_of_weight hv.1 hv.2 huv

end Tf77
