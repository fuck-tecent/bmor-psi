import Conjectures.TriangleLogSaving.Am114.Bridge
import Conjectures.TriangleLogSaving.Am114.Uniform
import Conjectures.TriangleLogSaving.Am114.MeanEstimate
namespace MEdge
open Real Filter Topology AM110Seed
noncomputable section

theorem uniform_limit (rh : RiemannHypothesis) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ U : ℝ, 3 ≤ U ∧ ∀ T : ℝ, U ≤ T →
    ∃ Γ : Finset ℝ, (∀ y, y ∈ Γ ↔ y ∈ Set.Ioc 0 T ∧ 0 < ord y) ∧
    ∀ x : ℝ, T ≤ x → x ≤ T*(log T)^(1-δ) →
    |2*Real.pi*pair Γ x/(T*log T)-1| ≤ ε := by
  let r := min (1/10 : ℝ) (ε/9)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1/10 := min_le_left _ _
  have hr2 : 9*r ≤ ε := by linarith [show r ≤ ε/9 from min_le_right _ _]
  obtain ⟨C,hC,hc⟩ := bridge rh hr
  obtain ⟨B,hB,hb⟩ := mean_estimate hr (by linarith)
  have hD := Metric.tendsto_nhds.mp diag_limit r hr
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((eventually_ge_atTop (3:ℝ)).and
    ((lower_cost hδ hB hr).and ((lower_cost hδ hC hr).and ((log_window hδ hr).and hD))))
  refine ⟨U,(hU U le_rfl).1,?_⟩
  intro T ht
  obtain ⟨ht3,h1,h2,h3,_⟩ := hU T ht
  obtain ⟨Γ,hΓ,hm⟩ := hc T ht3
  refine ⟨Γ,hΓ,?_⟩
  intro x hx hu
  have hd := (hU x (ht.trans hx)).2.2.2.2
  rw [Real.dist_eq] at hd
  obtain ⟨hl,hu'⟩ := h3 x hx hu
  apply le_trans _ hr2
  exact chain_bounds hr hr1 (by linarith : 0 < T) (Real.log_pos (by linarith))
    hl hu' hd.le (h1 x hu) (h2 x hu) (hb T x ht3 hx) (hm x hx)

end
end MEdge
