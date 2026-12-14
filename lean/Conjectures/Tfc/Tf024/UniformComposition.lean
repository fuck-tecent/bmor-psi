import Mathlib
open Filter Set
open scoped Topology
namespace HardCap
theorem uniform_compact_comp {X : Type*} {v : ℕ → X → ℝ} {u : X → ℝ} {A B : ℝ}
    (hv : TendstoUniformly v u atTop) (hb : ∀ᶠ j in atTop, ∀ x, v j x ∈ Icc A B)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc A B)) :
    TendstoUniformly (fun j x => f (v j x)) (fun x => f (u x)) atTop := by
  have hu x : u x ∈ Icc A B := isClosed_Icc.mem_of_tendsto (hv.tendsto_at x) (hb.mono fun j hj => hj x)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 hv δ hδ,hb] with j hj hb' x
  exact hd _ (hu x) _ (hb' x) (hj x)
end HardCap
