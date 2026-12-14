import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Order.Filter.AtTopBot.Basic
open Filter Set
namespace CriticalScale
theorem locallyUniform_of_subsequences {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [UniformSpace Y] {F : ℕ → X → Y} {f : X → Y}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ψ : ℕ → ℕ,
      TendstoLocallyUniformly (fun j => F (σ (ψ j))) f atTop) :
    TendstoLocallyUniformly F f atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK U hU
  by_contra hbad
  obtain ⟨σ,hσ,hs⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨ψ,hψ⟩ := h σ hσ
  obtain ⟨j,hj⟩ := ((tendstoLocallyUniformly_iff_forall_isCompact.mp hψ K hK) U hU).exists
  exact hs (ψ j) hj
end CriticalScale
