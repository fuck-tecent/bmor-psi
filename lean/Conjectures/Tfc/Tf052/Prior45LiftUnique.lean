import Conjectures.Tfc.Tf052.Prior45Lift
import Conjectures.Tfc.Tf052.Prior45LiftUniqueCore
import Conjectures.Tfc.Tf052.Prior45LiftPairLocal

open TfcTf000 TfcTf000.CriticalProfile MeasureTheory Filter Topology
open Tf52Prior041.Height041

namespace TF45

theorem liftUnique {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (isolated : ∀ {f : Profile N}, IsGlobalMaximizer N (2/p) f → CenteredRadial f →
      ∃ r : ℝ, 0 < r ∧ ∀ u : Profile N, CenteredRadial u →
        IsGlobalMaximizer N (2/p) u → massL2 (u-f) ≤ 2*r → u =ᵐ[lebesgue N] f)
    (unique : ∀ᶠ α : ℝ in 𝓝[>] 0, ∀ g h : Profile N, Measurable g → (∀ x, 0 ≤ g x) →
      DensityClass N (2/p) g → CenteredRadial g → LocalQ p α g →
      Measurable h → (∀ x, 0 ≤ h x) → DensityClass N (2/p) h → CenteredRadial h →
      LocalQ p α h → g =ᵐ[lebesgue N] h) :
    UniqueAt N p := by
  refine liftUniqueCore hN hp hp2 ?_ isolated unique
  intro f hf hr r hr0 hi
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  filter_upwards [localLift hN hp hp2 hf hr hr0 hi,
    eventually_mem_nhdsWithin, (gt_mem_nhds hn).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (mul_pos hn (sub_pos.mpr hp))).filter_mono nhdsWithin_le_nhds]
    with α h hα haN hac
  obtain ⟨g,mg,ng,dg,rg,hg,hmax⟩ := h
  have hq := localQ hN hp hp2 (show 0 < α from hα) haN hac hf.1 hr dg hg hmax
  refine ⟨g,mg,ng,dg,rg,hq,hg,hmax f hf.1 ?_⟩
  rw [liftPairSelf hf.1]
  exact sub_lt_self _ hr0

end TF45
