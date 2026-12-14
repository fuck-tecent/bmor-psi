import Conjectures.Tfc.Tf052.Prior45LiftLimit
import Conjectures.Tfc.Tf052.Prior45LiftPair
import Conjectures.Tfc.Tf052.Prior45LiftRearr

open TfcTf000 TfcTf000.CriticalProfile MeasureTheory Filter Topology

namespace TF45

theorem localLift {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {f : Profile N} (hf : IsGlobalMaximizer N (2 / p) f) (hr : CenteredRadial f)
    {r : ℝ} (hr0 : 0 < r) (hi : ∀ u : Profile N, CenteredRadial u →
      IsGlobalMaximizer N (2/p) u → massL2 (u-f) ≤ 2*r → u =ᵐ[lebesgue N] f) :
    ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ g : Profile N, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      DensityClass N (2/p) g ∧ CenteredRadial g ∧ 1-r < l2Pairing g f ∧
      ∀ v : Profile N, DensityClass N (2/p) v → 1-r < l2Pairing v f →
        rieszDensityEnergy N α v ≤ rieszDensityEnergy N α g := by
  refine localLiftCore hN hp hp2 hf hr hr0 hi (gaugeNear hN hp hp2 hf.1 hr hr0) ?_
  intro α ha haN hac g hg hb ε he
  exact centeredImprovement hN hp hp2 ha haN hac hf.1 hr hg hb he

end TF45
