import Conjectures.Tfc.Tf052.Prior45LiftCore

open TfcTf000 TfcTf000.CriticalProfile MeasureTheory Filter Topology

namespace TF45

theorem localLiftLimit {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {f : Profile N} (hf : IsGlobalMaximizer N (2 / p) f)
    {r : ℝ} (hi : ∀ u : Profile N, CenteredRadial u →
      IsGlobalMaximizer N (2/p) u → massL2 (u-f) ≤ 2*r → u =ᵐ[lebesgue N] f)
    {α : ℕ → ℝ} {g : ℕ → Profile N} (ha : Tendsto α atTop (𝓝[>] 0))
    (hclass : ∀ᶠ n in atTop, DensityClass N (2/p) (g n) ∧ CenteredRadial (g n) ∧
      1-r < l2Pairing (g n) f ∧ rieszDensityEnergy N (α n) f ≤ rieszDensityEnergy N (α n) (g n)) :
    Tendsto (fun n => massL2 (g n - f)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (massL2_nonneg _), ?_⟩
  intro b hb
  filter_upwards [ha.eventually (liftGap hN hp hp2 hf hi (half_pos hb)), hclass] with n hn hc
  have hl := hn (g n) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  rw [liftPairMass hf.1 hc.1]
  linarith

end TF45
