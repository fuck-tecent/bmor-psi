import Conjectures.Tfc.Tf034.Case2BubbleCompact
import Conjectures.Tfc.Tf034.Case2EnvelopeAndPeak
import Conjectures.Tfc.Tf034.Case2AlignedData
import Conjectures.Tfc.Tf034.Case2WeightedCompactness
import Conjectures.Tfc.Tf034.Case2MomentContradiction

open MeasureTheory Set Filter TF022Prior
open scoped Topology

noncomputable section

namespace Tf034Case2

theorem joint_critical_corner_contradiction
    {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u₁ u₂ : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (hu₁ : ∀ j, HardCap.frozenGround N α (p j) (q j) (u₁ j))
    (hu₂ : ∀ j, HardCap.frozenGround N α (p j) (q j) (u₂ j))
    (hne : ∀ j, ¬ (∃ a : Euc N, ∀ᵐ x ∂volume, u₁ j x = u₂ j (x - a))) : False := by
  obtain ⟨B₁⟩ := build_joint_bubble hN hα0 hαn hp hp_lim hq hq_lim hu₁
  obtain ⟨B₂⟩ := build_joint_bubble hN hα0 hαn hp hp_lim hq hq_lim hu₂
  obtain ⟨E₁⟩ := build_joint_envelope hN hα0 hαn hp hp_lim hq hq_lim B₁
  obtain ⟨E₂⟩ := build_joint_envelope hN hα0 hαn hp hp_lim hq hq_lim B₂
  have hM := joint_peak_ratio_tendsto_one hN hα0 hαn hp hp_lim hq hq_lim B₁ B₂ E₁ E₂
  obtain ⟨D⟩ := build_joint_aligned_data hN hα0 hαn hp hp_lim hq hq_lim hne B₁ B₂ E₁ E₂ hM
  obtain ⟨L⟩ := extract_joint_weighted_limit hN hα0 hαn hp hp_lim hq hq_lim D
  exact joint_moment_contradiction hN hα0 hαn hp hp_lim hq hq_lim D L

end Tf034Case2
