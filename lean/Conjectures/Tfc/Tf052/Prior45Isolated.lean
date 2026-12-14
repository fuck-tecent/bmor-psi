import Conjectures.Tfc.Tf052.Prior45Collision

open MeasureTheory TfcTf000 AlphaZero CriticalProfile Filter Topology
open Tf042Selection.Selection033 Dot042

namespace TF45
theorem isolated {N : ℕ} (hn : 1 ≤ N) {p : ℝ} (hp : 1 < p) (_hu : p < 2)
    (anti : ∀ {f : Profile N}, maxer (offset N) (2/p) f → ∀ g : ℕ → Profile N,
      (∀ i, maxer (offset N) (2/p) (g i)) → (∀ i, ¬ f =ᵐ[volume] g i) →
      Tendsto (fun i => massL2 (g i-f)) atTop (𝓝 0) → False) :
    ∀ {f : Profile N}, IsGlobalMaximizer N (2/p) f → CenteredRadial f →
    ∃ r : ℝ, 0 < r ∧ ∀ u : Profile N, CenteredRadial u → IsGlobalMaximizer N (2/p) u →
      massL2 (u-f) ≤ 2*r → u =ᵐ[lebesgue N] f := by
  intro f hf cf
  have fm := (maxer_iff hn hp (offset N)).mpr ⟨hf,bounded_global hn hp hf cf⟩
  by_contra h
  have near (i : ℕ) : ∃ g : Profile N, maxer (offset N) (2/p) g ∧
      ¬ f =ᵐ[volume] g ∧ massL2 (g-f) ≤ 1/((i:ℝ)+1) := by
    by_contra bad
    apply h
    refine ⟨(1/((i:ℝ)+1))/2,by positivity,?_⟩
    intro u cu hu hdist
    by_contra ne
    exact bad ⟨u,(maxer_iff hn hp (offset N)).mpr ⟨hu,bounded_global hn hp hu cu⟩,
      fun e => ne e.symm, by linarith⟩
  choose g hg he hd using near
  exact anti fm g hg he (squeeze_zero (fun _ => massL2_nonneg _) hd
    tendsto_one_div_add_atTop_nhds_zero_nat)
end TF45
