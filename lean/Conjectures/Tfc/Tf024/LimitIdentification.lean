import Conjectures.Tfc.Tf024.ProfileUniform
import Conjectures.Tfc.Tf024.FrozenCompact
open TfcTf000 Filter MeasureTheory
open scoped Topology
namespace HardCap
theorem identify_profile {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hc : ∀ j, Continuous (v j)) (hpos : ∀ j x, 0<v j x) {u₀ : Profile N}
    (hlim : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => v j x) atTop (𝓝 (u₀ x)))
    (hpeak : Tendsto (fun j => v j 0) atTop (𝓝 1))
    (hV : TendstoUniformly (fun j => potential ⟨N,α,p,q j⟩ (v j)) (potential ⟨N,α,p,0⟩ u₀) atTop) :
    ∃ u V : Profile N, u =ᵐ[lebesgue N] u₀ ∧ Continuous V ∧ Continuous u ∧ u 0=1 ∧
      (∀ x, u x=min ((V x)^(1/(2-p))) 1 ∧ V x=potential ⟨N,α,p,0⟩ u x) ∧
      TendstoUniformly v u atTop ∧ TendstoUniformly (fun j x => (v j x)^p) (fun x => (u x)^p) atTop ∧
      TendstoUniformly (fun j => potential ⟨N,α,p,q j⟩ (v j)) V atTop := by
  let V := potential ⟨N,α,p,0⟩ u₀
  let u := fun x => min ((V x)^(1/(2-p))) 1
  obtain ⟨hcv,hcu,hul,hrl⟩ := profile_uniform hn ha han hp hp2 hq hg hc hpos hV
  have he : u =ᵐ[lebesgue N] u₀ := hlim.mono fun x hx => tendsto_nhds_unique (hul.tendsto_at x) hx
  refine ⟨u,V,he,hcv,hcu,tendsto_nhds_unique (hul.tendsto_at 0) hpeak,?_,hul,hrl,hV⟩
  intro x
  refine ⟨rfl,integral_congr_ae ?_⟩
  filter_upwards [he] with y hy
  change rieszKernel N α (x-y)*|u₀ y|^p=rieszKernel N α (x-y)*|u y|^p
  rw [hy]
end HardCap
