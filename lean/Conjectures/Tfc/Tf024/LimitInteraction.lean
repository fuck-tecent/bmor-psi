import Conjectures.Tfc.Tf024.LimitMoments
import Conjectures.Tfc.Tf024.LimitIdentification
import Conjectures.Tfc.Tf024.ExcessMass
open TfcTf000 MeasureTheory Filter Set RadialBoundary
open scoped Topology
namespace HardCap
theorem limit_interaction {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hw : ∀ j, Nonempty (WeakRadialWitness (v j))) (hc : ∀ j, Continuous (v j))
    {u V : Profile N} (hu : Continuous u) (hV : Continuous V)
    (hv : TendstoUniformly v u atTop)
    (hf : TendstoUniformly (fun j => potential ⟨N,α,p,q j⟩ (v j)) V atTop) :
    Integrable (fun x => V x*|u x|^p) (lebesgue N) ∧ Integrable (fun x => |u x|^2) (lebesgue N) ∧
    Tendsto (fun j => interaction ⟨N,α,p,q j⟩ (v j)) atTop (𝓝 (∫ x, V x*|u x|^p ∂lebesgue N)) := by
  obtain ⟨G,hG,hb⟩ := integrable_envelope hn ha han hp hp2 hq hg hw
  obtain ⟨Q,C,hbound⟩ := field_uniform hn ha han hp hp2
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp0 : 0<p := by linarith [div_pos ha hn0]
  let F := fun j => potential ⟨N,α,p,q j⟩ (v j)
  have hrow : ∀ᶠ j in atTop, ∀ x, |F j x|≤C := (hq.eventually_ge_atTop Q).mono fun j hj =>
    hbound _ hj _ (hg j)
  have hlim x := (hf.tendsto_at x).mul ((hv.tendsto_at x).abs.rpow_const (Or.inr hp0.le))
  have hG' := bound_limit_powers hp0 (ae_of_all _ fun x => hv.tendsto_at x) hb
  have hvB x : |V x|≤C := le_of_tendsto (hf.tendsto_at x).abs (hrow.mono fun j hj => hj x)
  have hC : 0≤C := (abs_nonneg _).trans (hvB 0)
  have bound {t W g : ℝ} (h1 : |W|≤C) (h2 : |t|^p≤g) : ‖W*|t|^p‖≤C*g := by
    rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    exact mul_le_mul h1 h2 (Real.rpow_nonneg (abs_nonneg t) _) hC
  have hmaj := hG.const_mul C
  refine ⟨hmaj.mono' ((hV.mul (hu.abs.rpow_const fun _ => Or.inr hp0.le)).aestronglyMeasurable)
    (hG'.mono fun x hx => bound (hvB x) hx.1), hG.mono' ((hu.abs.pow 2).aestronglyMeasurable)
    (hG'.mono fun x hx => by simpa only [Real.norm_of_nonneg (sq_nonneg |u x|)] using hx.2),?_⟩
  unfold interaction
  apply tendsto_integral_filter_of_dominated_convergence (fun x => C*G x)
  · exact Eventually.of_forall fun j => ((ground_continuous_potential (hg j) hp2).mul
      ((hc j).abs.rpow_const fun _ => Or.inr hp0.le)).aestronglyMeasurable
  · filter_upwards [hb,hrow] with j hj hk
    exact hj.mono fun x hx => bound (hk x) hx.1
  · exact hmaj
  · exact ae_of_all _ hlim
end HardCap
