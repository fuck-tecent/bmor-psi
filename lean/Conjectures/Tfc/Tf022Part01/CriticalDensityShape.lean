import Conjectures.Tfc.Tf022Part01.BalancedPointwise
import Conjectures.Tfc.Tf022Part01.GroundSphereOrder
open TfcTf000 SmallSetInteraction MeasureTheory Filter Topology
namespace CriticalScale
theorem critical_density_shape {N : ℕ} {α p r e : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 0<p) (hr2 : 2<r) (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ n, r<q n) {u : ℕ → Profile N}
    (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n))
    (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e))
    (f : Profile N) (hm : Continuous f) (hf : ∀ x, 0<f x ∧ f x≤1)
    (h0 : f 0=1) (heven : ∀ x, f (-x)=f x) :
    let s := (N:ℝ)+α
    let t := 2*(N:ℝ)/s
    let θ := ((N:ℝ)-α)/s
    let J := ∫ x, (f x)^t
    Integrable (fun x => (f x)^t) volume → 0<J → (2*p*N/α)*e=J →
    (∀ x, densityPotential N α f x=(f x)^θ) →
    ∃ R : ℝ, 0<R ∧ ∀ x, f x=(1+‖x‖^2/R^2)^(-s/2) := by
  intro s t θ J hi hJ hc hEq
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs : 0<s := add_pos hn' ha
  have ht : 0<t := div_pos (mul_pos two_pos hn') hs
  have hst : s*t=2*(N:ℝ) := by dsimp [t]; field_simp
  obtain ⟨R,hR,hbal⟩ := conformal_balance hn hi hJ (fun x => congrArg (fun v : ℝ => v^t) (heven x))
  refine ⟨R,hR,normalized_shape_of_inversions h0 hR (fun c hcn => ?_)⟩
  let S := orthogonalRadius R c
  have hS : 0<S := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))
  have H := ground_sphere_order hn ha han hp hr2 hr hq hqr hg he f hm.measurable hf c hS hi hJ hc hEq
  exact balanced_pointwise hn hR ht hst c hcn f hm (fun x => (hf x).1.le) (hbal c).1 (hbal c).2 H
end CriticalScale
