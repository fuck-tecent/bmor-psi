import Conjectures.Tfc.Tf022Part01.SphereOrder
import Conjectures.Tfc.Tf022Part01.PolarAdmissibility
import Conjectures.Tfc.Tf022Part01.CriticalDensityOptimal
open TfcTf000 SmallSetInteraction EuclideanGeometry MeasureTheory Filter Topology
namespace CriticalScale

theorem ground_sphere_order {N : ℕ} {α p r e : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 0<p) (hr2 : 2<r) (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ n, r<q n) {u : ℕ → Profile N}
    (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n))
    (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e))
    (f : Profile N) (hm : Measurable f) (hf : ∀ x, 0<f x ∧ f x≤1)
    (c : Space N) {R : ℝ} (hR : 0<R) :
    let s := (N:ℝ)+α
    let t := 2*(N:ℝ)/s
    let θ := ((N:ℝ)-α)/s
    let J := ∫ x, (f x)^t
    let E := {x : Space N | R < dist x c}
    Integrable (fun x => (f x)^t) volume → 0<J → (2*p*N/α)*e=J →
    (∀ x, densityPotential N α f x=(f x)^θ) →
    (∀ᵐ x ∂volume.restrict E, kelvin s c R f x ≤ f x) ∨
    (∀ᵐ x ∂volume.restrict E, f x ≤ kelvin s c R f x) := by
  intro s t θ J E hi hJ hc hEq
  let P := spherePolar s c R f
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs : 0<s := add_pos hn' ha
  have hpow : θ+1=t := by dsimp [θ,t,s]; field_simp; ring
  obtain ⟨hM,hrow,hout⟩ := polar_critical_admissible hn ha han hR c f hm hf hi hJ hEq
  have hM' : (∫ x, (P x)^t)=J := hM
  have hPi : Integrable (fun x => (P x)^t) volume := by
    by_contra h
    exact hJ.ne' (hM'.symm.trans (integral_undef h))
  have hle := critical_density_optimal hn ha han hp hr2 hr hq hqr hg he P (measurable_spherePolar s c R hm)
    (spherePolar_bounds hs.le hR c (fun x => ⟨(hf x).1.le,(hf x).2⟩)) hPi (hM' ▸ hJ) (hM' ▸ hc) hrow hout
  have pair (g : Profile N) (x) : (∫ y, rieszKernel N α (x-y)*g x*g y) = densityPotential N α g x*g x := by
    unfold densityPotential lebesgue
    rw [←integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by ring
  have orig (x) : densityPotential N α f x*f x=(f x)^t := by
    rw [hEq,←Real.rpow_add_one (hf x).1.ne',hpow]
  apply sphere_order_of_energy hn ha han hR c f
  · intro x
    have hh : Integrable (fun y => rieszKernel N α (x-y)*f y) volume := by
      by_contra h
      exact (Real.rpow_pos_of_pos (hf x).1 θ).ne' ((hEq x).symm.trans (integral_undef h))
    simpa only [mul_right_comm] using hh.mul_const (f x)
  · simpa only [pair,orig] using hi
  · intro x
    simpa only [mul_right_comm] using (hrow x).mul_const (P x)
  · simpa only [pair] using hout
  · change (∫ x, densityPotential N α P x * P x) ≤ (∫ x, (P x)^t) at hle
    rw [hM'] at hle
    simpa only [pair,orig] using hle
end CriticalScale
