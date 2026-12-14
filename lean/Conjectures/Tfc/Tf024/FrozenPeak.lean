import Conjectures.Tfc.Tf024.FrozenGround
import Conjectures.Tfc.Tf024.CenteredGround
import Conjectures.Tfc.Tf024.PeakConvergence
open TfcTf000 MeasureTheory Filter Set
open scoped Topology
namespace HardCap
theorem frozen_center_peak {N : ℕ} {α p : ℝ} (hN : 2 ≤ N) (ha : 0 < α) (han : α < min 2 (N:ℝ))
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} {g : ℕ → Profile N} (hq : Tendsto q atTop atTop)
    (hg : ∀ j, 2*N*p/((N:ℝ)+α)<q j ∧ frozenGround N α p (q j) (g j)) :
    ∃ (z : ℕ → Space N) (v : ℕ → Profile N), (∀ j, (v j =ᵐ[lebesgue N] fun x => g j (x+z j)) ∧
      Continuous (v j) ∧ (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ v j =ᵐ[lebesgue N] fun x => f ‖x‖)) ∧
      Tendsto (fun j => v j 0) atTop (𝓝 1) ∧
      (∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j)) ∧ (∀ j x, 0<v j x) := by
  choose z v shift hc rad ground pos peak using fun j =>
    centered_ground (from_frozen hN ha han hp (hg j).1 (hg j).2) hp2
  exact ⟨z,v,fun j => ⟨shift j,hc j,rad j⟩,
    centered_peak_converges (by omega) ha (lt_of_lt_of_le han (min_le_right _ _)) hp hp2 hq ground hc peak,
    ground,pos⟩
end HardCap
