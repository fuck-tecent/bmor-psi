import Conjectures.Tfc.Tf022Part01.CriticalGround
open MeasureTheory Filter TfcTf000 HardCap
open scoped Topology
namespace CriticalScale
set_option maxHeartbeats 800000 in
theorem from_frozen_one {N : ℕ} {α p q : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 1+α/N<p) (hq : 2*N*p/((N:ℝ)+α)<q) {g : Profile N} (h : frozenGround N α p q g) :
    IsGroundState ⟨N,α,p,q⟩ g := by
  let a : Parameters := ⟨N,α,p,q⟩
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have har : a.IsAdmissible := ⟨by dsimp [a]; omega,ha,lt_of_lt_of_le han (min_le_right _ _),
    by change ((N:ℝ)+α)/N<p; simpa [add_div,hn0.ne'] using hp,hq⟩
  obtain ⟨⟨h2,hq',hnz,hP⟩,hnn,he,hmin⟩ := h
  refine ⟨har,⟨⟨h2,hq'⟩,hnn,hnz,he⟩,⟨⟨h2,hq'⟩,hnz,?_⟩,?_⟩
  · rw [pohozaev_eq_localEnergy]; exact hP
  · intro w hw
    apply hmin w
    exact ⟨hw.1.1,hw.1.2,hw.2.1,(pohozaev_eq_localEnergy a w).symm.trans hw.2.2⟩


theorem frozen_three_limits {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 2<p) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α)))) (hqr : ∀ j, 2*N*p/((N:ℝ)+α)<q j)
    (hg : ∀ j, frozenGround N α p (q j) (u j)) :
    let M := fun j => essSup (u j) (lebesgue N)
    Tendsto M atTop atTop ∧ Tendsto (fun j => (M j)^((q j-2*p)/α)) atTop (𝓝 0) ∧
    Tendsto (fun j => (M j)^(2-q j)) atTop (𝓝 0) := by
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hratio := (div_lt_one hn0).mpr haN
  apply critical_three_limits hn ha haN hp rfl hq hqr
  exact fun j => from_frozen_one hn ha han (by linarith) (hqr j) (hg j)
end CriticalScale
