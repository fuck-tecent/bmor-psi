import Conjectures.Tfc.Tf022Part01.FrozenStrongCompact
open TfcTf000 MeasureTheory Filter Topology HardCap
namespace CriticalScale
theorem frozen_log_limit {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 2<p) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α)))) (hqr : ∀ j, 2*N*p/((N:ℝ)+α)<q j)
    (hg : ∀ j, frozenGround N α p (q j) (u j)) :
    Tendsto (fun j => (q j-2*N*p/((N:ℝ)+α))*Real.log (essSup (u j) (lebesgue N))) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨_,_,_,_,_,_,_,_,_,φ,_,_,_,_,_,_,_,_,_,hlog⟩ :=
    frozen_strong_compact hn ha han hp (hq.comp hns) (fun n => hqr (ns n)) (fun n => hg (ns n))
  exact ⟨φ,hlog⟩
end CriticalScale
