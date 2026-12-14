import Conjectures.Tfc.Tf024.PointwiseCap
import Conjectures.Tfc.Tf024.PeakFloor
open TfcTf000 MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem centered_peak_converges {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j)) (hc : ∀ j, Continuous (v j))
    (hmax : ∀ j, ∀ᵐ x ∂lebesgue N, v j x≤v j 0) : Tendsto (fun j => v j 0) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    let b := max (1/2:ℝ) ((l+1)/2)
    have hb0 : 0<b := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)
    have hb1 : b<1 := max_lt (by norm_num) (by linarith)
    have hlb : l≤b := le_trans (by linarith : l≤(l+1)/2) (le_max_right _ _)
    filter_upwards [eventual_peak_above hn ha hp hb0 hb1 hq hg] with j hj
    by_contra! hh
    exact hj ((hmax j).mono fun x hx => hx.trans (hh.trans hlb))
  · intro l hl
    let ε := (l-1)/2
    have hε : 0<ε := by dsimp [ε]; linarith
    filter_upwards [eventual_cap hn ha han hp hp2 hq hg ε hε] with j hj
    have he : (fun x => max (v j x) (1+ε)) =ᵐ[(volume : Measure (Space N))] fun _ => 1+ε :=
      hj.mono fun x hx => max_eq_right hx
    have eqn := Measure.eq_of_ae_eq he ((hc j).max continuous_const) continuous_const
    have hh : v j 0 ≤ 1+ε := max_eq_right_iff.mp (congrFun eqn 0)
    dsimp [ε] at hh; linarith
end HardCap
