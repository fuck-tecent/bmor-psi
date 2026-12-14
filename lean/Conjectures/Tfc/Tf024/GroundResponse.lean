import Conjectures.Tfc.Tf024.ContinuousGround
import Conjectures.Tfc.Tf024.PointwiseCap
import Conjectures.Tfc.Tf024.UniformResponse
open TfcTf000 MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem continuous_ground_law {a : Parameters} {v : Profile a.N} (h : IsGroundState a v) (hp : a.p<2)
    (hc : Continuous v) (hn : ∀ x, 0<v x) (x : Space a.N) :
    potential a v x=(v x)^(2-a.p)+(v x)^(a.q-a.p) := by
  have eqn : potential a v =ᵐ[(volume : Measure (Space a.N))] fun y => (v y)^(2-a.p)+(v y)^(a.q-a.p) :=
    h.isSolution.2.2.2.mono fun y he => RadialBoundary.boundaryNonlinearity_of_equation (hn y) he
  exact congrFun (Measure.eq_of_ae_eq eqn (ground_continuous_potential h hp)
    ((hc.rpow_const fun y => Or.inl (hn y).ne').add (hc.rpow_const fun y => Or.inl (hn y).ne'))) x
theorem continuous_ground_response {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hc : ∀ j, Continuous (v j)) (hpos : ∀ j x, 0<v j x) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop, ∀ x, |v j x-min ((potential ⟨N,α,p,q j⟩ (v j) x)^(1/(2-p))) 1|<ε := by
  obtain ⟨Q,C,hb⟩ := field_uniform hn ha han hp hp2
  apply uniform_response (C:=C) (q:=fun j => q j-p) (sub_pos.mpr hp2)
  · exact tendsto_atTop.2 fun n => (hq.eventually_ge_atTop (n+p)).mono fun j hj => by linarith
  · exact fun j x => (hpos j x).le
  · exact fun j => continuous_ground_law (a:=⟨N,α,p,q j⟩) (hg j) hp2 (hc j) (hpos j)
  · filter_upwards [hq.eventually_ge_atTop Q] with j hj x
    exact (le_abs_self _).trans (hb _ hj _ (hg j) x)
  · intro ε hε
    filter_upwards [eventual_cap hn ha han hp hp2 hq hg ε hε] with j hj x
    have eqn := Measure.eq_of_ae_eq (μ := (volume : Measure (Space N)))
      (hj.mono fun y hy => max_eq_right hy) ((hc j).max (continuous_const (y:=1+ε))) continuous_const
    exact max_eq_right_iff.mp (congrFun eqn x)
end HardCap
