import Conjectures.Tfc.Tf024.GroundResponse
import Conjectures.Tfc.Tf024.UniformComposition
open TfcTf000 MeasureTheory Filter Set
open scoped Topology
namespace HardCap
theorem profile_uniform {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hc : ∀ j, Continuous (v j)) (hpos : ∀ j x, 0<v j x) {V : Profile N}
    (hV : TendstoUniformly (fun j => potential ⟨N,α,p,q j⟩ (v j)) V atTop) :
    let u := fun x => min ((V x)^(1/(2-p))) 1
    Continuous V ∧ Continuous u ∧ TendstoUniformly v u atTop ∧
    TendstoUniformly (fun j x => (v j x)^p) (fun x => (u x)^p) atTop := by
  intro u
  let R := fun t : ℝ => min (t^(1/(2-p))) 1
  have hR : Continuous R := (Real.continuous_rpow_const (one_div_pos.mpr (sub_pos.mpr hp2)).le).min continuous_const
  obtain ⟨Q,C,hb⟩ := field_uniform hn ha han hp hp2
  have hnear := continuous_ground_response hn ha han hp hp2 hq hg hc hpos
  have hcv := hV.continuous (Frequently.of_forall fun j => ground_continuous_potential (hg j) hp2)
  have hRlim := uniform_compact_comp (A:=0) (B:=C) hV (by
    filter_upwards [hq.eventually_ge_atTop Q] with j hj x
    exact ⟨(field_pos (hg j) x).le,(le_abs_self _).trans (hb _ hj _ (hg j) x)⟩) hR.continuousOn
  have hul : TendstoUniformly v u atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hRlim (ε/2) (half_pos hε),hnear (ε/2) (half_pos hε)] with j hj hk x
    apply (dist_triangle _ (R (potential ⟨N,α,p,q j⟩ (v j) x)) _).trans_lt
    have h1 := hj x
    have h2 : dist (R (potential ⟨N,α,p,q j⟩ (v j) x)) (v j x)<ε/2 := by
      rw [dist_comm,Real.dist_eq]; exact hk x
    exact (add_lt_add h1 h2).trans_le (by linarith)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp0 : 0<p := by linarith [div_pos ha hn0]
  refine ⟨hcv,hR.comp hcv,hul,?_⟩
  apply uniform_compact_comp (A:=0) (B:=2) hul _ (Real.continuous_rpow_const hp0.le).continuousOn
  filter_upwards [Metric.tendstoUniformly_iff.1 hul 1 zero_lt_one] with j hj x
  refine ⟨(hpos _ _).le,?_⟩
  have H := hj x
  rw [Real.dist_eq,abs_lt] at H
  have H' : u x≤1 := min_le_right _ _
  linarith [H.1]
end HardCap
