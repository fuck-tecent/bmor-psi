import Mathlib
open scoped Topology
open Complex Set Metric Filter
namespace GouMixedCauchy
noncomputable section

/-- A mixed Cauchy bound from separate holomorphy alone. No joint Hartogs theorem is needed. -/
theorem mixed_bound {f:ℂ→ℂ→ℂ} {r C:ℝ} (hr:0<r) (hC:0≤C)
    (hfirst:∀ v∈ball (0:ℂ) r, DifferentiableOn ℂ (fun u=>f u v) (ball 0 r))
    (hsecond:∀ u∈ball (0:ℂ) r, DifferentiableOn ℂ (fun v=>f u v) (ball 0 r))
    (hbound:∀ u∈ball (0:ℂ) r, ∀ v∈ball (0:ℂ) r, ‖f u v‖≤C) :
    ‖deriv (fun v:ℂ=>deriv (fun u:ℂ=>f u v) 0) 0‖≤4*C/r^2 := by
  have hz : (0:ℂ)∈ball (0:ℂ) r := mem_ball_self hr
  have hdiff (u:ℂ) (hu:u∈ball (0:ℂ) r) (v:ℂ) (hv:v∈ball (0:ℂ) r) :
      ‖f u v-f u 0‖≤2*C/r*‖v‖ := by
    have hmaps : MapsTo (f u) (ball (0:ℂ) r) (closedBall (f u 0) (2*C)) := by
      intro w hw
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hbound u hu w hw,hbound u hu 0 hz])
    have hh:=Complex.norm_dslope_le_div_of_mapsTo_ball (hsecond u hu) hmaps hv
    by_cases hv0 : v=0
    · subst v
      simp
    · rw [dslope_of_ne (f u) hv0,slope_def_field,sub_zero,norm_div] at hh
      exact (div_le_iff₀ (norm_pos_iff.mpr hv0)).mp hh
  have hderivdiff (v:ℂ) (hv:v∈ball (0:ℂ) r) :
      ‖deriv (fun u:ℂ=>f u v) 0-deriv (fun u:ℂ=>f u 0) 0‖≤4*C/r^2*‖v‖ := by
    let g : ℂ→ℂ := fun u=>f u v-f u 0
    have hg : DifferentiableOn ℂ g (ball 0 r) := (hfirst v hv).sub (hfirst 0 hz)
    have hmaps : MapsTo g (ball (0:ℂ) r) (closedBall (g 0) (4*C/r*‖v‖)) := by
      intro u hu
      rw [mem_closedBall,dist_eq_norm]
      apply (norm_sub_le _ _).trans
      have hh:=hdiff u hu v hv
      have hh0:=hdiff 0 hz v hv
      change ‖f u v-f u 0‖+‖f 0 v-f 0 0‖≤_
      calc
        _ ≤ 2*C/r*‖v‖+2*C/r*‖v‖ := add_le_add hh hh0
        _ = _ := by ring
    have hh:=Complex.norm_deriv_le_div_of_mapsTo_ball hg hmaps hr
    have hvd := (hfirst v hv).differentiableAt (isOpen_ball.mem_nhds hz)
    have h0d := (hfirst 0 hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have he : deriv g 0=deriv (fun u:ℂ=>f u v) 0-deriv (fun u:ℂ=>f u 0) 0 := deriv_sub hvd h0d
    rw [he] at hh
    apply hh.trans_eq
    field_simp
  apply norm_deriv_le_of_lip' (by positivity : 0≤4*C/r^2)
  filter_upwards [ball_mem_nhds (0:ℂ) hr] with v hv
  simpa only [sub_zero] using hderivdiff v hv

end
end GouMixedCauchy
