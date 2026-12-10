import Mathlib
open Metric
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceCauchyDifference : (by
  classical
  exact
    ∀ (f : ℂ → ℂ) (B : ℝ),
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (3/4)) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) (1/2), ‖f z‖ ≤ B) →
      ∀ z ∈ Metric.closedBall (0 : ℂ) (1/4), ‖f z-f 0‖ ≤ 4*B*‖z‖) := by
  intro f B hf hB z hz
  have incl {w u:ℂ} (hw:w∈closedBall (0:ℂ) (1/4)) (hu:u∈closedBall w (1/4)) :
      u∈closedBall (0:ℂ) (1/2) := by
    apply mem_closedBall.mpr
    linarith [dist_triangle u w 0,mem_closedBall.mp hw,mem_closedBall.mp hu]
  have bound (w:ℂ) (hw:w∈closedBall (0:ℂ) (1/4)) : ‖deriv f w‖ ≤ 4*B := by
    have hh : closedBall w (1/4) ⊆ ball (0:ℂ) (3/4) := fun u hu=>
      mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp (incl hw hu)) (by norm_num))
    have he := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/4)
      (hf.diffContOnCl_ball hh) (fun u hu=>hB u (incl hw (sphere_subset_closedBall hu)))
    exact he.trans_eq (by ring)
  have hd (w:ℂ) (hw:w∈closedBall (0:ℂ) (1/4)) : DifferentiableAt ℂ f w :=
    hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball.mpr
      (lt_of_le_of_lt (mem_closedBall.mp hw) (by norm_num))))
  simpa using (convex_closedBall (0:ℂ) (1/4)).norm_image_sub_le_of_norm_deriv_le hd bound
    (mem_closedBall_self (by norm_num)) hz