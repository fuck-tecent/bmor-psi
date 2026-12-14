import Conjectures.Tfc.Tf005.P2MassBallPair

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Continuity of the actual cap across tangency, including dimension one

The integrand remains the indicator of the literal intersection of two
Euclidean balls. A fixed finite ball dominates the nearby indicators.
Away from two null spheres, membership is locally constant in the two
parameters. Dominated convergence therefore pays genuine joint continuity
at every positive first radius and every real axial center. No model formula,
open-lens restriction, Hessian, or global convexity is an assumption here.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.P2Mass

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

theorem coordinateInsert_axis_continuous (N : ℕ) :
    Continuous (fun d : ℝ => coordinateInsert N d (0 : Space N)) := by
  unfold coordinateInsert
  fun_prop

theorem ballCapVolume_joint_continuousAt (N : ℕ) {r : ℝ} (hr : 0 < r) (d : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => ballCapVolume N z.1 1 z.2) (r, d) := by
  let F : (ℝ × ℝ) → Space (N + 1) → ℝ := fun z =>
    (Metric.ball 0 z.1 ∩ Metric.ball (coordinateInsert N z.2 0) 1).indicator
      (fun _ => (1 : ℝ))
  let B : Space (N + 1) → ℝ :=
    (Metric.ball (0 : Space (N + 1)) (r + 1)).indicator (fun _ => (1 : ℝ))
  have hB : Integrable B (lebesgue (N + 1)) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const measure_ball_lt_top.ne)
  have hmeas : ∀ᶠ z in 𝓝 (r, d), AEStronglyMeasurable (F z) (lebesgue (N + 1)) :=
    Eventually.of_forall fun z =>
      ((measurable_const : Measurable (fun _ : Space (N + 1) => (1 : ℝ))).indicator
        (measurableSet_ball.inter measurableSet_ball)).aestronglyMeasurable
  have hbound : ∀ᶠ z in 𝓝 (r, d), ∀ᵐ y ∂lebesgue (N + 1), ‖F z y‖ ≤ B y := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually
      (eventually_lt_nhds (show r < r + 1 by linarith))] with z hz
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ Metric.ball (0 : Space (N + 1)) z.1 ∩
          Metric.ball (coordinateInsert N z.2 0) 1
      · have hyB : y ∈ Metric.ball (0 : Space (N + 1)) (r + 1) :=
          lt_trans hy.1 hz
        simp only [F, B, indicator_of_mem hy, indicator_of_mem hyB, norm_one, le_refl]
      · simp only [F, indicator_of_notMem hy, norm_zero]
        by_cases hyB : y ∈ Metric.ball (0 : Space (N + 1)) (r + 1)
        · simp only [B, indicator_of_mem hyB, zero_le_one]
        · simp only [B, indicator_of_notMem hyB, le_refl]
  have hneR : ∀ᵐ y ∂lebesgue (N + 1), ‖y‖ ≠ r := by
    have hs : {y : Space (N + 1) | ‖y‖ = r} = Metric.sphere 0 r := by
      ext y
      simp only [mem_setOf_eq, Metric.mem_sphere, dist_zero_right]
    rw [ae_iff]
    simpa only [not_not, hs] using
      Measure.addHaar_sphere_of_ne_zero (lebesgue (N + 1)) 0 hr.ne'
  have hneD : ∀ᵐ y ∂lebesgue (N + 1), ‖y - coordinateInsert N d 0‖ ≠ 1 := by
    have hs : {y : Space (N + 1) | ‖y - coordinateInsert N d 0‖ = 1} =
        Metric.sphere (coordinateInsert N d 0) 1 := by
      ext y
      simp only [mem_setOf_eq, Metric.mem_sphere, dist_eq_norm]
    rw [ae_iff]
    simpa only [not_not, hs] using
      Measure.addHaar_sphere_of_ne_zero (lebesgue (N + 1))
        (coordinateInsert N d 0) (one_ne_zero : (1 : ℝ) ≠ 0)
  have hcont : ∀ᵐ y ∂lebesgue (N + 1), ContinuousAt (fun z => F z y) (r, d) := by
    filter_upwards [hneR, hneD] with y hyR hyD
    have hfirst : ∀ᶠ z : ℝ × ℝ in 𝓝 (r, d), (‖y‖ < z.1 ↔ ‖y‖ < r) := by
      by_cases hy : ‖y‖ < r
      · filter_upwards [continuous_fst.continuousAt.tendsto.eventually
          (eventually_gt_nhds hy)] with z hz
        simp only [hy, hz]
      · have hlt : r < ‖y‖ := lt_of_le_of_ne (not_lt.mp hy) hyR.symm
        filter_upwards [continuous_fst.continuousAt.tendsto.eventually
          (eventually_lt_nhds hlt)] with z hz
        have hz' : ¬‖y‖ < z.1 := not_lt_of_ge hz.le
        simp only [hy, hz']
    have hc : Continuous (fun z : ℝ × ℝ => ‖y - coordinateInsert N z.2 0‖) :=
      (continuous_const.sub ((coordinateInsert_axis_continuous N).comp continuous_snd)).norm
    have hsecond : ∀ᶠ z : ℝ × ℝ in 𝓝 (r, d),
        (‖y - coordinateInsert N z.2 0‖ < 1 ↔ ‖y - coordinateInsert N d 0‖ < 1) := by
      by_cases hy : ‖y - coordinateInsert N d 0‖ < 1
      · filter_upwards [hc.continuousAt.tendsto.eventually (eventually_lt_nhds hy)] with z hz
        simp only [hy, hz]
      · have hlt : 1 < ‖y - coordinateInsert N d 0‖ :=
          lt_of_le_of_ne (not_lt.mp hy) hyD.symm
        filter_upwards [hc.continuousAt.tendsto.eventually (eventually_gt_nhds hlt)] with z hz
        have hz' : ¬‖y - coordinateInsert N z.2 0‖ < 1 := not_lt_of_ge hz.le
        simp only [hy, hz']
    have heq : (fun z => F z y) =ᶠ[𝓝 (r, d)] (fun _ => F (r, d) y) := by
      filter_upwards [hfirst, hsecond] with z hz₁ hz₂
      simp only [F, indicator, mem_inter_iff, Metric.mem_ball, dist_eq_norm,
        sub_zero, hz₁, hz₂]
    exact continuousAt_const.congr_of_eventuallyEq heq
  have hc := continuousAt_of_dominated hmeas hbound hB hcont
  apply hc.congr_of_eventuallyEq
  exact Eventually.of_forall fun z =>
    (integral_indicator_one (measurableSet_ball.inter measurableSet_ball)).symm

theorem ballCapVolume_joint_continuousOn_positive (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => ballCapVolume N z.1 1 z.2) {z | 0 < z.1} :=
  fun z hz => (ballCapVolume_joint_continuousAt N hz z.2).continuousWithinAt

theorem ballCapVolume_distance_continuous (N : ℕ) {r : ℝ} (hr : 0 < r) :
    Continuous (ballCapVolume N r 1) :=
  continuous_iff_continuousAt.mpr fun d =>
    (ballCapVolume_joint_continuousAt N hr d).comp
      (continuousAt_const.prodMk continuousAt_id)

end TfcTf000.P2Mass
