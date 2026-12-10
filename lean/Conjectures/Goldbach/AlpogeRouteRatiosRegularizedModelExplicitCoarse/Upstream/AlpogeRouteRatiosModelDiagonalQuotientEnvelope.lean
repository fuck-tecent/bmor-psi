import Mathlib

/- Adapted from Goldbach-Proofs/goldbach-proofs, revision e2cca9593b78168ebcf790f9d0c976cf1b43b1fe,
lean/Conjectures/Goldbach/AlpogeRouteRatiosModelDiagonalQuotientEnvelope.lean, git blob 6dd27dc1e0f53affd2fe2bffa00b73f119896db4.
Original declarations: Conjectures.Goldbach.AlpogeRouteRatiosModelDiagonalQuotientEnvelope. -/


theorem RegularizedModelCoarseSource.AlpogeRouteRatiosModelDiagonalQuotientEnvelope : (∀ (G : ℂ → ℂ) (M : ℝ), 0 ≤ M → G 0 = 0 →
      AnalyticOnNhd ℂ G (Metric.closedBall (0 : ℂ) (1/4)) →
      (∀ u : ℂ, ‖u‖ ≤ 1/4 → ‖G u‖ ≤ M) →
      let R : ℂ → ℂ := fun u => if u=0 then deriv G 0 else G u/u
      AnalyticOnNhd ℂ R (Metric.closedBall (0 : ℂ) (1/4)) ∧
        ∀ u : ℂ, ‖u‖ ≤ 1/4 → ‖R u‖ ≤ 4*M) := by
  intro G M hM hG0 hG hbound R
  have hR_eq : R = dslope G 0 := by
    ext u
    by_cases hu : u = 0
    · subst hu
      simp [R, dslope_same]
    · simp [R, hu, dslope_of_ne, slope_def_field, hG0]
  have hR_ana : AnalyticOnNhd ℂ R (Metric.closedBall (0 : ℂ) (1 / 4)) := by
    rw [hR_eq]
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      exact (hG 0 hu).dslope 0
    · have hGa : AnalyticAt ℂ G u := hG u hu
      have hdiv : AnalyticAt ℂ (fun z => G z / z) u :=
        hGa.div analyticAt_id hu0
      refine hdiv.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hu0] with z hz
      simp [dslope_of_ne, slope_def_field, hG0, hz]
  refine ⟨hR_ana, ?_⟩
  have hdiff : DiffContOnCl ℂ R (Metric.ball (0 : ℂ) (1 / 4)) := by
    refine ⟨hR_ana.differentiableOn.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball (0 : ℂ) (by norm_num : (1 / 4 : ℝ) ≠ 0)]
    exact hR_ana.continuousOn
  have hbdry : ∀ u ∈ Metric.sphere (0 : ℂ) (1 / 4), ‖R u‖ ≤ 4 * M := by
    intro u hu
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hu0 : u ≠ 0 := by
      intro h; subst h; norm_num at hu
    simp only [R, hu0, ↓reduceIte, norm_div, hu]
    have hGu : ‖G u‖ ≤ M := hbound u hu.le
    linarith
  intro u hu
  have hu_mem : u ∈ Metric.closedBall (0 : ℂ) (1 / 4) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hu
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff
    (by
      intro z hz
      rw [frontier_ball (0 : ℂ) (by norm_num : (1 / 4 : ℝ) ≠ 0)] at hz
      exact hbdry z hz)
    (by rwa [closure_ball (0 : ℂ) (by norm_num : (1 / 4 : ℝ) ≠ 0)])
