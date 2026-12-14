import Mathlib
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.RiemannZetaFourthMomentAsymptotic

/- Adapted from lixiang90 and contributors. The vendored source and its Apache 2.0 license
are under lean/Migrated/lixiang90 in this repository. The auxiliary chapters retain the
declarations needed for the fourth moment. The endpoint transfer below is new. -/

open MeasureTheory Filter

private theorem fromPositiveLowerEndpoint (f : ℝ → ℝ) (k : ℝ) (hf : Continuous f)
    (H : Tendsto (fun T : ℝ => (∫ t in (1 : ℝ)..T, f t) / (T * (Real.log T)^4))
      atTop (nhds k)) :
    ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 10 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      |(∫ t in (0 : ℝ)..T, f t) - k*T*(Real.log T)^4| ≤ ε*T*(Real.log T)^4 := by
  have hscale : Tendsto (fun T : ℝ => T * (Real.log T)^4) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp Real.tendsto_log_atTop)
  have h0 : Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..1, f t) / (T * (Real.log T)^4))
      atTop (nhds 0) := tendsto_const_nhds.div_atTop hscale
  have hfull : Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, f t) / (T * (Real.log T)^4))
      atTop (nhds k) := by
    convert h0.add H using 1
    · funext T
      rw [← add_div, intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    · simp
  intro ε hε
  obtain ⟨T₁,h₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hfull) ε hε)
  refine ⟨max 10 T₁, le_max_left _ _, ?_⟩
  intro T hT
  have hT10 : 10 ≤ T := (le_max_left _ _).trans hT
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have hs : 0 < T * (Real.log T)^4 := mul_pos (by linarith) (pow_pos hl _)
  have h := h₁ T ((le_max_right _ _).trans hT)
  rw [Real.dist_eq] at h
  calc
    _ = |((∫ t in (0 : ℝ)..T, f t) / (T * (Real.log T)^4) - k) * (T * (Real.log T)^4)| := by
      congr 1
      rw [sub_mul, div_mul_cancel₀ _ hs.ne', mul_assoc]
    _ = _ := by
      rw [abs_mul, abs_of_pos hs]
    _ ≤ ε*T*(Real.log T)^4 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right h.le hs.le

/-- Ingham's fourth-moment asymptotic on the critical line. -/
theorem Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta : (
letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε →
  ∃ T0 : ℝ, 10 ≤ T0 ∧
    ∀ T : ℝ, T0 ≤ T →
      |(∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4) -
        (1 / (2 * Real.pi ^ 2)) * T * (Real.log T) ^ 4| ≤
        ε * T * (Real.log T) ^ 4) := by
  exact fromPositiveLowerEndpoint _ _ (AnalyticNumberTheory.RiemannZeta.continuous_riemannZeta_half.norm.pow 4) AnalyticNumberTheory.RiemannZeta.fourthMoment_riemannZeta_tendsto
