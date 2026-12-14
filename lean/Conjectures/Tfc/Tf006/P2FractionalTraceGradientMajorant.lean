import Conjectures.Tfc.Tf006.P2FractionalTraceGradientHeight
import Conjectures.Tfc.Tf006.P2FractionalTraceGradientIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# A genuine near/far envelope for the actual trace-gradient limit

F044 / TF006. The bounded cutoff retains the density cancellation near zero
and boundedness at infinity. The whole-space far estimate explicitly uses
alpha < 1. This module pays an actual L1 error envelope and scalar DCT;
it does not assume an original derivative, C1 trace or Hamiltonian identity.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

def traceGradientMajorant (N : ℕ) (alpha beta H K : ℝ) (z : Space N) : ℝ :=
  ‖rieszTraceGradient N alpha z‖ * min (H * ‖z‖ ^ beta) (2 * K)

def traceGradientLimitError (N : ℕ) (alpha beta H K y : ℝ) (z : Space N) : ℝ :=
  ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ *
    min (H * ‖z‖ ^ beta) (2 * K)

private theorem traceGradient_cutoff_nonneg {N : ℕ} {beta H K : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (z : Space N) :
    0 ≤ min (H * ‖z‖ ^ beta) (2 * K) :=
  le_min (mul_nonneg hH (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)

/-- The true bounded density envelope is finite both near the pole and at infinity. -/
theorem traceGradientMajorant_integrable {N : ℕ} (hN : 1 ≤ N)
    {alpha beta H K : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (ha1 : alpha < 1) (hb : 1 - alpha < beta) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    Integrable (traceGradientMajorant N alpha beta H K) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let C : ℝ := rieszConstant N alpha * ((N : ℝ) - alpha)
  have hC : 0 ≤ C := mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hmeas : AEStronglyMeasurable (traceGradientMajorant N alpha beta H K)
      (lebesgue N) := by
    have hcut : Measurable (fun z : Space N => min (H * ‖z‖ ^ beta) (2 * K)) :=
      (measurable_const.mul (measurable_norm.pow measurable_const)).min measurable_const
    exact ((rieszTraceGradient_measurable N alpha).norm.mul hcut).aestronglyMeasurable
  have hnonneg (z : Space N) : 0 ≤ traceGradientMajorant N alpha beta H K z :=
    mul_nonneg (norm_nonneg _) (traceGradient_cutoff_nonneg hH hK z)
  have hnearbound (z : Space N) : ‖traceGradientMajorant N alpha beta H K z‖ ≤
      (C * H) * ‖z‖ ^ (alpha - (N : ℝ) - 1 + beta) := by
    rw [Real.norm_of_nonneg (hnonneg z)]
    by_cases hz : z = 0
    · subst z
      have hg : rieszTraceGradient N alpha (0 : Space N) = 0 := by
        simp [rieszTraceGradient, TfcTf000.NewtonHarmonic.normPowerGradient]
      simp only [traceGradientMajorant, hg, norm_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hC hH) (Real.rpow_nonneg (show (0 : ℝ) ≤ 0 from le_rfl) _)
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      unfold traceGradientMajorant
      rw [rieszTraceGradient_norm ha haN]
      calc
        _ ≤ (C * ‖z‖ ^ (alpha - (N : ℝ) - 1)) * (H * ‖z‖ ^ beta) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hC (Real.rpow_nonneg hn.le _))
        _ = (C * H) * (‖z‖ ^ (alpha - (N : ℝ) - 1) * ‖z‖ ^ beta) := by ring
        _ = _ := by rw [← Real.rpow_add hn]
  have hnear : IntegrableOn (traceGradientMajorant N alpha beta H K)
      (Metric.ball (0 : Space N) 2) (lebesgue N) := by
    have hdim : 1 ≤ Module.finrank ℝ (Space N) := by simpa [Space] using hN
    have hsing : (N : ℝ) + 1 - alpha - beta < (Module.finrank ℝ (Space N) : ℝ) := by
      simp only [finrank_euclideanSpace_fin]
      linarith
    apply integrableOn_ball_of_norm_le_rpow hdim hsing (C := C * H) ?_ hmeas
    exact Eventually.of_forall fun z => by
      rw [show -((N : ℝ) + 1 - alpha - beta) = alpha - (N : ℝ) - 1 + beta by ring]
      exact hnearbound z
  have hfarbound (z : Space N) : ‖traceGradientMajorant N alpha beta H K z‖ ≤
      (2 * K * C) * ‖z‖ ^ (alpha - (N : ℝ) - 1) := by
    rw [Real.norm_of_nonneg (hnonneg z)]
    unfold traceGradientMajorant
    rw [rieszTraceGradient_norm ha haN]
    calc
      _ ≤ (C * ‖z‖ ^ (alpha - (N : ℝ) - 1)) * (2 * K) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))
      _ = _ := by ring
  have hfar : IntegrableOn (traceGradientMajorant N alpha beta H K)
      (Metric.closedBall (0 : Space N) 1)ᶜ (lebesgue N) := by
    have hP := norm_rpow_spatial_tail_integrable hN (by norm_num : (0 : ℝ) < 1)
      (by linarith : (N : ℝ) + (alpha - (N : ℝ) - 1) < 0)
    apply (hP.const_mul (2 * K * C)).mono' hmeas.restrict
    exact Eventually.of_forall hfarbound
  have hcover : Metric.ball (0 : Space N) 2 ∪ (Metric.closedBall (0 : Space N) 1)ᶜ = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · exact Or.inl (mem_ball_zero_iff.mpr (by linarith))
    · exact Or.inr (by simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using hz)
  have hI := integrableOn_union.mpr ⟨hnear, hfar⟩
  rw [hcover, integrableOn_univ] at hI
  exact hI

/-- The actual operator error is dominated by twice the true finite envelope. -/
theorem traceGradientLimitError_bound {N : ℕ} {alpha beta H K y : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hy : 0 < y) (z : Space N) :
    0 ≤ traceGradientLimitError N alpha beta H K y z ∧
    ‖traceGradientLimitError N alpha beta H K y z‖ ≤
      2 * traceGradientMajorant N alpha beta H K z := by
  have hcut := traceGradient_cutoff_nonneg (beta := beta) hH hK z
  have hg : ‖extendedRieszSpatialGradient N alpha z y‖ ≤ ‖rieszTraceGradient N alpha z‖ := by
    by_cases hz : z = 0
    · subst z
      simp [extendedRieszSpatialGradient, rieszTraceGradient, TfcTf000.NewtonHarmonic.normPowerGradient]
    · exact extendedRieszSpatialGradient_norm_le_trace ha haN hz hy
  have he : ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ ≤
      2 * ‖rieszTraceGradient N alpha z‖ :=
    (norm_sub_le _ _).trans (by linarith)
  have hE : 0 ≤ traceGradientLimitError N alpha beta H K y z := mul_nonneg (norm_nonneg _) hcut
  refine ⟨hE, ?_⟩
  rw [Real.norm_of_nonneg hE]
  change ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ *
    min (H * ‖z‖ ^ beta) (2 * K) ≤ 2 *
      (‖rieszTraceGradient N alpha z‖ * min (H * ‖z‖ ^ beta) (2 * K))
  calc
    _ ≤ (2 * ‖rieszTraceGradient N alpha z‖) * min (H * ‖z‖ ^ beta) (2 * K) :=
      mul_le_mul_of_nonneg_right he hcut
    _ = _ := by ring

/-- Genuine measurable scalar error at every positive height. -/
theorem traceGradientLimitError_measurable (N : ℕ) (alpha beta H K : ℝ)
    {y : ℝ} (hy : 0 < y) :
    Measurable (traceGradientLimitError N alpha beta H K y) := by
  have hcut : Measurable (fun z : Space N => min (H * ‖z‖ ^ beta) (2 * K)) :=
    (measurable_const.mul (measurable_norm.pow measurable_const)).min measurable_const
  exact (((extendedRieszSpatialGradient_continuous N alpha hy).measurable.sub
    (rieszTraceGradient_measurable N alpha)).norm.mul hcut)

/-- True error-row L1 is explicit before taking its integral. -/
theorem traceGradientLimitError_integrable {N : ℕ} (hN : 1 ≤ N)
    {alpha beta H K y : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (ha1 : alpha < 1) (hb : 1 - alpha < beta) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hy : 0 < y) :
    Integrable (traceGradientLimitError N alpha beta H K y) (lebesgue N) := by
  apply ((traceGradientMajorant_integrable hN ha haN ha1 hb hH hK).const_mul 2).mono'
    (traceGradientLimitError_measurable N alpha beta H K hy).aestronglyMeasurable
  exact Eventually.of_forall fun z => (traceGradientLimitError_bound ha haN hH hK hy z).2

/-- The true integral error tends to zero by a paid near/far dominated convergence argument. -/
theorem traceGradientLimitError_integral_tendsto_zero {N : ℕ} (hN : 1 ≤ N)
    {alpha beta H K : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (ha1 : alpha < 1) (hb : 1 - alpha < beta) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    Tendsto (fun y : ℝ => ∫ z, traceGradientLimitError N alpha beta H K y z ∂lebesgue N)
      (𝓝[>] 0) (𝓝 0) := by
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hm : ∀ᶠ y : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (traceGradientLimitError N alpha beta H K y) (lebesgue N) :=
    hpos.mono fun y hy => (traceGradientLimitError_measurable N alpha beta H K hy).aestronglyMeasurable
  have hbnd : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᵐ z ∂lebesgue N,
      ‖traceGradientLimitError N alpha beta H K y z‖ ≤ 2 * traceGradientMajorant N alpha beta H K z :=
    hpos.mono fun y hy => Eventually.of_forall fun z => (traceGradientLimitError_bound ha haN hH hK hy z).2
  have hlim : ∀ᵐ z ∂lebesgue N,
      Tendsto (fun y : ℝ => traceGradientLimitError N alpha beta H K y z) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    exact Eventually.of_forall fun z => by
      by_cases hz : z = 0
      · subst z
        simp only [traceGradientLimitError, extendedRieszSpatialGradient, rieszTraceGradient,
          TfcTf000.NewtonHarmonic.normPowerGradient, map_zero, smul_zero, sub_self, norm_zero, zero_mul]
        exact tendsto_const_nhds
      · have hconst : Tendsto (fun _ : ℝ => rieszTraceGradient N alpha z)
            (𝓝[>] 0) (𝓝 (rieszTraceGradient N alpha z)) := tendsto_const_nhds
        have hdiff : Tendsto (fun y : ℝ =>
            extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z)
            (𝓝[>] 0) (𝓝 (rieszTraceGradient N alpha z - rieszTraceGradient N alpha z)) :=
          (extendedRieszSpatialGradient_tendsto_trace N alpha hz).sub hconst
        have ht := hdiff.norm.mul
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => min (H * ‖z‖ ^ beta) (2 * K))
            (𝓝[>] 0) (𝓝 (min (H * ‖z‖ ^ beta) (2 * K))))
        simpa only [traceGradientLimitError, sub_self, norm_zero, zero_mul] using ht
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun z : Space N => 2 * traceGradientMajorant N alpha beta H K z) hm hbnd
    ((traceGradientMajorant_integrable hN ha haN ha1 hb hH hK).const_mul 2) hlim
  simpa only [integral_zero] using ht

end TfcTf000.P2Fractional
