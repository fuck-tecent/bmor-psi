import Conjectures.Tfc.Tf010.P2FractionalEnergySpatialTail
import Conjectures.Tfc.Tf010.P2FractionalRieszTrace
import Conjectures.Tfc.Tf010.P2FractionalSpatialConvolution
import Conjectures.Tfc.Tf010.P2FractionalTraceDerivativeKernel
import Conjectures.Tfc.Tf010.P2FractionalTraceGradientHeight
import Conjectures.Tfc.Tf010.P2FractionalTraceHolderBootstrap
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Mathlib.Topology.UniformSpace.UniformApproximation

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Genuine cancelled derivative-row integrability for original singular grounds

F044 / TF006. A conditional analytic helper retains its explicit modulus.
The actual original consumer derives that modulus by the finite nonlinear
bootstrap; it does not assume it of a ground. Near the pole the density
difference cancels the derivative singularity; the far row uses boundedness.
The output is true CLM-valued L1, not yet a potential derivative theorem.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

/-- The required actual cancelled row is finite once its genuine density modulus is supplied. -/
theorem traceGradient_cancelled_integrable_of_modulus {N : ℕ} (hN : 1 ≤ N)
    {alpha beta : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ha1 : alpha < 1)
    (hthreshold : 1 - alpha < beta) (hb1 : beta < 1) {rho : Profile N}
    (hc : Continuous rho) {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ x, ‖rho x‖ ≤ K)
    (hmodulus : HasUniformPowerModulus rho beta) (x : Space N) :
    Integrable (fun z : Space N => (rho (x - z) - rho x) • rieszTraceGradient N alpha z)
      (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  obtain ⟨H, hH, hmod⟩ := hmodulus
  let F : Space N → (Space N →L[ℝ] ℝ) :=
    fun z => (rho (x - z) - rho x) • rieszTraceGradient N alpha z
  let C : ℝ := rieszConstant N alpha * ((N : ℝ) - alpha)
  have hC : 0 ≤ C := mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hmeas : AEStronglyMeasurable F (lebesgue N) := by
    exact (((hc.comp (continuous_const.sub continuous_id)).measurable.sub measurable_const).smul
      (rieszTraceGradient_measurable N alpha)).aestronglyMeasurable
  have hnearbound : ∀ z : Space N, ‖F z‖ ≤
      (C * H) * ‖z‖ ^ (alpha - (N : ℝ) - 1 + beta) := by
    intro z
    by_cases hz : z = 0
    · subst z
      simp only [F, sub_zero, sub_self, zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg hC hH) (Real.rpow_nonneg (show (0 : ℝ) ≤ 0 from le_rfl) _)
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hm := hmod (x - z) x
      rw [show (x - z) - x = -z by abel, norm_neg] at hm
      change ‖(rho (x - z) - rho x) • rieszTraceGradient N alpha z‖ ≤ _
      rw [norm_smul, rieszTraceGradient_norm ha haN]
      calc
        _ ≤ (H * ‖z‖ ^ beta) * (C * ‖z‖ ^ (alpha - (N : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hm (mul_nonneg hC (Real.rpow_nonneg hn.le _))
        _ = (C * H) * (‖z‖ ^ (alpha - (N : ℝ) - 1) * ‖z‖ ^ beta) := by ring
        _ = _ := by rw [← Real.rpow_add hn]
  have hnear : IntegrableOn F (Metric.ball (0 : Space N) 2) (lebesgue N) := by
    have hdim : 1 ≤ Module.finrank ℝ (Space N) := by simpa [Space] using hN
    have hsing : (N : ℝ) + 1 - alpha - beta < (Module.finrank ℝ (Space N) : ℝ) := by
      simp only [finrank_euclideanSpace_fin]
      linarith
    apply integrableOn_ball_of_norm_le_rpow hdim hsing (C := C * H) ?_ hmeas
    exact Eventually.of_forall fun z => by
      rw [show -((N : ℝ) + 1 - alpha - beta) = alpha - (N : ℝ) - 1 + beta by ring]
      exact hnearbound z
  have hfarbound : ∀ z : Space N, ‖F z‖ ≤ (2 * K * C) * ‖z‖ ^ (alpha - (N : ℝ) - 1) := by
    intro z
    have hd : ‖rho (x - z) - rho x‖ ≤ 2 * K :=
      (norm_sub_le _ _).trans (by linarith [hbound (x - z), hbound x])
    change ‖(rho (x - z) - rho x) • rieszTraceGradient N alpha z‖ ≤ _
    rw [norm_smul, rieszTraceGradient_norm ha haN]
    calc
      _ ≤ (2 * K) * (C * ‖z‖ ^ (alpha - (N : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hd (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))
      _ = _ := by ring
  have hfar : IntegrableOn F (Metric.closedBall (0 : Space N) 1)ᶜ (lebesgue N) := by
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

/-- Every original singular-branch ground produces a truly finite derivative candidate row. -/
theorem ground_traceGradient_row_integrable {params : Parameters} (hp : OriginalSlice params)
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (ha1 : params.alpha < 1) (x : Space params.N) :
    Integrable (fun z : Space params.N =>
      (plasmaDensity (params := params) w (x - z) - plasmaDensity (params := params) w x) •
        rieszTraceGradient params.N params.alpha z) (lebesgue params.N) := by
  obtain ⟨beta, hthreshold, hb1, hmodulus⟩ := ground_plasmaDensity_holder_above_threshold hp w hu ha1
  obtain ⟨K, hK, hbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  exact traceGradient_cancelled_integrable_of_modulus hp.1 hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N ha1 hthreshold hb1 (plasmaDensity_continuous w hu hp.p_eq_two)
    hK hbound hmodulus x

end TfcTf000.P2Fractional
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

/-!
# The actual positive-height derivative has a finite cancelled row

F044 / TF006. In the singular alpha<1 branch the positive-height gradient
has true whole-space L1 and zero odd mass. Haar reflection of the already
proved derivative row then yields its cancelled density formula. Every
original ground discharges its density L1. No trace derivative is assumed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

/-- Actual whole-space gradient L1 precedes the real odd-mass cancellation. -/
theorem extendedRieszSpatialGradient_integrable_and_integral_zero {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ha1 : alpha < 1)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun z : Space N => extendedRieszSpatialGradient N alpha z y) (lebesgue N) ∧
      (∫ z, extendedRieszSpatialGradient N alpha z y ∂lebesgue N) = 0 := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let G : Space N → (Space N →L[ℝ] ℝ) := fun z => extendedRieszSpatialGradient N alpha z y
  let C : ℝ := rieszConstant N alpha * ((N : ℝ) - alpha)
  have hC : 0 ≤ C := mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hm : AEStronglyMeasurable G (lebesgue N) :=
    (extendedRieszSpatialGradient_continuous N alpha hy).measurable.aestronglyMeasurable
  have hbound (z : Space N) : ‖G z‖ ≤ C * ‖z‖ ^ (alpha - (N : ℝ) - 1) := by
    have hd : ‖G z‖ ≤ ‖rieszTraceGradient N alpha z‖ := by
      by_cases hz : z = 0
      · subst z
        simp [G, extendedRieszSpatialGradient, rieszTraceGradient, TfcTf000.NewtonHarmonic.normPowerGradient]
      · exact extendedRieszSpatialGradient_norm_le_trace ha haN hz hy
    exact hd.trans_eq (rieszTraceGradient_norm ha haN z)
  have hnear : IntegrableOn G (Metric.ball (0 : Space N) 2) (lebesgue N) :=
    (extendedRieszSpatialGradient_finite_ball_cancellation N alpha hy 2).1
  have hfar : IntegrableOn G (Metric.closedBall (0 : Space N) 1)ᶜ (lebesgue N) := by
    have hP := norm_rpow_spatial_tail_integrable hN (by norm_num : (0 : ℝ) < 1)
      (by linarith : (N : ℝ) + (alpha - (N : ℝ) - 1) < 0)
    apply (hP.const_mul C).mono' hm.restrict
    exact Eventually.of_forall hbound
  have hcover : Metric.ball (0 : Space N) 2 ∪ (Metric.closedBall (0 : Space N) 1)ᶜ = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · exact Or.inl (mem_ball_zero_iff.mpr (by linarith))
    · exact Or.inr (by simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using hz)
  have hI := integrableOn_union.mpr ⟨hnear, hfar⟩
  rw [hcover, integrableOn_univ] at hI
  refine ⟨hI, ?_⟩
  have he : (∫ z, G z ∂lebesgue N) = -(∫ z, G z ∂lebesgue N) := by
    calc
      _ = ∫ z, G (0 - z) ∂lebesgue N := (integral_sub_left_eq_self G (lebesgue N) 0).symm
      _ = ∫ z, -G z ∂lebesgue N := integral_congr_ae (Eventually.of_forall fun z => by
        simp only [G, zero_sub, extendedRieszSpatialGradient_neg])
      _ = _ := integral_neg G
  ext v
  have hv := congrArg (fun L : Space N →L[ℝ] ℝ => L v) he
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply] at hv ⊢
  linarith

/-- A true finite cancelled row differentiates the actual positive-height convolution. -/
theorem rieszExtension_cancelled_hasFDerivAt {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ha1 : alpha < 1)
    {rho : Profile N} (hrho : Integrable rho (lebesgue N)) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun z : Space N =>
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y) (lebesgue N) ∧
    HasFDerivAt (fun w : Space N => rieszExtension alpha rho w y)
      (∫ z, (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) x := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hG := extendedRieszSpatialGradient_integrable_and_integral_zero hN ha haN ha1 hy
  have hraw := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hf : Integrable (fun z : Space N => rho (x - z) • extendedRieszSpatialGradient N alpha z y)
      (lebesgue N) := by
    apply (hraw.comp_sub_left x).congr
    exact Eventually.of_forall fun z => by
      dsimp only
      rw [show x - (x - z) = z by abel]
  have hconst : Integrable (fun z : Space N => rho x • extendedRieszSpatialGradient N alpha z y)
      (lebesgue N) := MeasureTheory.Integrable.fun_smul (rho x) hG.1
  have hcancel : Integrable (fun z : Space N =>
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y) (lebesgue N) := by
    apply (hf.sub hconst).congr
    exact Eventually.of_forall fun z => by
      dsimp only [Pi.sub_apply]
      exact (sub_smul (rho (x - z)) (rho x) (extendedRieszSpatialGradient N alpha z y)).symm
  have htransform : (∫ z, rho z • extendedRieszSpatialGradient N alpha (x - z) y ∂lebesgue N) =
      ∫ z, rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N := by
    calc
      _ = ∫ z, rho (x - z) • extendedRieszSpatialGradient N alpha (x - (x - z)) y ∂lebesgue N :=
        (integral_sub_left_eq_self
          (fun z : Space N => rho z • extendedRieszSpatialGradient N alpha (x - z) y)
          (lebesgue N) x).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => by
        dsimp only
        rw [show x - (x - z) = z by abel])
  have he : (∫ z, (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) =
      ∫ z, rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N := by
    calc
      _ = ∫ z, (rho (x - z) • extendedRieszSpatialGradient N alpha z y -
          rho x • extendedRieszSpatialGradient N alpha z y) ∂lebesgue N :=
        integral_congr_ae (Eventually.of_forall fun z => sub_smul _ _ _)
      _ = (∫ z, rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
          ∫ z, rho x • extendedRieszSpatialGradient N alpha z y ∂lebesgue N := integral_sub hf hconst
      _ = _ := by rw [integral_smul, hG.2, smul_zero, sub_zero]
  exact ⟨hcancel, (rieszExtension_hasFDerivAt_spatial ha haN hrho x hy).congr_fderiv
    (htransform.trans he.symm)⟩

/-- Every actual original singular ground supplies the true cancelled derivative row. -/
theorem ground_rieszExtension_cancelled_hasFDerivAt {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : params.alpha < 1) (x : Space params.N)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun z : Space params.N =>
      (plasmaDensity (params := params) w (x - z) - plasmaDensity (params := params) w x) •
        extendedRieszSpatialGradient params.N params.alpha z y) (lebesgue params.N) ∧
    HasFDerivAt (fun v : Space params.N =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) v y)
      (∫ z, (plasmaDensity (params := params) w (x - z) - plasmaDensity (params := params) w x) •
        extendedRieszSpatialGradient params.N params.alpha z y ∂lebesgue params.N) x :=
  rieszExtension_cancelled_hasFDerivAt hp.1 hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N ha1
    (plasmaDensity_integrable w hu hp.p_eq_two) x hy

end TfcTf000.P2Fractional
end
end


section

/-!
# Actual original singular-branch potential C1 from genuine derivative limits

F044 / TF006. The bounded near/far error integral gives uniform convergence
of the true positive-height derivatives. The original density bootstrap,
L1 and pointwise trace pay every input of the derivative-limit theorem.
This is the alpha<1 branch only, not Hamiltonian or final uniqueness.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def cancelledTraceGradient (N : ℕ) (alpha : ℝ) (rho : Profile N) (x : Space N) :
    Space N →L[ℝ] ℝ :=
  ∫ z, (rho (x - z) - rho x) • rieszTraceGradient N alpha z ∂lebesgue N

def cancelledHeightGradient (N : ℕ) (alpha : ℝ) (rho : Profile N) (y : ℝ) (x : Space N) :
    Space N →L[ℝ] ℝ :=
  ∫ z, (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N

private theorem cancelledGradient_error_bound {N : ℕ} (hN : 1 ≤ N)
    {alpha beta H K : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (ha1 : alpha < 1) (hb : 1 - alpha < beta) (hb1 : beta < 1)
    {rho : Profile N} (hc : Continuous rho) (hrho : Integrable rho (lebesgue N))
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hbound : ∀ x, ‖rho x‖ ≤ K)
    (hmod : ∀ a b, ‖rho a - rho b‖ ≤ H * ‖a - b‖ ^ beta)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖cancelledHeightGradient N alpha rho y x - cancelledTraceGradient N alpha rho x‖ ≤
      ∫ z, traceGradientLimitError N alpha beta H K y z ∂lebesgue N := by
  have ht : Integrable (fun z : Space N => (rho (x - z) - rho x) • rieszTraceGradient N alpha z)
      (lebesgue N) :=
    traceGradient_cancelled_integrable_of_modulus hN ha haN ha1 hb hb1 hc hK hbound ⟨H, hH, hmod⟩ x
  have hh := (rieszExtension_cancelled_hasFDerivAt hN ha haN ha1 hrho x hy).1
  unfold cancelledHeightGradient cancelledTraceGradient
  rw [← integral_sub hh ht]
  apply norm_integral_le_of_norm_le (traceGradientLimitError_integrable hN ha haN ha1 hb hH hK hy)
  exact Eventually.of_forall fun z => by
    have hm := hmod (x - z) x
    rw [show (x - z) - x = -z by abel, norm_neg] at hm
    have hk : ‖rho (x - z) - rho x‖ ≤ 2 * K :=
      (norm_sub_le _ _).trans (by linarith [hbound (x - z), hbound x])
    have hd : ‖rho (x - z) - rho x‖ ≤ min (H * ‖z‖ ^ beta) (2 * K) := le_min hm hk
    have hs : (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y -
        (rho (x - z) - rho x) • rieszTraceGradient N alpha z =
        (rho (x - z) - rho x) •
          (extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z) := by
      ext v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
      ring
    rw [hs, norm_smul]
    change ‖rho (x - z) - rho x‖ *
      ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ ≤
        ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ *
          min (H * ‖z‖ ^ beta) (2 * K)
    exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- The actual cancelled positive-height derivative converges uniformly with every analytic input paid. -/
theorem cancelledHeightGradient_tendstoUniformly {N : ℕ} (hN : 1 ≤ N)
    {alpha beta K : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ha1 : alpha < 1)
    (hb : 1 - alpha < beta) (hb1 : beta < 1) {rho : Profile N}
    (hc : Continuous rho) (hrho : Integrable rho (lebesgue N))
    (hK : 0 ≤ K) (hbound : ∀ x, ‖rho x‖ ≤ K) (hmod : HasUniformPowerModulus rho beta) :
    TendstoUniformly (cancelledHeightGradient N alpha rho) (cancelledTraceGradient N alpha rho)
      (𝓝[>] 0) := by
  obtain ⟨H, hH, hm⟩ := hmod
  have hE := traceGradientLimitError_integral_tendsto_zero hN ha haN ha1 hb hH hK
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  rw [Metric.tendstoUniformly_iff]
  intro epsilon hepsilon
  have hs : ∀ᶠ y : ℝ in 𝓝[>] 0,
      (∫ z, traceGradientLimitError N alpha beta H K y z ∂lebesgue N) < epsilon :=
    hE.eventually (gt_mem_nhds hepsilon)
  filter_upwards [hpos, hs] with y hy hsmall
  intro x
  rw [dist_eq_norm, norm_sub_rev]
  exact (cancelledGradient_error_bound hN ha haN ha1 hb hb1 hc hrho hH hK hbound hm x hy).trans_lt hsmall

private theorem ground_cancelledGradient_tendstoUniformly {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : params.alpha < 1) :
    TendstoUniformly (cancelledHeightGradient params.N params.alpha (plasmaDensity (params := params) w))
      (cancelledTraceGradient params.N params.alpha (plasmaDensity (params := params) w)) (𝓝[>] 0) := by
  obtain ⟨beta, hb, hb1, hmod⟩ := ground_plasmaDensity_holder_above_threshold hp w hu ha1
  obtain ⟨K, hK, hbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  exact cancelledHeightGradient_tendstoUniformly hp.1 hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N ha1 hb hb1 (plasmaDensity_continuous w hu hp.p_eq_two)
    (plasmaDensity_integrable w hu hp.p_eq_two) hK hbound hmod

/-- The actual original potential derivative is obtained from genuine functions, not assumed. -/
theorem ground_potential_hasFDerivAt_singular {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : params.alpha < 1) (x : Space params.N) :
    HasFDerivAt (potential params u)
      (cancelledTraceGradient params.N params.alpha (plasmaDensity (params := params) w) x) x := by
  have hU := ground_cancelledGradient_tendstoUniformly hp w hu ha1
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hD : ∀ᶠ p : ℝ × Space params.N in (𝓝[>] 0) ×ˢ 𝓝 x,
      HasFDerivAt (fun v : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v p.1)
        (cancelledHeightGradient params.N params.alpha (plasmaDensity (params := params) w) p.1 p.2) p.2 := by
    have htrue : ∀ᶠ v : Space params.N in 𝓝 x, True := Eventually.of_forall fun _ => True.intro
    exact (hpos.prod_mk htrue).mono fun p hp' =>
      (ground_rieszExtension_cancelled_hasFDerivAt hp w hu ha1 p.2 hp'.1).2
  have htrace : ∀ᶠ v : Space params.N in 𝓝 x,
      Tendsto (fun y : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) v y)
        (𝓝[>] 0) (𝓝 (potential params u v)) :=
    Eventually.of_forall fun v => ground_rieszExtension_tendsto_potential w hu hp.p_eq_two v
  exact hasFDerivAt_of_tendstoUniformlyOnFilter
    (hU.tendstoUniformlyOnFilter.mono_right le_top) hD htrace

/-- Every original alpha<1 ground has a genuine global C1 potential, including the origin and free boundary. -/
theorem ground_potential_contDiff_one_singular {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : params.alpha < 1) :
    ContDiff ℝ 1 (potential params u) := by
  have hU := ground_cancelledGradient_tendstoUniformly hp w hu ha1
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hc : ∀ᶠ y : ℝ in 𝓝[>] 0,
      Continuous (cancelledHeightGradient params.N params.alpha (plasmaDensity (params := params) w) y) := by
    refine hpos.mono fun y hy => ?_
    have he : (fderiv ℝ (fun v : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v y)) =
        cancelledHeightGradient params.N params.alpha (plasmaDensity (params := params) w) y := by
      funext v
      exact (ground_rieszExtension_cancelled_hasFDerivAt hp w hu ha1 v hy).2.fderiv
    rw [← he]
    exact continuous_iff_continuousAt.mpr fun v =>
      (rieszExtension_fderiv_hasFDerivAt_spatial hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
        (plasmaDensity_integrable w hu hp.p_eq_two) v hy).continuousAt
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨_, hU.continuous hc.frequently, ?_⟩
  intro x
  exact ground_potential_hasFDerivAt_singular hp w hu ha1 x

end TfcTf000.P2Fractional
end
end
end
