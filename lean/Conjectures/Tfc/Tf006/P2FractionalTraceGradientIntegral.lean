import Conjectures.Tfc.Tf006.P2FractionalTraceDerivativeKernel
import Conjectures.Tfc.Tf006.P2FractionalTraceHolderBootstrap
import Conjectures.Tfc.Tf006.P2FractionalEnergySpatialTail
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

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
