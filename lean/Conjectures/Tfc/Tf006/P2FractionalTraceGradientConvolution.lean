import Conjectures.Tfc.Tf006.P2FractionalTraceGradientHeight
import Conjectures.Tfc.Tf006.P2FractionalTraceGradientIntegral
import Conjectures.Tfc.Tf006.P2FractionalSpatialConvolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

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
