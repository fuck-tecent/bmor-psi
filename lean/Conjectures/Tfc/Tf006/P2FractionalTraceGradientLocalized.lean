import Conjectures.Tfc.Tf006.P2FractionalTraceGradientNear
import Conjectures.Tfc.Tf006.P2FractionalTraceGradientFar
import Conjectures.Tfc.Tf006.P2FractionalSpatialConvolution
import Conjectures.Tfc.Tf006.P2FractionalTraceHolderBootstrap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# A genuine localized trace derivative and its uniform positive-height limit

F044 / TF006. Constant-gradient cancellation stays inside the finite unit
ball. The far row keeps the actual L1 density. Every near/far integral is
paid before subtraction, and the true positive-height derivative is then
identified with these two finite pieces. No alpha<1 global-tail lemma is
used and no original trace derivative is assumed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

def localizedTraceGradient (N : ℕ) (alpha : ℝ) (rho : Profile N) (x : Space N) :
    Space N →L[ℝ] ℝ :=
  (∫ z in Metric.ball (0 : Space N) 1,
    (rho (x - z) - rho x) • rieszTraceGradient N alpha z ∂lebesgue N) +
  ∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
    rho (x - z) • rieszTraceGradient N alpha z ∂lebesgue N

def localizedHeightGradient (N : ℕ) (alpha : ℝ) (rho : Profile N) (y : ℝ) (x : Space N) :
    Space N →L[ℝ] ℝ :=
  (∫ z in Metric.ball (0 : Space N) 1,
    (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) +
  ∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
    rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N

/-- Finite ball cancellation and true raw-density L1 identify the actual derivative. -/
theorem rieszExtension_localized_hasFDerivAt {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun z : Space N =>
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y)
        (Metric.ball 0 1) (lebesgue N) ∧
    HasFDerivAt (fun v : Space N => rieszExtension alpha rho v y)
      (localizedHeightGradient N alpha rho y x) x := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hraw := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hf : Integrable (fun z : Space N => rho (x - z) • extendedRieszSpatialGradient N alpha z y)
      (lebesgue N) := by
    apply (hraw.comp_sub_left x).congr
    exact Eventually.of_forall fun z => by
      dsimp only
      rw [show x - (x - z) = z by abel]
  have hG := extendedRieszSpatialGradient_finite_ball_cancellation N alpha hy 1
  have hconst : IntegrableOn (fun z : Space N => rho x • extendedRieszSpatialGradient N alpha z y)
      (Metric.ball 0 1) (lebesgue N) := MeasureTheory.Integrable.fun_smul (rho x) hG.1
  have hcancel : IntegrableOn (fun z : Space N =>
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y)
        (Metric.ball 0 1) (lebesgue N) := by
    apply (hf.integrableOn.sub hconst).congr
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
  have hnear : (∫ z in Metric.ball (0 : Space N) 1,
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) =
      ∫ z in Metric.ball (0 : Space N) 1,
        rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N := by
    calc
      _ = ∫ z in Metric.ball (0 : Space N) 1,
          (rho (x - z) • extendedRieszSpatialGradient N alpha z y -
            rho x • extendedRieszSpatialGradient N alpha z y) ∂lebesgue N :=
        integral_congr_ae (Eventually.of_forall fun z => sub_smul _ _ _)
      _ = (∫ z in Metric.ball (0 : Space N) 1,
          rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
          ∫ z in Metric.ball (0 : Space N) 1,
            rho x • extendedRieszSpatialGradient N alpha z y ∂lebesgue N :=
        integral_sub hf.integrableOn hconst
      _ = _ := by rw [integral_smul, hG.2, smul_zero, sub_zero]
  have he : localizedHeightGradient N alpha rho y x =
      ∫ z, rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N := by
    unfold localizedHeightGradient
    rw [hnear]
    exact integral_add_compl measurableSet_ball hf
  exact ⟨hcancel, (rieszExtension_hasFDerivAt_spatial ha haN hrho x hy).congr_fderiv
    (htransform.trans he.symm)⟩

/-- Every finite near/far row is paid before this actual spatially uniform error bound. -/
theorem localizedHeightGradient_error_bound {N : ℕ} (hN : 1 ≤ N) {alpha beta H : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb0 : 0 < beta) (hb : 1 - alpha < beta) (hb1 : beta < 1)
    {rho : Profile N} (hc : Continuous rho) (hrho : Integrable rho (lebesgue N))
    (hH : 0 ≤ H) (hmod : ∀ a b, ‖rho a - rho b‖ ≤ H * ‖a - b‖ ^ beta)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖localizedHeightGradient N alpha rho y x - localizedTraceGradient N alpha rho x‖ ≤
      (∫ z, traceGradientNearError N alpha beta H y z ∂lebesgue N) +
        (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
          (∫ z, ‖rho z‖ ∂lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have htnear := traceGradient_near_cancelled_integrable hN ha haN hb0 hb hb1 hc hH hmod x
  have hhnear := (rieszExtension_localized_hasFDerivAt ha haN hrho x hy).1
  have hnear : ‖(∫ z in Metric.ball (0 : Space N) 1,
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
      ∫ z in Metric.ball (0 : Space N) 1,
        (rho (x - z) - rho x) • rieszTraceGradient N alpha z ∂lebesgue N‖ ≤
      ∫ z, traceGradientNearError N alpha beta H y z ∂lebesgue N := by
    rw [← integral_sub hhnear htnear, ← integral_indicator measurableSet_ball]
    apply norm_integral_le_of_norm_le
      (traceGradientNearError_integrable hN ha haN hb0 hb hb1 hH hy)
    exact Eventually.of_forall fun z => by
      by_cases hz : z ∈ Metric.ball (0 : Space N) 1
      · simp only [traceGradientNearError, indicator_of_mem hz, Pi.sub_apply]
        have hs : (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y -
            (rho (x - z) - rho x) • rieszTraceGradient N alpha z =
            (rho (x - z) - rho x) •
              (extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z) := by
          ext v
          simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
          ring
        rw [hs, norm_smul]
        have hm := hmod (x - z) x
        rw [show (x - z) - x = -z by abel, norm_neg] at hm
        calc
          _ ≤ (H * ‖z‖ ^ beta) *
              ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ :=
            mul_le_mul_of_nonneg_right hm (norm_nonneg _)
          _ = _ := by ring
      · simp only [traceGradientNearError, indicator_of_notMem hz, norm_zero, le_refl]
  have hraw := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hhfar : IntegrableOn (fun z : Space N => rho (x - z) • extendedRieszSpatialGradient N alpha z y)
      (Metric.ball 0 1)ᶜ (lebesgue N) := by
    have hh : Integrable (fun z : Space N => rho (x - z) • extendedRieszSpatialGradient N alpha z y)
        (lebesgue N) := by
      apply (hraw.comp_sub_left x).congr
      exact Eventually.of_forall fun z => by
        dsimp only
        rw [show x - (x - z) = z by abel]
    exact hh.integrableOn
  have htfar := traceGradient_far_row_integrable ha haN hrho x
  have hefar : ((∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
      rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
      ∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
        rho (x - z) • rieszTraceGradient N alpha z ∂lebesgue N) =
      ∫ z in (Metric.ball (0 : Space N) 1)ᶜ, rho (x - z) •
        (extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z) ∂lebesgue N := by
    rw [← integral_sub hhfar htfar]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only [Pi.sub_apply]
      ext v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
      ring
  have hfar := (farHeightGradient_trace_error_bound ha haN hrho x hy).2
  unfold localizedHeightGradient localizedTraceGradient
  calc
    _ = ‖((∫ z in Metric.ball (0 : Space N) 1,
          (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
          ∫ z in Metric.ball (0 : Space N) 1,
            (rho (x - z) - rho x) • rieszTraceGradient N alpha z ∂lebesgue N) +
        ((∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
          rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
          ∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
            rho (x - z) • rieszTraceGradient N alpha z ∂lebesgue N)‖ := by
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hnear (by rw [hefar]; exact hfar))

/-- The genuine localized derivative limit is uniform for every density with a paid modulus. -/
theorem localizedHeightGradient_tendstoUniformly {N : ℕ} (hN : 1 ≤ N) {alpha beta : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb0 : 0 < beta) (hb : 1 - alpha < beta) (hb1 : beta < 1) {rho : Profile N}
    (hc : Continuous rho) (hrho : Integrable rho (lebesgue N))
    (hmod : HasUniformPowerModulus rho beta) :
    TendstoUniformly (localizedHeightGradient N alpha rho) (localizedTraceGradient N alpha rho)
      (𝓝[>] 0) := by
  obtain ⟨H, hH, hm⟩ := hmod
  have hnear := traceGradientNearError_integral_tendsto_zero hN ha haN hb0 hb hb1 hH
  have hcont : Continuous (fun y : ℝ =>
      (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
        (∫ z, ‖rho z‖ ∂lebesgue N)) :=
    (continuous_const.mul (continuous_id.pow 2)).mul continuous_const
  have hfar : Tendsto (fun y : ℝ => (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
      (∫ z, ‖rho z‖ ∂lebesgue N)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [zero_pow two_ne_zero, mul_zero, zero_mul] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have htotal : Tendsto (fun y : ℝ =>
      (∫ z, traceGradientNearError N alpha beta H y z ∂lebesgue N) +
        (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
          (∫ z, ‖rho z‖ ∂lebesgue N)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [zero_add] using hnear.add hfar
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  rw [Metric.tendstoUniformly_iff]
  intro epsilon hepsilon
  have hsmall := htotal.eventually (gt_mem_nhds hepsilon)
  filter_upwards [hpos, hsmall] with y hy hsmall
  intro x
  rw [dist_eq_norm, norm_sub_rev]
  exact (localizedHeightGradient_error_bound hN ha haN hb0 hb hb1 hc hrho hH hm x hy).trans_lt hsmall

end TfcTf000.P2Fractional
