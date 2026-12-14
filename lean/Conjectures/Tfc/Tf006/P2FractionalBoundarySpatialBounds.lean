import Conjectures.Tfc.Tf006.P2FractionalSourceSpatialDerivatives
import Conjectures.Tfc.Tf006.P2FractionalEnergyKernelBounds
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual near-boundary spatial estimates for the original Hamiltonian

F044 / TF006, original consumer Section 6. A lower-order locally L1 Riesz
kernel bounds the genuine positive-height kernel gradient. Compact C1
source derivatives then give a uniform local first ray derivative bound
and a second ray derivative bound of order y^(alpha/2-1). Every derivative
is the literal derivative of the defined extension. These are the near
height majorants, rather than an assumed regularity class or Hamiltonian.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def boundarySpatialKernelCoefficient (N : ℕ) (alpha gamma : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) / rieszConstant N gamma

def boundarySpatialBallCoefficient (N : ℕ) (alpha gamma T : ℝ) : ℝ :=
  boundarySpatialKernelCoefficient N alpha gamma *
    (∫ z : Space N in Metric.ball 0 T, rieszKernel N gamma z ∂lebesgue N)

private theorem kernelBallIntegral_nonneg {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (T : ℝ) :
    0 ≤ ∫ z : Space N in Metric.ball 0 T, rieszKernel N alpha z ∂lebesgue N :=
  integral_nonneg (fun z => rieszKernel_nonneg ha haN z)

theorem boundarySpatialKernelCoefficient_pos {N : ℕ} {alpha gamma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hgN : gamma < (N : ℝ)) :
    0 < boundarySpatialKernelCoefficient N alpha gamma := by
  unfold boundarySpatialKernelCoefficient
  exact div_pos (mul_pos (rieszConstant_pos ha haN) (sub_pos.mpr haN))
    (rieszConstant_pos hg hgN)

/-- The actual gradient is bounded by a genuinely locally L1 lower-order kernel. -/
theorem extendedRieszSpatialGradient_le_lower_kernel {N : ℕ} {alpha gamma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hgN : gamma < (N : ℝ)) (hgap : alpha - 1 < gamma)
    {z : Space N} (hz : z ≠ 0) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialGradient N alpha z y‖ ≤
      boundarySpatialKernelCoefficient N alpha gamma * rieszKernel N gamma z *
        y ^ (alpha - gamma - 1) := by
  let B : ℝ := ‖z‖ ^ 2 + y ^ 2
  let p : ℝ := (gamma - (N : ℝ)) / 2
  let q : ℝ := (alpha - gamma - 1) / 2
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg ‖z‖, sq_pos_of_pos hy]
  have hp : p < 0 := by dsimp [p]; linarith
  have hq : q < 0 := by dsimp [q]; linarith
  have hsum : p + q = (alpha - (N : ℝ) - 1) / 2 := by dsimp [p, q]; ring
  have hpow : B ^ ((alpha - (N : ℝ) - 1) / 2) ≤
      ‖z‖ ^ (gamma - (N : ℝ)) * y ^ (alpha - gamma - 1) := by
    rw [← hsum, Real.rpow_add hB]
    have hpr : (‖z‖ ^ 2) ^ p = ‖z‖ ^ (gamma - (N : ℝ)) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg z)]
      norm_num only [Nat.cast_ofNat]
      congr 1
      dsimp [p]
      ring
    have hpy : (y ^ 2) ^ q = y ^ (alpha - gamma - 1) := by
      rw [← Real.rpow_natCast_mul hy.le]
      norm_num only [Nat.cast_ofNat]
      congr 1
      dsimp [q]
      ring
    calc
      _ ≤ (‖z‖ ^ 2) ^ p * (y ^ 2) ^ q :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hzpos)
          (by dsimp [B]; nlinarith [sq_nonneg y]) hp.le)
          (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy)
            (by dsimp [B]; nlinarith [sq_nonneg ‖z‖]) hq.le)
          (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg (sq_nonneg ‖z‖) _)
      _ = _ := by rw [hpr, hpy]
  have hC : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  calc
    _ ≤ rieszGradientEnvelope N alpha z y :=
      extendedRieszSpatialGradient_energy_bound ha haN z hy
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖z‖ ^ (gamma - (N : ℝ)) * y ^ (alpha - gamma - 1)) := by
      exact mul_le_mul_of_nonneg_left hpow hC
    _ = _ := by
      rw [rieszKernel_eq_of_ne_zero N gamma hz]
      unfold boundarySpatialKernelCoefficient
      field_simp [(rieszConstant_pos hg hgN).ne'] <;> ring

/-- The actual first source gradient is locally uniformly bounded through height zero. -/
theorem extensionSourceGradient_local_norm_bound {N : ℕ} (hN : 1 ≤ N)
    {alpha R L D : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hR : 0 < R) (hL : 0 ≤ L) (hD : 0 ≤ D) {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (hbound : ∀ z, ‖fderiv ℝ rho z‖ ≤ D)
    (hzero : ∀ z, R ≤ ‖z‖ → fderiv ℝ rho z = 0)
    {x : Space N} (hx : ‖x‖ ≤ L) {y : ℝ} (hy : 0 < y) :
    ‖extensionSourceGradient alpha rho x y‖ ≤
      D * (∫ z : Space N in Metric.ball 0 (L + R + 1), rieszKernel N alpha z ∂lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let T : ℝ := L + R + 1
  let J : Profile N := (Metric.ball (0 : Space N) T).indicator (rieszKernel N alpha)
  have hiJ : Integrable J (lebesgue N) :=
    (MeasureTheory.integrable_indicator_iff (f := rieszKernel N alpha)
      (μ := lebesgue N) measurableSet_ball).mpr (rieszKernel_integrableOn_ball hN ha haN T)
  have hJ : ∀ z, 0 ≤ J z := by
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space N) T
    · simpa only [J, indicator_of_mem hz] using rieszKernel_nonneg ha haN z
    · simp only [J, indicator_of_notMem hz, Pi.zero_apply, le_refl]
  have hB : Integrable (fun z : Space N => D * J (x - z)) (lebesgue N) :=
    (hiJ.comp_sub_left x).const_mul D
  have hn : ∀ᵐ z ∂lebesgue N,
      ‖extendedRieszKernel N alpha (x - z) y • fderiv ℝ rho z‖ ≤ D * J (x - z) := by
    filter_upwards [ae_sub_ne_zero N hN x] with z hzx
    by_cases hz : fderiv ℝ rho z = 0
    · rw [hz, smul_zero, norm_zero]
      exact mul_nonneg hD (hJ (x - z))
    · have hzR : ‖z‖ < R := lt_of_not_ge fun hn => hz (hzero z hn)
      have hin : x - z ∈ Metric.ball (0 : Space N) T := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (norm_sub_le x z).trans_lt (by dsimp [T]; linarith)
      rw [norm_smul, Real.norm_of_nonneg (extendedRieszKernel_nonneg ha haN (x - z) y),
        show J (x - z) = rieszKernel N alpha (x - z) from indicator_of_mem hin _]
      calc
        _ ≤ rieszKernel N alpha (x - z) * ‖fderiv ℝ rho z‖ :=
          mul_le_mul_of_nonneg_right (extendedRieszKernel_le_trace ha haN hzx y) (norm_nonneg _)
        _ ≤ rieszKernel N alpha (x - z) * D :=
          mul_le_mul_of_nonneg_left (hbound z) (rieszKernel_nonneg ha haN (x - z))
        _ = _ := mul_comm _ _
  have hi := extensionSourceGradient_row_integrable (alpha := alpha) hc hcompact x hy
  unfold extensionSourceGradient
  calc
    _ ≤ ∫ z, D * J (x - z) ∂lebesgue N := norm_integral_le_of_norm_le hB hn
    _ = D * ∫ z, J z ∂lebesgue N := by
      rw [integral_const_mul, integral_sub_left_eq_self J (lebesgue N) x]
    _ = _ := by rw [show (∫ z, J z ∂lebesgue N) =
        ∫ z in Metric.ball (0 : Space N) T, rieszKernel N alpha z ∂lebesgue N from
        integral_indicator measurableSet_ball]

/-- The genuine directional second source derivative has an integrable near-height growth rate. -/
theorem extensionDirectionalSourceHessian_near_norm_bound {N : ℕ} (hN : 1 ≤ N)
    {alpha gamma R L D : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hgN : gamma < (N : ℝ)) (hgap : alpha - 1 < gamma)
    (hR : 0 < R) (hL : 0 ≤ L) (hD : 0 ≤ D) {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (hbound : ∀ z, ‖fderiv ℝ rho z‖ ≤ D)
    (hzero : ∀ z, R ≤ ‖z‖ → fderiv ℝ rho z = 0)
    (theta : Space N) {x : Space N} (hx : ‖x‖ ≤ L) {y : ℝ} (hy : 0 < y) :
    ‖extensionDirectionalSourceHessian alpha rho theta x y‖ ≤
      (D * boundarySpatialBallCoefficient N alpha gamma (L + R + 1) * ‖theta‖) *
        y ^ (alpha - gamma - 1) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let T : ℝ := L + R + 1
  let J : Profile N := (Metric.ball (0 : Space N) T).indicator (rieszKernel N gamma)
  let A : ℝ := D * boundarySpatialKernelCoefficient N alpha gamma * ‖theta‖ *
    y ^ (alpha - gamma - 1)
  have hC : 0 ≤ boundarySpatialKernelCoefficient N alpha gamma :=
    (boundarySpatialKernelCoefficient_pos ha haN hg hgN).le
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg hD hC) (norm_nonneg theta))
    (Real.rpow_nonneg hy.le _)
  have hiJ : Integrable J (lebesgue N) :=
    (MeasureTheory.integrable_indicator_iff (f := rieszKernel N gamma)
      (μ := lebesgue N) measurableSet_ball).mpr (rieszKernel_integrableOn_ball hN hg hgN T)
  have hJ : ∀ z, 0 ≤ J z := by
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space N) T
    · simpa only [J, indicator_of_mem hz] using rieszKernel_nonneg hg hgN z
    · simp only [J, indicator_of_notMem hz, Pi.zero_apply, le_refl]
  have hB : Integrable (fun z : Space N => A * J (x - z)) (lebesgue N) :=
    (hiJ.comp_sub_left x).const_mul A
  have hn : ∀ᵐ z ∂lebesgue N,
      ‖(extendedRieszSpatialGradient N alpha (x - z) y) theta • fderiv ℝ rho z‖ ≤
        A * J (x - z) := by
    filter_upwards [ae_sub_ne_zero N hN x] with z hzx
    by_cases hz : fderiv ℝ rho z = 0
    · rw [hz, smul_zero, norm_zero]
      exact mul_nonneg hA (hJ (x - z))
    · have hzR : ‖z‖ < R := lt_of_not_ge fun hn => hz (hzero z hn)
      have hin : x - z ∈ Metric.ball (0 : Space N) T := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (norm_sub_le x z).trans_lt (by dsimp [T]; linarith)
      rw [norm_smul,
        show J (x - z) = rieszKernel N gamma (x - z) from indicator_of_mem hin _]
      calc
        _ ≤ (‖extendedRieszSpatialGradient N alpha (x - z) y‖ * ‖theta‖) *
            ‖fderiv ℝ rho z‖ :=
          mul_le_mul_of_nonneg_right
            ((extendedRieszSpatialGradient N alpha (x - z) y).le_opNorm theta) (norm_nonneg _)
        _ ≤ (‖extendedRieszSpatialGradient N alpha (x - z) y‖ * ‖theta‖) * D :=
          mul_le_mul_of_nonneg_left (hbound z) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ ((boundarySpatialKernelCoefficient N alpha gamma * rieszKernel N gamma (x - z) *
            y ^ (alpha - gamma - 1)) * ‖theta‖) * D :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (extendedRieszSpatialGradient_le_lower_kernel ha haN hg hgN hgap hzx hy)
              (norm_nonneg theta)) hD
        _ = _ := by dsimp [A]; ring
  have hi := extensionDirectionalSourceHessian_row_integrable (alpha := alpha) hc hcompact theta x hy
  unfold extensionDirectionalSourceHessian
  calc
    _ ≤ ∫ z, A * J (x - z) ∂lebesgue N := norm_integral_le_of_norm_le hB hn
    _ = A * ∫ z, J z ∂lebesgue N := by
      rw [integral_const_mul, integral_sub_left_eq_self J (lebesgue N) x]
    _ = _ := by
      rw [show (∫ z, J z ∂lebesgue N) =
        ∫ z in Metric.ball (0 : Space N) T, rieszKernel N gamma z ∂lebesgue N from
        integral_indicator measurableSet_ball]
      dsimp only [A, boundarySpatialBallCoefficient, T]
      ring

/-- Every original ground pays uniform first and genuine second ray derivative bounds, including N=1. -/
theorem ground_rieszExtension_ray_boundary_spatial_bounds {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ theta : Space params.N, ‖theta‖ = 1 → ∀ r : ℝ, |r| ≤ L → ∀ y : ℝ, 0 < y →
        |deriv (fun t : ℝ => rieszExtension params.alpha
          (plasmaDensity (params := params) w) (t • theta) y) r| ≤ C ∧
        |deriv (deriv (fun t : ℝ => rieszExtension params.alpha
          (plasmaDensity (params := params) w) (t • theta) y)) r| ≤
            D * y ^ (fractionalOrder params.alpha - 1) := by
  have ha := hp.isAdmissible.alpha_pos
  have haN := hp.isAdmissible.alpha_lt_N
  have hg := hp.order_pos_lt_one
  have hgN : fractionalOrder params.alpha < (params.N : ℝ) := by
    dsimp [fractionalOrder]
    linarith
  have hgap : params.alpha - 1 < fractionalOrder params.alpha := by
    dsimp [fractionalOrder]
    linarith [hp.2.2.1]
  obtain ⟨B, hB, hbound⟩ := ground_plasmaDensity_fderiv_bound hp w hu
  have hc := ground_plasmaDensity_contDiff_one hp w hu
  have hs := plasmaDensity_hasCompactSupport (params := params) w
  have hrho := plasmaDensity_integrable w hu hp.p_eq_two
  obtain ⟨R, hR, hRB⟩ := (hs.fderiv ℝ).isCompact.isBounded.exists_pos_norm_lt
  have hzero : ∀ z : Space params.N, R ≤ ‖z‖ →
      fderiv ℝ (plasmaDensity (params := params) w) z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport fun hmem => (not_lt_of_ge hz) (hRB z hmem)
  let C : ℝ := B * ∫ z : Space params.N in Metric.ball 0 (L + R + 1),
    rieszKernel params.N params.alpha z ∂lebesgue params.N
  let D : ℝ := B * boundarySpatialBallCoefficient params.N params.alpha
    (fractionalOrder params.alpha) (L + R + 1)
  have hC : 0 ≤ C := mul_nonneg hB (kernelBallIntegral_nonneg ha haN _)
  have hD : 0 ≤ D := mul_nonneg hB
    (mul_nonneg (boundarySpatialKernelCoefficient_pos ha haN hg.1 hgN).le
      (kernelBallIntegral_nonneg hg.1 hgN _))
  refine ⟨C, D, hC, hD, ?_⟩
  intro theta htheta r hr y hy
  have hx : ‖r • theta‖ ≤ L := by
    rw [norm_smul, htheta, mul_one, Real.norm_eq_abs]
    exact hr
  have hline : HasDerivAt (fun t : ℝ => t • theta) theta r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const theta
  have hfirst : HasDerivAt (fun t : ℝ => rieszExtension params.alpha
      (plasmaDensity (params := params) w) (t • theta) y)
      ((extensionSourceGradient params.alpha (plasmaDensity (params := params) w)
        (r • theta) y) theta) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hrem := ((rieszExtension_hasFDerivAt_source (alpha := params.alpha) hc hs (r • theta) hy).comp_hasDerivAt
      r hline).hasFDerivAt.isLittleOTVS
    exact hrem.congr_left fun a => by
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  constructor
  · have hb := extensionSourceGradient_local_norm_bound hp.1 ha haN hR hL hB hc hs
      hbound hzero hx hy
    rw [hfirst.deriv]
    change ‖(extensionSourceGradient params.alpha (plasmaDensity (params := params) w)
      (r • theta) y) theta‖ ≤ C
    calc
      _ ≤ ‖extensionSourceGradient params.alpha (plasmaDensity (params := params) w)
          (r • theta) y‖ * ‖theta‖ :=
        (extensionSourceGradient params.alpha (plasmaDensity (params := params) w)
          (r • theta) y).le_opNorm theta
      _ ≤ C * ‖theta‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg theta)
      _ = C := by rw [htheta, mul_one]
  · have hsecond := rieszExtension_ray_deriv_hasDerivAt_source ha haN hrho hc hs theta r hy
    have hb := extensionDirectionalSourceHessian_near_norm_bound hp.1 ha haN hg.1 hgN hgap
      hR hL hB hc hs hbound hzero theta hx hy
    rw [hsecond.deriv]
    change ‖(extensionDirectionalSourceHessian params.alpha (plasmaDensity (params := params) w)
      theta (r • theta) y) theta‖ ≤ D * y ^ (fractionalOrder params.alpha - 1)
    calc
      _ ≤ ‖extensionDirectionalSourceHessian params.alpha (plasmaDensity (params := params) w)
          theta (r • theta) y‖ * ‖theta‖ :=
        (extensionDirectionalSourceHessian params.alpha (plasmaDensity (params := params) w)
          theta (r • theta) y).le_opNorm theta
      _ ≤ ((B * boundarySpatialBallCoefficient params.N params.alpha
          (fractionalOrder params.alpha) (L + R + 1) * ‖theta‖) *
          y ^ (params.alpha - fractionalOrder params.alpha - 1)) * ‖theta‖ :=
        mul_le_mul_of_nonneg_right hb (norm_nonneg theta)
      _ = _ := by
        rw [htheta, mul_one, mul_one,
          show params.alpha - fractionalOrder params.alpha - 1 =
            fractionalOrder params.alpha - 1 by unfold fractionalOrder; ring]

end TfcTf000.P2Fractional
