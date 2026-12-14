import Conjectures.Tfc.Tf006.P2FractionalDensityC1
import Conjectures.Tfc.Tf006.P2FractionalTraceCompactHolder
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Positive Holder regularity of the actual original potential derivative

F044 / TF006, original consumer Section 6. The derivative is moved onto
the genuine compact C1 plasma source using the public convolution theorem.
True operator-valued row L1 precedes evaluation of that derivative. The
already paid bounded-radius Riesz increment estimate is then applied to
each scalar evaluation of the source derivative, with one common support
radius. The original consumer pays every source and parameter input.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Convolution

namespace TfcTf000.P2Fractional

open RadialBoundary

def rieszSourceGradient {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (x : Space N) : Space N →L[ℝ] ℝ :=
  ∫ z, rieszKernel N alpha (x - z) • fderiv ℝ rho z ∂lebesgue N

/-- Actual operator-valued row L1 uses compact C1 source and locally integrable kernel. -/
theorem rieszSourceGradient_row_integrable {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho) (x : Space N) :
    Integrable (fun z => rieszKernel N alpha (x - z) • fderiv ℝ rho z) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hi := (hcompact.fderiv ℝ).convolutionExists_right
    (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] (Space N →L[ℝ] ℝ) →L[ℝ] (Space N →L[ℝ] ℝ))
    (rieszKernel_locallyIntegrable hN ha haN) (hc.continuous_fderiv one_ne_zero) x
  simpa only [ContinuousLinearMap.lsmul_apply] using hi.integrable_swap

/-- The genuine Frechet derivative of the finite Riesz potential is its source-gradient integral. -/
theorem compactDensity_rieszPotential_hasFDerivAt_source {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho) (x : Space N) :
    HasFDerivAt (fun v : Space N =>
      ∫ z, rieszKernel N alpha (v - z) * rho z ∂lebesgue N)
      (rieszSourceGradient alpha rho x) x := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hd := hcompact.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (rieszKernel_locallyIntegrable hN ha haN) hc x
  have he : ((rieszKernel N alpha) ⋆[ContinuousLinearMap.mul ℝ ℝ, lebesgue N] rho) =
      (fun v : Space N => ∫ z, rieszKernel N alpha (v - z) * rho z ∂lebesgue N) := by
    funext v
    change (∫ z, rieszKernel N alpha z * rho (v - z) ∂lebesgue N) = _
    have h := integral_sub_left_eq_self
      (fun z : Space N => rieszKernel N alpha (v - z) * rho z) (lebesgue N) v
    simpa only [sub_sub_cancel] using h
  have hD : (((rieszKernel N alpha) ⋆[
      (ContinuousLinearMap.mul ℝ ℝ).precompR (Space N), lebesgue N] fderiv ℝ rho) x) =
      rieszSourceGradient alpha rho x := by
    calc
      _ = ∫ z, rieszKernel N alpha z • fderiv ℝ rho (x - z) ∂lebesgue N := by
        unfold convolution
        apply integral_congr_ae
        apply Eventually.of_forall
        intro z
        ext v
        simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
          ContinuousLinearMap.smul_apply, smul_eq_mul]
      _ = _ := by
        have h := integral_sub_left_eq_self
          (fun z : Space N => rieszKernel N alpha (x - z) • fderiv ℝ rho z)
          (lebesgue N) x
        simpa only [sub_sub_cancel, rieszSourceGradient] using h
  rw [he, hD] at hd
  exact HasFDerivAt.of_isLittleOTVS hd.isLittleOTVS

/-- Evaluation commutes with the actual finite operator-valued source-gradient integral. -/
theorem rieszSourceGradient_apply {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho) (x v : Space N) :
    (rieszSourceGradient alpha rho x) v =
      ∫ z, rieszKernel N alpha (x - z) * (fderiv ℝ rho z) v ∂lebesgue N := by
  have hi := rieszSourceGradient_row_integrable hN ha haN hc hcompact x
  unfold rieszSourceGradient
  rw [ContinuousLinearMap.integral_apply hi v]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul])

set_option maxHeartbeats 3000000 in
/-- A common compact source-derivative support yields a true operator-norm Holder estimate. -/
theorem compactDensity_rieszSourceGradient_power_bound {N : ℕ} (hN : 1 ≤ N)
    {alpha gamma R L C : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hg1 : gamma < 1) (hga : gamma < alpha)
    (hR : 0 < R) (hL : 0 ≤ L) (hC : 0 ≤ C) {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (hbound : ∀ z, ‖fderiv ℝ rho z‖ ≤ C)
    (hzero : ∀ z, R ≤ ‖z‖ → fderiv ℝ rho z = 0)
    {x y : Space N} (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) :
    ‖rieszSourceGradient alpha rho x - rieszSourceGradient alpha rho y‖ ≤
      (C * traceBoundedIncrementCoefficient N alpha gamma (L + R) *
        traceWeightedIncrementCoefficient N gamma 0) * ‖x - y‖ ^ gamma := by
  have hgN : gamma < (N : ℝ) := hga.trans haN
  have hB : 0 ≤ traceBoundedIncrementCoefficient N alpha gamma (L + R) :=
    (traceBoundedIncrementCoefficient_pos ha haN hg hgN
      (add_pos_of_nonneg_of_pos hL hR)).le
  have hW : 0 ≤ traceWeightedIncrementCoefficient N gamma 0 :=
    (weightedRieszKernelIncrement_finite_bound hN hg hgN
      (show (0 : ℝ) ≤ 0 from le_rfl) (by simpa only [add_zero] using hg1)).1.le
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (mul_nonneg hC hB) hW)
      (Real.rpow_nonneg (norm_nonneg _) _))
  intro v
  let rhoV : Profile N := fun z => (fderiv ℝ rho z) v
  have hcV : Continuous rhoV :=
    (hc.continuous_fderiv_apply one_ne_zero).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : Space N => v)))
  have hsV : HasCompactSupport rhoV := hcompact.fderiv_apply ℝ v
  have hbV : ∀ z, ‖rhoV z‖ ≤ C * ‖v‖ := by
    intro z
    calc
      _ ≤ ‖fderiv ℝ rho z‖ * ‖v‖ := (fderiv ℝ rho z).le_opNorm v
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (hbound z) (norm_nonneg v)
  have hzV : ∀ z, R ≤ ‖z‖ → rhoV z = 0 := by
    intro z hz
    dsimp only [rhoV]
    rw [hzero z hz]
    rfl
  have hrV : ∀ a, Integrable (fun z => rieszKernel N alpha (a - z) * rhoV z) (lebesgue N) :=
    fun a => rieszKernel_convolution_integrable_of_bounded_compact_density hN ha haN
      hcV.aestronglyMeasurable hsV (Eventually.of_forall hbV) a
  have hb := compactDensity_potential_power_bound hN ha haN hg hg1 hga hR hL
    (mul_nonneg hC (norm_nonneg v)) hbV hzV hrV hx hy
  rw [ContinuousLinearMap.sub_apply,
    rieszSourceGradient_apply hN ha haN hc hcompact x v,
    rieszSourceGradient_apply hN ha haN hc hcompact y v]
  calc
    _ ≤ ((C * ‖v‖) * traceBoundedIncrementCoefficient N alpha gamma (L + R) *
        traceWeightedIncrementCoefficient N gamma 0) * ‖x - y‖ ^ gamma := by
      simpa only [rhoV] using hb
    _ = _ := by ring

/-- The literal original potential derivative is identified with the genuine source-gradient integral. -/
theorem ground_potential_fderiv_eq_rieszSourceGradient {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (x : Space params.N) :
    fderiv ℝ (potential params u) x =
      rieszSourceGradient params.alpha (plasmaDensity (params := params) w) x := by
  have hd := compactDensity_rieszPotential_hasFDerivAt_source hp.1
    hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (ground_plasmaDensity_contDiff_one hp w hu)
    (plasmaDensity_hasCompactSupport (params := params) w) x
  have he : (fun v : Space params.N =>
      ∫ z, rieszKernel params.N params.alpha (v - z) *
        plasmaDensity (params := params) w z ∂lebesgue params.N) = potential params u := by
    funext v
    exact (ground_potential_eq_plasmaDensity_convolution w hu hp.p_eq_two v).symm
  rw [he] at hd
  exact hd.fderiv

/-- Every original ground pays a positive derivative Holder exponent strictly exceeding alpha-1. -/
theorem ground_potential_fderiv_orderPower_on_ball {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) {L : ℝ} (hL : 0 ≤ L) :
    (0 < fractionalOrder params.alpha ∧
      params.alpha - 1 < fractionalOrder params.alpha ∧
      fractionalOrder params.alpha < 1) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Space params.N, ‖x‖ ≤ L → ‖y‖ ≤ L →
      ‖fderiv ℝ (potential params u) x - fderiv ℝ (potential params u) y‖ ≤
        C * ‖x - y‖ ^ fractionalOrder params.alpha := by
  have ha : 0 < params.alpha := hp.isAdmissible.alpha_pos
  have haN : params.alpha < (params.N : ℝ) := hp.isAdmissible.alpha_lt_N
  have hg := hp.order_pos_lt_one
  have hga : fractionalOrder params.alpha < params.alpha := by
    unfold fractionalOrder
    linarith
  have hlow : params.alpha - 1 < fractionalOrder params.alpha := by
    unfold fractionalOrder
    linarith [hp.2.2.1]
  obtain ⟨D, hD, hbound⟩ := ground_plasmaDensity_fderiv_bound hp w hu
  have hc := ground_plasmaDensity_contDiff_one hp w hu
  have hs := plasmaDensity_hasCompactSupport (params := params) w
  obtain ⟨R, hR, hRB⟩ := (hs.fderiv ℝ).isCompact.isBounded.exists_pos_norm_lt
  have hzero : ∀ z : Space params.N, R ≤ ‖z‖ →
      fderiv ℝ (plasmaDensity (params := params) w) z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport fun hmem =>
      (not_lt_of_ge hz) (hRB z hmem)
  let C : ℝ := D * traceBoundedIncrementCoefficient params.N params.alpha
    (fractionalOrder params.alpha) (L + R) *
      traceWeightedIncrementCoefficient params.N (fractionalOrder params.alpha) 0
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hD
    (traceBoundedIncrementCoefficient_pos ha haN hg.1 (hga.trans haN)
      (add_pos_of_nonneg_of_pos hL hR)).le)
    (weightedRieszKernelIncrement_finite_bound hp.1 hg.1 (hga.trans haN)
      (show (0 : ℝ) ≤ 0 from le_rfl) (by simpa only [add_zero] using hg.2)).1.le
  refine ⟨⟨hg.1, hlow, hg.2⟩, C, hC, ?_⟩
  intro x y hx hy
  rw [ground_potential_fderiv_eq_rieszSourceGradient hp w hu x,
    ground_potential_fderiv_eq_rieszSourceGradient hp w hu y]
  exact compactDensity_rieszSourceGradient_power_bound hp.1 ha haN hg.1 hg.2 hga
    hR hL hD hc hs hbound hzero hx hy

end TfcTf000.P2Fractional
