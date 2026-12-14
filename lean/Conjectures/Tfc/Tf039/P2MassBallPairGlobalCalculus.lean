import Conjectures.Tfc.Tf039.P2MassBallPair
import Conjectures.Tfc.Tf039.P2MassBallPairContinuity
import Conjectures.Tfc.Tf039.P2MassBallPairRadius
import Mathlib.Topology.Compactness.LocallyCompact

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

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
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Actual ball-pair calculus on the full positive quadrant

The finite radial cap integral is changed to a fixed unit interval. The actual
ballCapVolume is jointly continuous for every real center distance. Thus its
radial primitive and the genuine ball-pair interaction are jointly continuous,
and FTC gives the literal radius derivative at every positive radius, including
the lens boundaries and ambient dimension one. Symmetry gives the other
coordinate derivative. Their continuity supplies joint and path calculus.
No boundary derivative, derivative identity, global convexity, time Hessian,
singular Riesz representation or original uniqueness is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def ballPairPositiveDomain : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 < z.2}

theorem ballPairPositiveDomain_isOpen : IsOpen ballPairPositiveDomain :=
  (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)))

theorem radialCapPrimitive_eq_unit (N : ℕ) (r R : ℝ) :
    radialCapPrimitive N r R =
      R * (∫ s in (0 : ℝ)..1, (R * s) ^ N * ballCapVolume N r 1 (R * s)) := by
  simpa only [radialCapPrimitive, smul_eq_mul, mul_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left
      (fun s : ℝ => s ^ N * ballCapVolume N r 1 s) R (a := 0) (b := 1)).symm

theorem radialCapPrimitive_continuousOn_positive (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => radialCapPrimitive N z.2 z.1)
      ballPairPositiveDomain := by
  let U := ballPairPositiveDomain
  letI : LocallyCompactSpace U := ballPairPositiveDomain_isOpen.locallyCompactSpace
  let s : U × ℝ → ℝ := fun z => z.1.val.1 * z.2
  let F : U → ℝ → ℝ := fun z a =>
    s (z, a) ^ N * ballCapVolume N z.val.2 1 (s (z, a))
  have hs : Continuous s := by unfold s; fun_prop
  have htheta : Continuous (fun z : U × ℝ => (z.1.val.2, s z)) :=
    (continuous_subtype_val.comp continuous_fst).snd.prodMk hs
  have hC : Continuous (fun z : U × ℝ => ballCapVolume N z.1.val.2 1 (s z)) :=
    (ballCapVolume_joint_continuousOn_positive N).comp_continuous
      (f := fun z : U × ℝ => (z.1.val.2, s z)) htheta
      (fun z => z.1.property.2)
  have hF : Continuous F.uncurry := (hs.pow N).mul hC
  have hInt : Continuous (fun z : U => ∫ a in Icc (0 : ℝ) 1, F z a) :=
    continuous_parametric_integral_of_continuous hF isCompact_Icc
  have hR : Continuous (fun z : U => z.val.1) := by fun_prop
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun z : U => radialCapPrimitive N z.val.2 z.val.1)
  apply (hR.mul hInt).congr
  intro z
  change z.val.1 * (∫ a in Icc (0 : ℝ) 1, F z a) =
    radialCapPrimitive N z.val.2 z.val.1
  rw [radialCapPrimitive_eq_unit]
  congr 1
  rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc]

theorem radialCapPrimitive_hasDerivAt_positive (N : ℕ) {R r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialCapPrimitive N r) (R ^ N * ballCapVolume N r 1 R) R := by
  have hc : Continuous (fun s : ℝ => s ^ N * ballCapVolume N r 1 s) :=
    (continuous_id.pow N).mul (ballCapVolume_distance_continuous N hr)
  exact (hc.integral_hasStrictDerivAt 0 R).hasDerivAt

def globalBallPairRadiusGradient (N : ℕ) (R r : ℝ) : ℝ :=
  ((N + 1 : ℕ) : ℝ) /
    (unitBallMass (N + 1) * r ^ (N + 1) * R ^ (N + 2)) *
      (((N + 1 : ℕ) : ℝ) * radialCapPrimitive N r R -
        R ^ (N + 1) * ballCapVolume N r 1 R)

theorem ballPairInteraction_hasDerivAt_radius_positive (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (fun t => ballPairInteraction (N + 1) t r)
      (globalBallPairRadiusGradient N R r) R := by
  let A : ℝ := ((N + 1 : ℕ) : ℝ) / (unitBallMass (N + 1) * r ^ (N + 1))
  have hJ := radialCapPrimitive_hasDerivAt_positive N (R := R) hr
  have hmodel := ((hJ.const_mul A).div ((hasDerivAt_id R).pow (N + 1))
    (pow_ne_zero _ hR.ne')).const_sub 1
  have heq : (fun t => ballPairInteraction (N + 1) t r) =ᶠ[𝓝 R]
      (fun t => 1 - A * radialCapPrimitive N r t / t ^ (N + 1)) := by
    filter_upwards [eventually_gt_nhds hR] with t ht
    rw [ballPairInteraction_eq_radialCap ht hr]
    dsimp [A]
    field_simp [(unitBallMass_pos (N + 1)).ne', hr.ne', ht.ne']
  apply (hmodel.congr_of_eventuallyEq heq).congr_deriv
  dsimp [A, globalBallPairRadiusGradient]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
  field_simp [(unitBallMass_pos (N + 1)).ne', hr.ne', hR.ne']
  ring

theorem globalBallPairRadiusGradient_continuousOn_positive (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => globalBallPairRadiusGradient N z.1 z.2)
      ballPairPositiveDomain := by
  have hJ := radialCapPrimitive_continuousOn_positive N
  have hC : ContinuousOn (fun z : ℝ × ℝ => ballCapVolume N z.2 1 z.1)
      ballPairPositiveDomain :=
    by
      intro z hz
      have hc : ContinuousAt (fun w : ℝ × ℝ => ballCapVolume N w.1 1 w.2)
          (z.2, z.1) := ballCapVolume_joint_continuousAt N hz.2 z.1
      have htheta : ContinuousAt (fun w : ℝ × ℝ => (w.2, w.1)) z :=
        continuous_swap.continuousAt
      exact (ContinuousAt.comp (f := fun w : ℝ × ℝ => (w.2, w.1)) (x := z)
        hc htheta).continuousWithinAt
  have hden : ContinuousOn (fun z : ℝ × ℝ =>
      unitBallMass (N + 1) * z.2 ^ (N + 1) * z.1 ^ (N + 2))
      ballPairPositiveDomain :=
    (continuousOn_const.mul (continuousOn_snd.pow (N + 1))).mul (continuousOn_fst.pow (N + 2))
  have hnum : ContinuousOn (fun z : ℝ × ℝ =>
      ((N + 1 : ℕ) : ℝ) * radialCapPrimitive N z.2 z.1 -
        z.1 ^ (N + 1) * ballCapVolume N z.2 1 z.1) ballPairPositiveDomain :=
    (continuousOn_const.mul hJ).sub ((continuousOn_fst.pow (N + 1)).mul hC)
  exact (continuousOn_const.div hden (fun z hz =>
    mul_ne_zero (mul_ne_zero (unitBallMass_pos (N + 1)).ne'
      (pow_ne_zero (N + 1) hz.2.ne')) (pow_ne_zero (N + 2) hz.1.ne'))).mul hnum

theorem ballPairInteraction_radiusDeriv_continuousOn_positive (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ =>
      deriv (fun t => ballPairInteraction (N + 1) t z.2) z.1) ballPairPositiveDomain := by
  apply (globalBallPairRadiusGradient_continuousOn_positive N).congr
  intro z hz
  exact (ballPairInteraction_hasDerivAt_radius_positive N hz.1 hz.2).deriv

theorem ballPairInteraction_hasDerivAt_secondRadius_positive (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (ballPairInteraction (N + 1) R)
      (globalBallPairRadiusGradient N r R) r := by
  have heq : ballPairInteraction (N + 1) R =
      (fun t => ballPairInteraction (N + 1) t R) :=
    funext fun t => ballPairInteraction_symm (N + 1) R t
  rw [heq]
  exact ballPairInteraction_hasDerivAt_radius_positive N hr hR

theorem ballPairInteraction_secondRadiusDeriv_continuousOn_positive (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => deriv (ballPairInteraction (N + 1) z.1) z.2)
      ballPairPositiveDomain := by
  have hgeneric (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f ballPairPositiveDomain) :
      ContinuousOn (fun z : ℝ × ℝ => f (z.2, z.1)) ballPairPositiveDomain :=
    hf.comp continuous_swap.continuousOn (fun z hz => ⟨hz.2, hz.1⟩)
  have hsymDeriv (f : ℝ → ℝ → ℝ) (hf : ∀ a b, f a b = f b a) (a b : ℝ) :
      deriv (f a) b = deriv (fun t => f t a) b :=
    congrArg (fun g : ℝ → ℝ => deriv g b) (funext fun t => hf a t)
  have h := hgeneric (fun z => deriv (fun t => ballPairInteraction (N + 1) t z.2) z.1)
    (ballPairInteraction_radiusDeriv_continuousOn_positive N)
  apply h.congr
  intro z _
  exact hsymDeriv (ballPairInteraction (N + 1))
    (ballPairInteraction_symm (N + 1)) z.1 z.2

theorem ballPairInteraction_joint_hasStrictFDerivAt_positive (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) :
    HasStrictFDerivAt (fun z : ℝ × ℝ => ballPairInteraction (N + 1) z.1 z.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (globalBallPairRadiusGradient N R r)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (globalBallPairRadiusGradient N r R)))
      (R, r) := by
  have hgeneric (f g₁ g₂ : ℝ → ℝ → ℝ) (x y : ℝ)
      (d₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 (x, y),
        HasDerivAt (fun t => f t z.2) (g₁ z.1 z.2) z.1)
      (d₂ : ∀ᶠ z : ℝ × ℝ in 𝓝 (x, y), HasDerivAt (f z.1) (g₂ z.1 z.2) z.2)
      (c₁ : ContinuousAt (fun z : ℝ × ℝ => g₁ z.1 z.2) (x, y))
      (c₂ : ContinuousAt (fun z : ℝ × ℝ => g₂ z.1 z.2) (x, y)) :
      HasStrictFDerivAt (fun z : ℝ × ℝ => f z.1 z.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ (g₁ x y)).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (g₂ x y))) (x, y) := by
    letI : NormedSpace ℝ ℝ := NormedField.toNormedSpace
    let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun x y =>
      ContinuousLinearMap.toSpanSingleton ℝ (g₁ x y)
    let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun x y =>
      ContinuousLinearMap.toSpanSingleton ℝ (g₂ x y)
    have df₁ : ∀ᶠ z in 𝓝 (x, y), HasFDerivAt (fun t => f t z.2)
        (f₁ z.1 z.2) z.1 := by
      filter_upwards [d₁] with z hz
      exact hz.hasFDerivAt
    have df₂ : ∀ᶠ z in 𝓝 (x, y), HasFDerivAt (f z.1) (f₂ z.1 z.2) z.2 := by
      filter_upwards [d₂] with z hz
      exact hz.hasFDerivAt
    have cf₁ : ContinuousAt (fun z : ℝ × ℝ => f₁ z.1 z.2) (x, y) :=
      (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp c₁
    have cf₂ : ContinuousAt (fun z : ℝ × ℝ => f₂ z.1 z.2) (x, y) :=
      (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp c₂
    have hraw := hasStrictFDerivAt_uncurry_coprod
      (u := (x, y)) (f := f) (f₁ := f₁) (f₂ := f₂) df₁ df₂ cf₁ cf₂
    refine HasFDerivAtFilter.of_isLittleOTVS ?_
    simpa only [f₁, f₂, Function.HasUncurry.uncurry, Function.hasUncurryInduction,
      Function.hasUncurryBase, id_eq, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
        HasFDerivAtFilter.isLittleOTVS hraw
  have d₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 (R, r),
      HasDerivAt (fun t => ballPairInteraction (N + 1) t z.2)
        (globalBallPairRadiusGradient N z.1 z.2) z.1 := by
    filter_upwards [ballPairPositiveDomain_isOpen.mem_nhds ⟨hR, hr⟩] with z hz
    exact ballPairInteraction_hasDerivAt_radius_positive N hz.1 hz.2
  have d₂ : ∀ᶠ z : ℝ × ℝ in 𝓝 (R, r),
      HasDerivAt (ballPairInteraction (N + 1) z.1)
        (globalBallPairRadiusGradient N z.2 z.1) z.2 := by
    filter_upwards [ballPairPositiveDomain_isOpen.mem_nhds ⟨hR, hr⟩] with z hz
    exact ballPairInteraction_hasDerivAt_secondRadius_positive N hz.1 hz.2
  have c₁ : ContinuousAt (fun z : ℝ × ℝ => globalBallPairRadiusGradient N z.1 z.2)
      (R, r) :=
    (globalBallPairRadiusGradient_continuousOn_positive N).continuousAt
      (ballPairPositiveDomain_isOpen.mem_nhds ⟨hR, hr⟩)
  have hgenericSwap (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g ballPairPositiveDomain) :
      ContinuousOn (fun z : ℝ × ℝ => g (z.2, z.1)) ballPairPositiveDomain :=
    hg.comp continuous_swap.continuousOn (fun z hz => ⟨hz.2, hz.1⟩)
  have c₂ : ContinuousAt (fun z : ℝ × ℝ => globalBallPairRadiusGradient N z.2 z.1)
      (R, r) :=
    (hgenericSwap (fun z => globalBallPairRadiusGradient N z.1 z.2)
      (globalBallPairRadiusGradient_continuousOn_positive N)).continuousAt
        (ballPairPositiveDomain_isOpen.mem_nhds ⟨hR, hr⟩)
  exact hgeneric (ballPairInteraction (N + 1)) (globalBallPairRadiusGradient N)
    (fun R r => globalBallPairRadiusGradient N r R) R r d₁ d₂ c₁ c₂

theorem ballPairInteraction_continuousOn_positive (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => ballPairInteraction (N + 1) z.1 z.2)
      ballPairPositiveDomain :=
  continuousOn_of_forall_continuousAt fun z hz =>
    (ballPairInteraction_joint_hasStrictFDerivAt_positive N hz.1 hz.2).continuousAt

theorem ballPairInteraction_path_hasDerivAt_positive (N : ℕ)
    {R r : ℝ → ℝ} {R' r' x : ℝ} (hR : HasDerivAt R R' x) (hr : HasDerivAt r r' x)
    (hR0 : 0 < R x) (hr0 : 0 < r x) :
    HasDerivAt (fun t => ballPairInteraction (N + 1) (R t) (r t))
      (globalBallPairRadiusGradient N (R x) (r x) * R' +
        globalBallPairRadiusGradient N (r x) (R x) * r') x := by
  have h := (ballPairInteraction_joint_hasStrictFDerivAt_positive N hR0 hr0).hasFDerivAt
    |>.comp_hasDerivAt x (hR.prodMk hr)
  apply h.congr_deriv
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  ring

end TfcTf000.P2Mass
end
end
