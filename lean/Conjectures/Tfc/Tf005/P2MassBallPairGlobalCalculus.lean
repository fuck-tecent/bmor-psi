import Conjectures.Tfc.Tf005.P2MassCapContinuity
import Conjectures.Tfc.Tf005.P2MassBallPairRadius
import Conjectures.Tfc.Tf005.P2MassBallPairContinuity
import Mathlib.Topology.Compactness.LocallyCompact

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual ball-pair calculus on the full positive quadrant

The finite radial cap integral is changed to a fixed unit interval. The actual
ballCapVolume is jointly continuous for every real center distance. Thus its
radial primitive and the genuine ball-pair interaction are jointly continuous,
and FTC gives the literal radius derivative at every positive radius, including
the lens boundaries and ambient dimension one. Symmetry gives the other
first-order derivative; their genuine continuity supplies joint and path calculus.
No boundary derivative, derivative identity, global convexity, time Hessian,
singular Riesz representation or original uniqueness is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def ballPairPositiveDomain : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 < z.2}

theorem ballPairPositiveDomain_isOpen : IsOpen ballPairPositiveDomain := by
  have h1 : IsOpen ({z : ℝ × ℝ | 0 < z.1}) := isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_fst
  have h2 : IsOpen ({z : ℝ × ℝ | 0 < z.2}) := isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_snd
  simpa only [ballPairPositiveDomain, Set.setOf_and] using h1.inter h2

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
    ContinuousOn.comp_continuous
      (f := fun z : U × ℝ => (z.1.val.2, s z))
      (g := fun w : ℝ × ℝ => ballCapVolume N w.1 1 w.2)
      (s := {z : ℝ × ℝ | 0 < z.1})
      (ballCapVolume_joint_continuousOn_positive N) htheta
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
    (continuousOn_const.mul (continuousOn_snd.pow (N + 1))).mul
      (continuousOn_fst.pow (N + 2))
  have hnum : ContinuousOn (fun z : ℝ × ℝ =>
      ((N + 1 : ℕ) : ℝ) * radialCapPrimitive N z.2 z.1 -
        z.1 ^ (N + 1) * ballCapVolume N z.2 1 z.1) ballPairPositiveDomain :=
    (continuousOn_const.mul hJ).sub ((continuousOn_fst.pow (N + 1)).mul hC)
  have hquot : ContinuousOn (fun z : ℝ × ℝ => ((N + 1 : ℕ) : ℝ) /
      (unitBallMass (N + 1) * z.2 ^ (N + 1) * z.1 ^ (N + 2)))
      ballPairPositiveDomain :=
    continuousOn_const.div hden (fun z hz =>
      mul_ne_zero (mul_ne_zero (unitBallMass_pos (N + 1)).ne'
        (pow_ne_zero (N + 1) hz.2.ne')) (pow_ne_zero (N + 2) hz.1.ne'))
  exact hquot.mul hnum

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
