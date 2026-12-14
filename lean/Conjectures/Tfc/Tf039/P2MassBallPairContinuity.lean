import Conjectures.Tfc.Tf039.P2MassCapTailDifferentiation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Topology.Compactness.LocallyCompact

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Joint calculus of the actual ball-pair interaction on the open lens

The finite tail is represented on a fixed compact interval. Clipping the
integration coordinate outside that interval permits the compact parametric
integral theorem to prove genuine joint continuity. The literal first-radius
derivative is continuous by the paid total-tail identity and cap formula.
The coordinate derivatives and their continuity then prove a joint Frechet
derivative and the derivative along an arbitrary differentiable radius path.
No physical time Hessian, lens-boundary/global convexity, ambient dimension-one
calculation, or Riesz strictness is assumed or claimed here.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def ballPairLensDomain : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ |z.2 - 1| < z.1 ∧ z.1 < z.2 + 1}

theorem ballPairLensDomain_isOpen : IsOpen ballPairLensDomain :=
  (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).inter
    ((isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))).inter
      ((isOpen_lt (continuous_snd.sub (continuous_const (y := (1 : ℝ)))).abs (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).inter
        (isOpen_lt (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)) (continuous_snd.add (continuous_const (y := (1 : ℝ)))))))

theorem ballPairLensDomain_swap {R r : ℝ} (h : (R, r) ∈ ballPairLensDomain) :
    (r, R) ∈ ballPairLensDomain := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h.2.2.1
  exact ⟨h.2.1, h.1, abs_lt.mpr ⟨by linarith, by linarith [h.2.2.2]⟩,
    by linarith⟩

theorem capFormula_joint_hasStrictFDerivAt (N : ℕ) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) :
    HasStrictFDerivAt (fun z : ℝ × ℝ => capFormula N z.1 z.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (capModelRadiusGradient N r d)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (capModelDistanceGradient N r d))) (r, d) := by
  letI : NormedSpace ℝ ℝ := NormedField.toNormedSpace
  let U : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2}
  have hU : IsOpen U :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)))
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun r d =>
    ContinuousLinearMap.toSpanSingleton ℝ (capModelRadiusGradient N r d)
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun r d =>
    ContinuousLinearMap.toSpanSingleton ℝ (capModelDistanceGradient N r d)
  have df₁ : ∀ᶠ z in 𝓝 (r, d), HasFDerivAt (fun t => capFormula N t z.2)
      (f₁ z.1 z.2) z.1 := by
    filter_upwards [hU.mem_nhds ⟨hr, hd⟩] with z hz
    exact (capFormula_hasDerivAt_radius N hz.1.ne' hz.2.ne').hasFDerivAt
  have df₂ : ∀ᶠ z in 𝓝 (r, d), HasFDerivAt (capFormula N z.1)
      (f₂ z.1 z.2) z.2 := by
    filter_upwards [hU.mem_nhds ⟨hr, hd⟩] with z hz
    exact (capFormula_hasDerivAt_distance N hz.1.ne' hz.2.ne').hasFDerivAt
  have cf₁ : ContinuousAt (fun z : ℝ × ℝ => f₁ z.1 z.2) (r, d) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp
      ((capModelGradients_continuousOn N).1.continuousAt (hU.mem_nhds ⟨hr, hd⟩))
  have cf₂ : ContinuousAt (fun z : ℝ × ℝ => f₂ z.1 z.2) (r, d) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp
      ((capModelGradients_continuousOn N).2.continuousAt (hU.mem_nhds ⟨hr, hd⟩))
  have hraw := hasStrictFDerivAt_uncurry_coprod
    (u := (r, d)) (f := capFormula N) (f₁ := f₁) (f₂ := f₂) df₁ df₂ cf₁ cf₂
  refine HasFDerivAtFilter.of_isLittleOTVS ?_
  simpa only [f₁, f₂, Function.HasUncurry.uncurry, Function.hasUncurryInduction,
    Function.hasUncurryBase, id_eq, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
      HasFDerivAtFilter.isLittleOTVS hraw

theorem capFormula_continuousOn_positive (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => capFormula N z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
  continuousOn_of_forall_continuousAt fun z hz =>
    (capFormula_joint_hasStrictFDerivAt N hz.1 hz.2).continuousAt

private theorem integral_unit_clipped (f : ℝ → ℝ) :
    (∫ a in Icc (0 : ℝ) 1, f (max 0 (min 1 a))) = ∫ a in Ioo (0 : ℝ) 1, f a := by
  rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro a ha
  exact congrArg f ((congrArg (max 0) (min_eq_right ha.2.le)).trans (max_eq_right ha.1.le))

private def tailRegion : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 < z.2 + 1}

private theorem tailRegion_isOpen : IsOpen tailRegion :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).inter
      ((isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))).inter
        (isOpen_lt (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)) (continuous_snd.add (continuous_const (y := (1 : ℝ))))))

private def tailPosition (z : tailRegion × ℝ) : ℝ :=
  z.1.val.1 + (z.1.val.2 + 1 - z.1.val.1) * max 0 (min 1 z.2)

private theorem tailPosition_continuous : Continuous tailPosition := by
  unfold tailPosition
  fun_prop

private theorem tailPosition_pos (z : tailRegion × ℝ) : 0 < tailPosition z :=
  z.1.property.1.trans_le (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr z.1.property.2.2.le) (le_max_left _ _)))

private def tailIntegrand (N : ℕ) (z : tailRegion) (a : ℝ) : ℝ :=
  tailPosition (z, a) ^ N * capFormula N z.val.2 (tailPosition (z, a))

private theorem tailIntegrand_continuous (N : ℕ) : Continuous (tailIntegrand N).uncurry := by
  have htheta : Continuous (fun z : tailRegion × ℝ => (z.1.val.2, tailPosition z)) :=
    (continuous_subtype_val.comp continuous_fst).snd.prodMk tailPosition_continuous
  have hc : Continuous (fun z : tailRegion × ℝ => capFormula N z.1.val.2 (tailPosition z)) :=
    (capFormula_continuousOn_positive N).comp_continuous
      (f := fun z : tailRegion × ℝ => (z.1.val.2, tailPosition z)) htheta
      (fun z => ⟨z.1.property.2.1, tailPosition_pos z⟩)
  exact (tailPosition_continuous.pow N).mul hc

private theorem tailIntegral_continuous (N : ℕ) :
    Continuous (fun z : tailRegion => ∫ a in Icc (0 : ℝ) 1, tailIntegrand N z a) := by
  letI : LocallyCompactSpace tailRegion := tailRegion_isOpen.locallyCompactSpace
  exact continuous_parametric_integral_of_continuous (tailIntegrand_continuous N) isCompact_Icc

private theorem tailIntegral_eq (N : ℕ) (z : tailRegion) :
    (z.val.2 + 1 - z.val.1) * (∫ a in Icc (0 : ℝ) 1, tailIntegrand N z a) =
      capTailModelPrimitive N z.val.2 z.val.1 :=
  (congrArg (fun v : ℝ => (z.val.2 + 1 - z.val.1) * v)
    (integral_unit_clipped (capTailUnitIntegrand N z.val.1 z.val.2))).trans
    (capTailModelPrimitive_eq_unit N z.val.2 z.val.1).symm

theorem capTailModelPrimitive_continuousOn (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => capTailModelPrimitive N z.2 z.1)
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 < z.2 + 1} := by
  rw [continuousOn_iff_continuous_restrict]
  have hl : Continuous (fun z : tailRegion => z.val.2 + 1 - z.val.1) := by fun_prop
  exact (hl.mul (tailIntegral_continuous N)).congr (tailIntegral_eq N)

theorem exteriorCapPrimitive_continuousOn_lens {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun z : ℝ × ℝ => exteriorCapPrimitive N z.2 z.1)
      ballPairLensDomain := by
  have hsub : ballPairLensDomain ⊆
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 < z.2 + 1} :=
    fun z hz => ⟨hz.1, hz.2.1, hz.2.2.2⟩
  have h := (capTailModelPrimitive_continuousOn N).mono hsub
  apply h.congr
  intro z hz
  exact exteriorCapPrimitive_eq_model hN hz.1 hz.2.1 hz.2.2.1 hz.2.2.2

theorem radialCapPrimitive_continuousOn_lens {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun z : ℝ × ℝ => radialCapPrimitive N z.2 z.1)
      ballPairLensDomain := by
  have hpoly : ContinuousOn (fun z : ℝ × ℝ =>
      unitBallMass (N + 1) * z.2 ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) ballPairLensDomain :=
    (continuousOn_const.mul (continuousOn_snd.pow (N + 1))).div_const _
  apply (hpoly.sub (exteriorCapPrimitive_continuousOn_lens hN)).congr
  intro z hz
  have hsum := radialCapPrimitive_add_exterior (N := N) hz.1 hz.2.1 hz.2.2.2
  rw [radialCapPrimitive_total N hz.2.1] at hsum
  change radialCapPrimitive N z.2 z.1 =
    unitBallMass (N + 1) * z.2 ^ (N + 1) / ((N + 1 : ℕ) : ℝ) -
      exteriorCapPrimitive N z.2 z.1
  linarith only [hsum]

theorem ballCapVolume_continuousOn_lens {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun z : ℝ × ℝ => ballCapVolume N z.2 1 z.1)
      ballPairLensDomain := by
  have h := (capFormula_continuousOn_positive N).comp
    (continuous_snd.prodMk continuous_fst).continuousOn
    (fun z hz => ⟨hz.2.1, hz.1⟩ : MapsTo (fun z : ℝ × ℝ => (z.2, z.1))
      ballPairLensDomain {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2})
  apply h.congr
  intro z hz
  change ballCapVolume N z.2 1 z.1 = capFormula N z.2 z.1
  exact ballCapVolume_eq_capPrimitive hN hz.2.1 hz.1 hz.2.2.1 hz.2.2.2

theorem ballPairInteraction_symm (N : ℕ) (R r : ℝ) :
    ballPairInteraction N R r = ballPairInteraction N r R := by
  have hswap : Prod.swap ⁻¹' ballPairClosedTailSet N r R = ballPairClosedTailSet N R r := by
    ext z
    have hn : ‖z.2 - z.1‖ = ‖z.1 - z.2‖ := norm_sub_rev _ _
    simp only [mem_preimage, ballPairClosedTailSet, ballPairDomain, Set.mem_sdiff,
      mem_prod, mem_setOf_eq, Prod.fst_swap, Prod.snd_swap, hn]
    tauto
  have hm : MeasurableSet (ballPairClosedTailSet N r R) :=
    (measurableSet_ball.prod measurableSet_ball).diff
      (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
  have hv : ((lebesgue N).prod (lebesgue N)).real (ballPairClosedTailSet N R r) =
      ((lebesgue N).prod (lebesgue N)).real (ballPairClosedTailSet N r R) := by
    unfold Measure.real
    rw [← hswap, ← Measure.map_apply measurable_swap hm, Measure.prod_swap]
  unfold ballPairInteraction
  rw [hv, mul_comm ((lebesgue N).real (Metric.ball (0 : Space N) R))
    ((lebesgue N).real (Metric.ball (0 : Space N) r))]

theorem ballPairInteraction_radiusDeriv_continuousOn_lens {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun z : ℝ × ℝ =>
      deriv (fun t => ballPairInteraction (N + 1) t z.2) z.1) ballPairLensDomain := by
  have hden : ContinuousOn (fun z : ℝ × ℝ =>
      unitBallMass (N + 1) * z.2 ^ (N + 1) * z.1 ^ (N + 2)) ballPairLensDomain :=
    (continuousOn_const.mul (continuousOn_snd.pow (N + 1))).mul
      (continuousOn_fst.pow (N + 2))
  have hquot : ContinuousOn (fun z : ℝ × ℝ => ((N + 1 : ℕ) : ℝ) /
      (unitBallMass (N + 1) * z.2 ^ (N + 1) * z.1 ^ (N + 2))) ballPairLensDomain :=
    continuousOn_const.div hden (fun z hz =>
      mul_ne_zero (mul_ne_zero (unitBallMass_pos (N + 1)).ne'
        (pow_ne_zero (N + 1) hz.2.1.ne')) (pow_ne_zero (N + 2) hz.1.ne'))
  have hnum : ContinuousOn (fun z : ℝ × ℝ =>
      ((N + 1 : ℕ) : ℝ) * radialCapPrimitive N z.2 z.1 -
        z.1 ^ (N + 1) * ballCapVolume N z.2 1 z.1) ballPairLensDomain :=
    (continuousOn_const.mul (radialCapPrimitive_continuousOn_lens hN)).sub
      ((continuousOn_fst.pow (N + 1)).mul (ballCapVolume_continuousOn_lens hN))
  apply (hquot.mul hnum).congr
  intro z hz
  change deriv (fun t => ballPairInteraction (N + 1) t z.2) z.1 =
    ((N + 1 : ℕ) : ℝ) /
      (unitBallMass (N + 1) * z.2 ^ (N + 1) * z.1 ^ (N + 2)) *
        (((N + 1 : ℕ) : ℝ) * radialCapPrimitive N z.2 z.1 -
          z.1 ^ (N + 1) * ballCapVolume N z.2 1 z.1)
  exact (ballPairInteraction_hasDerivAt_radius hN hz.1 hz.2.1 hz.2.2.1 hz.2.2.2).deriv

theorem ballPairInteraction_secondRadius_hasDerivAt {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (ballPairInteraction (N + 1) R)
      (deriv (ballPairInteraction (N + 1) R) r) r := by
  have hswap := ballPairLensDomain_swap (show (R, r) ∈ ballPairLensDomain from
    ⟨hR, hr, hlow, hupp⟩)
  have h := ballPairInteraction_hasDerivAt_radius hN hr hR hswap.2.2.1 hswap.2.2.2
  have heq : (fun t => ballPairInteraction (N + 1) t R) = ballPairInteraction (N + 1) R := by
    funext t
    exact ballPairInteraction_symm (N + 1) t R
  rw [heq] at h
  exact h.congr_deriv h.deriv.symm

theorem ballPairInteraction_secondRadiusDeriv_continuousOn_lens {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun z : ℝ × ℝ => deriv (ballPairInteraction (N + 1) z.1) z.2)
      ballPairLensDomain := by
  have hgeneric (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f ballPairLensDomain) :
      ContinuousOn (fun z : ℝ × ℝ => f (z.2, z.1)) ballPairLensDomain := by
    have htheta : ContinuousOn (fun z : ℝ × ℝ => (z.2, z.1)) ballPairLensDomain :=
      continuous_swap.continuousOn
    have hmap : MapsTo (fun z : ℝ × ℝ => (z.2, z.1))
        ballPairLensDomain ballPairLensDomain := fun z hz => ballPairLensDomain_swap hz
    exact hf.comp htheta hmap
  have hsymDeriv (f : ℝ → ℝ → ℝ) (hf : ∀ a b, f a b = f b a) (a b : ℝ) :
      deriv (f a) b = deriv (fun t => f t a) b := by
    exact congrArg (fun g : ℝ → ℝ => deriv g b) (funext fun t => hf a t)
  have h := hgeneric (fun z => deriv (fun t => ballPairInteraction (N + 1) t z.2) z.1)
    (ballPairInteraction_radiusDeriv_continuousOn_lens hN)
  apply h.congr
  intro z _
  exact hsymDeriv (ballPairInteraction (N + 1))
    (ballPairInteraction_symm (N + 1)) z.1 z.2

theorem ballPairInteraction_joint_hasStrictFDerivAt {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasStrictFDerivAt (fun z : ℝ × ℝ => ballPairInteraction (N + 1) z.1 z.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (deriv (fun t => ballPairInteraction (N + 1) t r) R)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (ballPairInteraction (N + 1) R) r)))
      (R, r) := by
  letI : NormedSpace ℝ ℝ := NormedField.toNormedSpace
  have hmem : (R, r) ∈ ballPairLensDomain := ⟨hR, hr, hlow, hupp⟩
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun R r => ContinuousLinearMap.toSpanSingleton ℝ
    (deriv (fun t => ballPairInteraction (N + 1) t r) R)
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun R r => ContinuousLinearMap.toSpanSingleton ℝ
    (deriv (ballPairInteraction (N + 1) R) r)
  have df₁ : ∀ᶠ z in 𝓝 (R, r), HasFDerivAt
      (fun t => ballPairInteraction (N + 1) t z.2) (f₁ z.1 z.2) z.1 := by
    filter_upwards [ballPairLensDomain_isOpen.mem_nhds hmem] with z hz
    have h := ballPairInteraction_hasDerivAt_radius hN hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
    exact (h.congr_deriv h.deriv.symm).hasFDerivAt
  have df₂ : ∀ᶠ z in 𝓝 (R, r), HasFDerivAt
      (ballPairInteraction (N + 1) z.1) (f₂ z.1 z.2) z.2 := by
    filter_upwards [ballPairLensDomain_isOpen.mem_nhds hmem] with z hz
    exact (ballPairInteraction_secondRadius_hasDerivAt hN
      hz.1 hz.2.1 hz.2.2.1 hz.2.2.2).hasFDerivAt
  have cf₁ : ContinuousAt (fun z : ℝ × ℝ => f₁ z.1 z.2) (R, r) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp
      ((ballPairInteraction_radiusDeriv_continuousOn_lens hN).continuousAt
        (ballPairLensDomain_isOpen.mem_nhds hmem))
  have cf₂ : ContinuousAt (fun z : ℝ × ℝ => f₂ z.1 z.2) (R, r) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp
      ((ballPairInteraction_secondRadiusDeriv_continuousOn_lens hN).continuousAt
        (ballPairLensDomain_isOpen.mem_nhds hmem))
  have hraw := hasStrictFDerivAt_uncurry_coprod
    (u := (R, r)) (f := ballPairInteraction (N + 1)) (f₁ := f₁) (f₂ := f₂) df₁ df₂ cf₁ cf₂
  refine HasFDerivAtFilter.of_isLittleOTVS ?_
  simpa only [f₁, f₂, Function.HasUncurry.uncurry, Function.hasUncurryInduction,
    Function.hasUncurryBase, id_eq, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
      HasFDerivAtFilter.isLittleOTVS hraw

theorem ballPairInteraction_path_hasDerivAt {N : ℕ} (hN : 1 ≤ N)
    {R r : ℝ → ℝ} {R' r' x : ℝ} (hR : HasDerivAt R R' x) (hr : HasDerivAt r r' x)
    (hR0 : 0 < R x) (hr0 : 0 < r x) (hlow : |r x - 1| < R x) (hupp : R x < r x + 1) :
    HasDerivAt (fun t => ballPairInteraction (N + 1) (R t) (r t))
      (deriv (fun t => ballPairInteraction (N + 1) t (r x)) (R x) * R' +
        deriv (ballPairInteraction (N + 1) (R x)) (r x) * r') x := by
  have h := (ballPairInteraction_joint_hasStrictFDerivAt hN hR0 hr0 hlow hupp).hasFDerivAt
    |>.comp_hasDerivAt x (hR.prodMk hr)
  apply h.congr_deriv
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  ring

end TfcTf000.P2Mass
