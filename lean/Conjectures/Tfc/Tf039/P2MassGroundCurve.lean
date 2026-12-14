import Conjectures.Tfc.Tf039.P2MassCurveEntropy
import Conjectures.Tfc.Tf039.P2MassHeightBalls

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Original grounds supply the legal curve and its entropy convexity

Every hypothesis about the actual slopes is discharged from the original
p=2 canonical ground densities. The intermediate curve is a literal
L1/L^(q/2) probability density and hence a legal square-root competitor.
Its actual entropy is convex for every real q>=4, including equality at
the scalar m=2 endpoint. This is only the entropy part of DYY's variation;
strict physical interaction convexity and uniqueness remain unpaid.

The two explicit weak radial witnesses are the centered original-input
interface. This helper does not assume or claim that an arbitrary
untranslated original ground has center zero.
-/

noncomputable section
open MeasureTheory Set Filter

namespace TfcTf000.P2Mass

open RadialBoundary OriginalPositiveInverse

def densityCurve (N : ℕ) (sigma0 sigma1 : Profile N) (t : ℝ) : Profile N :=
  layerCurve N (affineHeight (unitSlope sigma0) (unitSlope sigma1) t)

theorem canonicalDensity_slope_data {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u) :
    Measurable (unitSlope (canonicalDensity (params := params) w)) ∧
      IntegrableOn (unitSlope (canonicalDensity (params := params) w)) (Ioo (0 : ℝ) 1) ∧
      MonotoneOn (unitSlope (canonicalDensity (params := params) w)) (Ioo (0 : ℝ) 1) ∧
      ContinuousOn (unitSlope (canonicalDensity (params := params) w)) (Ioo (0 : ℝ) 1) ∧
      ∃ L : ℝ, 0 < L ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, L ≤ unitSlope (canonicalDensity (params := params) w) s := by
  obtain ⟨hdom, hcont, hnn, hmax, hlevels⟩ := original_ground_height_inputs hu hp2 w
  have hR := (ground_support_p_eq_two w hu hp2).1
  have hsupp : ∀ x, x ∉ Metric.ball (0 : Space params.N) w.supportRadius →
      canonicalDensity (params := params) w x = 0 := by
    intro x hx
    simp [canonicalDensity, normalizedDensity, quadraticGroundRepresentative,
      indicator_of_notMem hx]
  have hlower := unitSlope_lower_bound hdom hcont (hnn 0) hmax hR hsupp
  refine ⟨unitSlope_measurable hdom hcont (hnn 0) hmax,
    unitSlope_integrableOn hdom hcont (hnn 0) hmax hlevels, ?_,
    unitSlope_continuousOn hdom hcont (hnn 0) hmax hlevels,
    _, hlower.1, hlower.2⟩
  intro a ha b hb hab
  rw [unitSlope, indicator_of_mem ha, indicator_of_mem hb]
  exact heightSlope_monotoneOn hdom hcont (hnn 0) hmax ha hb hab

theorem curvePrimitive_unitSlope_eq_height {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) {s : ℝ} (hs : s ∈ Icc 0 1) :
    curvePrimitive (unitSlope sigma) s = height sigma s := by
  calc
    _ = ∫ a in Ioo (0 : ℝ) s, heightSlope sigma a := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      have haunit : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, ha.2.trans_le hs.2⟩
      exact indicator_of_mem haunit _
    _ = ∫ a in (0 : ℝ)..s, heightSlope sigma a := by
      rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
    _ = height sigma s := heightSlope_primitive hsigma hcont hzero hmax hlevels hs

theorem curvePrimitive_affineHeight {k0 k1 : ℝ → ℝ}
    (hi0 : IntegrableOn k0 (Ioo (0 : ℝ) 1))
    (hi1 : IntegrableOn k1 (Ioo (0 : ℝ) 1)) (t : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    curvePrimitive (affineHeight k0 k1 t) s =
      affineHeight (curvePrimitive k0) (curvePrimitive k1) t s := by
  have hsub : Ioo (0 : ℝ) s ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨ha.1, ha.2.trans_le hs.2⟩
  unfold curvePrimitive affineHeight
  rw [integral_add ((hi0.mono_set hsub).const_mul _) ((hi1.mono_set hsub).const_mul _),
    integral_const_mul, integral_const_mul]

theorem densityCurve_original_domain {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) (hp2 : params.p = 2)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v) {t : ℝ} (ht : t ∈ Icc 0 1) :
    DensityDomain params (densityCurve params.N
      (canonicalDensity (params := params) wu) (canonicalDensity (params := params) wv) t) := by
  obtain ⟨hm0, hi0, _, _, L0, hL0, hl0⟩ := canonicalDensity_slope_data hu hp2 wu
  obtain ⟨hm1, hi1, _, _, L1, hL1, hl1⟩ := canonicalDensity_slope_data hv hp2 wv
  exact affineSlope_densityDomain hu.isAdmissible.1 hm0 hm1 hi0 hi1 hL0 hL1 hl0 hl1 ht

theorem densityCurve_original_entropy_eq {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) (hp2 : params.p = 2)
    (hq : 4 ≤ params.q) (wu : WeakRadialWitness u) (wv : WeakRadialWitness v)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ x, densityCurve params.N (canonicalDensity (params := params) wu)
        (canonicalDensity (params := params) wv) t x ^ entropyExponent params
      ∂lebesgue params.N) =
      heightEntropy (entropyExponent params)
        (affineHeight (height (canonicalDensity (params := params) wu))
          (height (canonicalDensity (params := params) wv)) t) := by
  obtain ⟨hm0, hi0, hmono0, hc0, L0, hL0, hl0⟩ := canonicalDensity_slope_data hu hp2 wu
  obtain ⟨hm1, hi1, hmono1, hc1, L1, hL1, hl1⟩ := canonicalDensity_slope_data hv hp2 wv
  obtain ⟨hdom0, hcont0, hnn0, hmax0, hlevels0⟩ := original_ground_height_inputs hu hp2 wu
  obtain ⟨hdom1, hcont1, hnn1, hmax1, hlevels1⟩ := original_ground_height_inputs hv hp2 wv
  have hL : 0 < min L0 L1 := lt_min hL0 hL1
  have hl : ∀ s ∈ Ioo (0 : ℝ) 1,
      min L0 L1 ≤ affineHeight (unitSlope (canonicalDensity (params := params) wu))
        (unitSlope (canonicalDensity (params := params) wv)) t s := by
    intro s hs
    have ha := mul_le_mul_of_nonneg_left ((min_le_left L0 L1).trans (hl0 s hs))
      (sub_nonneg.mpr ht.2)
    have hb := mul_le_mul_of_nonneg_left ((min_le_right L0 L1).trans (hl1 s hs)) ht.1
    unfold affineHeight
    nlinarith
  have hmono : MonotoneOn (affineHeight
      (unitSlope (canonicalDensity (params := params) wu))
      (unitSlope (canonicalDensity (params := params) wv)) t) (Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    unfold affineHeight
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hmono0 ha hb hab) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (hmono1 ha hb hab) ht.1)
  have hcurve := layerCurve_original_entropy_eq hu.isAdmissible hq
    ((measurable_const.mul hm0).add (measurable_const.mul hm1))
    ((hi0.const_mul (1 - t)).add (hi1.const_mul t)) hL hl hmono
    ((continuousOn_const.mul hc0).add (continuousOn_const.mul hc1))
  refine hcurve.trans ?_
  unfold heightEntropy
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change curvePrimitive (affineHeight
    (unitSlope (canonicalDensity (params := params) wu))
    (unitSlope (canonicalDensity (params := params) wv)) t) s ^ (entropyExponent params - 1) =
      affineHeight (height (canonicalDensity (params := params) wu))
        (height (canonicalDensity (params := params) wv)) t s ^ (entropyExponent params - 1)
  rw [curvePrimitive_affineHeight hi0 hi1 t ⟨hs.1.le, hs.2.le⟩]
  simp only [affineHeight,
    curvePrimitive_unitSlope_eq_height hdom0 hcont0 (hnn0 0) hmax0 hlevels0 ⟨hs.1.le, hs.2.le⟩,
    curvePrimitive_unitSlope_eq_height hdom1 hcont1 (hnn1 0) hmax1 hlevels1 ⟨hs.1.le, hs.2.le⟩]

/-- Actual original density entropy convexity, with every path hypothesis
paid. The endpoint q=4 is included and no strictness is inferred from it. -/
theorem densityCurve_original_entropy_convex {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) (hp2 : params.p = 2)
    (hq : 4 ≤ params.q) (wu : WeakRadialWitness u) (wv : WeakRadialWitness v)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ x, densityCurve params.N (canonicalDensity (params := params) wu)
        (canonicalDensity (params := params) wv) t x ^ entropyExponent params
      ∂lebesgue params.N) ≤
      (1 - t) * (∫ x, canonicalDensity (params := params) wu x ^ entropyExponent params
        ∂lebesgue params.N) +
      t * (∫ x, canonicalDensity (params := params) wv x ^ entropyExponent params
        ∂lebesgue params.N) := by
  obtain ⟨hdom0, hcont0, hnn0, hmax0, hlevels0⟩ := original_ground_height_inputs hu hp2 wu
  obtain ⟨hdom1, hcont1, hnn1, hmax1, hlevels1⟩ := original_ground_height_inputs hv hp2 wv
  have hm : 2 ≤ entropyExponent params := by unfold entropyExponent; linarith
  have hE0 := integral_density_rpow_eq_height hdom0 hcont0 hnn0 hmax0 hlevels0
    (lt_of_lt_of_le two_pos hm) (density_entropy_integrable hu.isAdmissible hdom0)
  have hE1 := integral_density_rpow_eq_height hdom1 hcont1 hnn1 hmax1 hlevels1
    (lt_of_lt_of_le two_pos hm) (density_entropy_integrable hv.isAdmissible hdom1)
  have hconvex := heightEntropy_affine_convex hm ht
    (height_continuousOn hdom0 hcont0 (hnn0 0) hmax0)
    (height_continuousOn hdom1 hcont1 (hnn1 0) hmax1)
    (fun s hs => (height_mem hdom0 hcont0 (hnn0 0) hmax0 hs).1)
    (fun s hs => (height_mem hdom1 hcont1 (hnn1 0) hmax1 hs).1)
  change (∫ x, canonicalDensity (params := params) wu x ^ entropyExponent params
    ∂lebesgue params.N) = heightEntropy (entropyExponent params)
      (height (canonicalDensity (params := params) wu)) at hE0
  change (∫ x, canonicalDensity (params := params) wv x ^ entropyExponent params
    ∂lebesgue params.N) = heightEntropy (entropyExponent params)
      (height (canonicalDensity (params := params) wv)) at hE1
  rw [densityCurve_original_entropy_eq hu hv hp2 hq wu wv ht, hE0, hE1]
  exact hconvex

end TfcTf000.P2Mass
