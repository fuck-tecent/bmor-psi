import Conjectures.Tfc.Tf039.P2MassHeightPrimitive
import Conjectures.Tfc.Tf039.P2MassHeightSlopes
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Layercake

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Actual height entropy and the m=2 endpoint

The literal entropy integral of a probability density is converted to its
actual clipped-mass height using layer cake and the genuine inverse
derivative.  Convexity of the affine-height expression follows for every
real m>=2; it is exactly affine when m=2.  This module does not assume or
claim strict entropy convexity at q=4, nor identify an interpolated density
or its Riesz interaction.  Those are separate DYY source obligations.
-/

noncomputable section
open MeasureTheory Set Filter

namespace TfcTf000.P2Mass

theorem superlevelMeasure_le_eq_lt {N : ℕ} (sigma : Profile N) {h : ℝ}
    (hlevel : lebesgue N {x | sigma x = h} = 0) :
    (lebesgue N).real {x | h ≤ sigma x} = (lebesgue N).real {x | h < sigma x} := by
  have hneq : ∀ᵐ x ∂lebesgue N, sigma x ≠ h := by
    rw [ae_iff]
    simpa only [not_not] using hlevel
  have hsets : {x | h ≤ sigma x} =ᵐ[lebesgue N] {x | h < sigma x} := by
    filter_upwards [hneq] with x hx
    exact ⟨fun hh => lt_of_le_of_ne hh hx.symm, fun hh => hh.le⟩
  exact congrArg ENNReal.toReal (measure_congr hsets)

/-- The complete real-power entropy formula uses actual finite density
entropy; no H1 or bounded height derivative near s=1 is introduced. -/
theorem integral_density_rpow_eq_height {params : Parameters}
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma)
    (hcont : Continuous sigma) (hnn : ∀ x, 0 ≤ sigma x)
    (hmax : ∀ x, sigma x ≤ sigma 0) (hlevels : NullPositiveLevels sigma)
    {m : ℝ} (hm : 0 < m)
    (hint : Integrable (fun x => sigma x ^ m) (lebesgue params.N)) :
    (∫ x, sigma x ^ m ∂lebesgue params.N) =
      m * ∫ s in Ioo (0 : ℝ) 1, height sigma s ^ (m - 1) := by
  have hzero := hnn 0
  have hH := height_continuousOn hsigma hcont hzero hmax
  have hHpow : ContinuousOn (fun s => height sigma s ^ m) (Icc 0 1) :=
    hH.rpow_const (fun _ _ => Or.inr hm.le)
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r => height sigma r ^ m)
        (heightSlope sigma s * m * height sigma s ^ (m - 1)) s := by
    intro s hs
    exact (height_hasDerivAt_slope hsigma hcont hzero hmax hlevels hs).rpow_const
      (Or.inl (height_mem_open hsigma hcont hzero hmax hs).1.ne')
  have hdnn : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 ≤ heightSlope sigma s * m * height sigma s ^ (m - 1) := by
    intro s hs
    exact mul_nonneg (mul_nonneg (heightSlope_nonnegative sigma s) hm.le)
      (Real.rpow_nonneg (height_mem_open hsigma hcont hzero hmax hs).1.le _)
  have hchange := integral_Icc_deriv_smul_of_deriv_nonneg
    (g := fun t : ℝ => (lebesgue params.N).real {x | t ≤ sigma x ^ m})
    hHpow hd hdnn (by norm_num : (0 : ℝ) ≤ 1)
  rw [height_at_zero hsigma hcont hzero, height_at_one hsigma hcont hzero hmax,
    Real.zero_rpow hm.ne', integral_Icc_eq_integral_Ioo,
    integral_Icc_eq_integral_Ioo] at hchange
  have hthreshold : ∀ s ∈ Ioo (0 : ℝ) 1,
      (lebesgue params.N).real {x | height sigma s ^ m ≤ sigma x ^ m} =
        (lebesgue params.N).real {x | height sigma s < sigma x} := by
    intro s hs
    have hh := height_mem_open hsigma hcont hzero hmax hs
    have hset : {x | height sigma s ^ m ≤ sigma x ^ m} = {x | height sigma s ≤ sigma x} := by
      ext x
      exact Real.rpow_le_rpow_iff hh.1.le (hnn x) hm
    rw [hset]
    exact superlevelMeasure_le_eq_lt sigma (hlevels _ hh)
  have hintegrand : (∫ s in Ioo (0 : ℝ) 1,
      (heightSlope sigma s * m * height sigma s ^ (m - 1)) •
        (lebesgue params.N).real {x | height sigma s ^ m ≤ sigma x ^ m}) =
      m * ∫ s in Ioo (0 : ℝ) 1, height sigma s ^ (m - 1) := by
    calc
      _ = ∫ s in Ioo (0 : ℝ) 1, m * height sigma s ^ (m - 1) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        dsimp only
        rw [smul_eq_mul, hthreshold s hs]
        have hvolume := superlevelVolume_pos hsigma.2.1 hcont
          (height_mem_open hsigma hcont hzero hmax hs).1
          (height_mem_open hsigma hcont hzero hmax hs).2
        unfold heightSlope
        field_simp [hvolume.ne']
      _ = _ := integral_const_mul _ _
  have hbounded : (fun x => sigma x ^ m) ≤ᵐ[lebesgue params.N]
      (fun _ => sigma 0 ^ m) :=
    Eventually.of_forall fun x => Real.rpow_le_rpow (hnn x) (hmax x) hm.le
  have hlayer := hint.integral_eq_integral_Ioc_meas_le
    (Eventually.of_forall fun x => Real.rpow_nonneg (hnn x) m) hbounded
  rw [integral_Ioc_eq_integral_Ioo] at hlayer
  exact hlayer.trans (hchange.symm.trans hintegrand)

def affineHeight (h0 h1 : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (1 - t) * h0 s + t * h1 s

def heightEntropy (m : ℝ) (h : ℝ → ℝ) : ℝ :=
  m * ∫ s in Ioo (0 : ℝ) 1, h s ^ (m - 1)

theorem heightEntropy_affine_convex {m t : ℝ} (hm : 2 ≤ m) (ht : t ∈ Icc 0 1)
    {h0 h1 : ℝ → ℝ} (hc0 : ContinuousOn h0 (Icc 0 1))
    (hc1 : ContinuousOn h1 (Icc 0 1))
    (hn0 : ∀ s ∈ Icc 0 1, 0 ≤ h0 s) (hn1 : ∀ s ∈ Icc 0 1, 0 ≤ h1 s) :
    heightEntropy m (affineHeight h0 h1 t) ≤
      (1 - t) * heightEntropy m h0 + t * heightEntropy m h1 := by
  have he : 1 ≤ m - 1 := by linarith
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hc : ContinuousOn (affineHeight h0 h1 t) (Icc 0 1) :=
    (continuousOn_const.mul hc0).add (continuousOn_const.mul hc1)
  have hi (h : ℝ → ℝ) (hh : ContinuousOn h (Icc 0 1)) :
      IntegrableOn (fun s => h s ^ (m - 1)) (Ioo 0 1) :=
    ((hh.rpow_const (fun _ _ => Or.inr (by linarith))).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have him := hi _ hc
  have hi0 := hi _ hc0
  have hi1 := hi _ hc1
  have hiR := (hi0.const_mul (1 - t)).add (hi1.const_mul t)
  have hpoint : ∀ s ∈ Ioo (0 : ℝ) 1,
      affineHeight h0 h1 t s ^ (m - 1) ≤
        (1 - t) * h0 s ^ (m - 1) + t * h1 s ^ (m - 1) := by
    intro s hs
    have h := (convexOn_rpow he).2 (hn0 s ⟨hs.1.le, hs.2.le⟩)
      (hn1 s ⟨hs.1.le, hs.2.le⟩) ht0 ht.1 (by ring : (1 - t) + t = 1)
    simpa only [affineHeight, smul_eq_mul] using h
  have hI := integral_mono_ae him hiR
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpoint))
  change (∫ s in Ioo (0 : ℝ) 1, affineHeight h0 h1 t s ^ (m - 1)) ≤
    ∫ s in Ioo (0 : ℝ) 1, (1 - t) * h0 s ^ (m - 1) + t * h1 s ^ (m - 1) at hI
  rw [integral_add (hi0.const_mul _) (hi1.const_mul _), integral_const_mul,
    integral_const_mul] at hI
  unfold heightEntropy
  have hscaled := mul_le_mul_of_nonneg_left hI (show 0 ≤ m by linarith)
  nlinarith only [hscaled]

/-- At the source endpoint q=4 (m=2) entropy is affine.  All strictness
must therefore come from the actual interaction, which is not an input. -/
theorem heightEntropy_two_affine {h0 h1 : ℝ → ℝ} {t : ℝ}
    (hi0 : IntegrableOn h0 (Ioo (0 : ℝ) 1))
    (hi1 : IntegrableOn h1 (Ioo (0 : ℝ) 1)) :
    heightEntropy 2 (affineHeight h0 h1 t) =
      (1 - t) * heightEntropy 2 h0 + t * heightEntropy 2 h1 := by
  simp only [heightEntropy, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  unfold affineHeight
  rw [integral_add (hi0.const_mul _) (hi1.const_mul _), integral_const_mul,
    integral_const_mul]
  ring

end TfcTf000.P2Mass
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# The actual intermediate curve has the prescribed clipped height

For a positive nondecreasing slope the balls are nested. This proves the
pointwise minimum formula and then the actual clipped-mass identity by
finite-product Fubini. Thus the interpolated height is attached to the
literal probability density curve; this is not an assumed profile law.
Strict interaction convexity and original uniqueness remain separate.
-/

noncomputable section
open MeasureTheory Set Filter

namespace TfcTf000.P2Mass

local instance (N : ℕ) : SFinite (lebesgue N) := by unfold lebesgue; infer_instance

def curvePrimitive (k : ℝ → ℝ) (s : ℝ) : ℝ := ∫ a in Ioo (0 : ℝ) s, k a

private theorem ballLayer_row_integrable {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a) (x : Space N) :
    IntegrableOn (fun a => ballLayer N k a x) (Ioo (0 : ℝ) 1) := by
  have hm : AEStronglyMeasurable (fun a => ballLayer N k a x)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((ballLayer_measurable hk).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  apply hi.mono' hm
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
  unfold ballLayer
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_pos (hpos a ha)]
  · simpa only [norm_zero] using (hpos a ha).le

private theorem split_row {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (x : Space N) :
    layerCurve N k x = (∫ a in Ioo (0 : ℝ) s, ballLayer N k a x) +
      ∫ a in Ioo s 1, ballLayer N k a x := by
  have hrow := ballLayer_row_integrable hk hi hpos x
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (0 : ℝ) ≤ 1)).mpr hrow
  have hleft := hint.mono_set (by
    rw [uIcc_of_le hs.1.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun a ha => ⟨ha.1, ha.2.trans hs.2.le⟩)
  have hright := hint.mono_set (by
    rw [uIcc_of_le hs.2.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun a ha => ⟨hs.1.le.trans ha.1, ha.2⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hleft hright
  simpa only [intervalIntegral.integral_of_le hs.1.le,
    intervalIntegral.integral_of_le hs.2.le,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, layerCurve] using hsplit.symm

/-- Nested actual balls give a true pointwise clipping identity. -/
theorem layerCurve_min_curvePrimitive {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (x : Space N) :
    min (layerCurve N k x) (curvePrimitive k s) =
      ∫ a in Ioo (0 : ℝ) s, ballLayer N k a x := by
  have hsplit := split_row hk hi hpos hs x
  have hsubset : Ioo (0 : ℝ) s ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨ha.1, ha.2.trans hs.2⟩
  have hrightsubset : Ioo s 1 ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨hs.1.trans ha.1, ha.2⟩
  by_cases hb : ‖x‖ < ballRadius N (k s)
  · have hprefix : (∫ a in Ioo (0 : ℝ) s, ballLayer N k a x) = curvePrimitive k s := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      have hradius := ballRadius_antitone (N := N) (hpos a (hsubset ha))
        (hmono (hsubset ha) hs ha.2.le)
      exact if_pos (hb.trans_le hradius)
    have hrightnn : 0 ≤ ∫ a in Ioo s 1, ballLayer N k a x := by
      apply integral_nonneg_of_ae
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
      unfold ballLayer
      split_ifs
      · exact (hpos a (hrightsubset ha)).le
      · exact le_rfl
    have hle : curvePrimitive k s ≤ layerCurve N k x := by rw [hsplit, hprefix]; linarith
    rw [min_eq_right hle, hprefix]
  · have htail : (∫ a in Ioo s 1, ballLayer N k a x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
      have hradius := ballRadius_antitone (N := N) (hpos s hs)
        (hmono hs (hrightsubset ha) ha.1.le)
      exact if_neg (fun hx => hb (hx.trans_le hradius))
    have hrowleft := (ballLayer_row_integrable hk hi hpos x).mono_set hsubset
    have hkileft := hi.mono_set hsubset
    have hle : (∫ a in Ioo (0 : ℝ) s, ballLayer N k a x) ≤ curvePrimitive k s := by
      apply integral_mono_ae hrowleft hkileft
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
      unfold ballLayer
      split_ifs
      · exact le_rfl
      · exact (hpos a (hsubset ha)).le
    rw [hsplit, htail, add_zero, min_eq_left hle]

/-- Fubini follows genuine product finiteness. This is the actual
S_sigma_t(h_t(s))=s relation used by the source path construction. -/
theorem heightMass_layerCurve_curvePrimitive {params : Parameters} (hN : 1 ≤ params.N)
    {k : ℝ → ℝ} (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    {L : ℝ} (hL : 0 < L) (hlower : ∀ a ∈ Ioo (0 : ℝ) 1, L ≤ k a)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    heightMass (layerCurve params.N k) (curvePrimitive k s) = s := by
  have hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a := fun a ha => hL.trans_le (hlower a ha)
  have hsubset : Ioo (0 : ℝ) s ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨ha.1, ha.2.trans hs.2⟩
  have hprod := (ballLayer_integrable_prod (N := params.N) hk hi hL hlower).mono_measure
    (Measure.prod_mono (Measure.restrict_mono_set volume hsubset) le_rfl)
  have hswap := integral_integral_swap
    (f := fun (a : ℝ) (x : Space params.N) => ballLayer params.N k a x) hprod
  unfold heightMass clippedDensity
  calc
    _ = ∫ x : Space params.N, (∫ a in Ioo (0 : ℝ) s,
        ballLayer params.N k a x) ∂lebesgue params.N := by
      apply integral_congr_ae
      exact Eventually.of_forall (layerCurve_min_curvePrimitive hk hi hpos hmono hs)
    _ = ∫ a : ℝ in Ioo (0 : ℝ) s, ∫ x : Space params.N,
        ballLayer params.N k a x ∂lebesgue params.N := hswap.symm
    _ = ∫ a in Ioo (0 : ℝ) s, (1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      exact ballLayer_row_mass hN k (hpos a (hsubset ha))
    _ = s := by norm_num [setIntegral_const, measureReal_def, hs.1.le]

end TfcTf000.P2Mass
end
end
