import Conjectures.Tfc.Tf039.P2MassCurveDistribution
import Conjectures.Tfc.Tf039.P2MassCurveHeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# The genuine slope primitive on the closed mass interval

Integrable slopes have a continuous primitive through both endpoints.
FTC gives its actual derivative at each interior continuity point. These
are properties of curvePrimitive itself, not height or endpoint bounds
assumed for an interpolated density.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem curvePrimitive_zero (k : ℝ → ℝ) : curvePrimitive k 0 = 0 := by
  simp [curvePrimitive]

theorem curvePrimitive_continuousOn {k : ℝ → ℝ}
    (hi : IntegrableOn k (Ioo (0 : ℝ) 1)) :
    ContinuousOn (curvePrimitive k) (Icc (0 : ℝ) 1) := by
  have hIcc : IntegrableOn k (Icc (0 : ℝ) 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact hi
  have hc := intervalIntegral.continuousOn_primitive hIcc
  have heq : (fun s : ℝ => ∫ a in Ioc (0 : ℝ) s, k a) = curvePrimitive k := by
    funext s
    exact integral_Ioc_eq_integral_Ioo
  rwa [heq] at hc

theorem curvePrimitive_hasDerivAt {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    {s : ℝ} (hs : s ∈ Ioo 0 1) (hc : ContinuousAt k s) :
    HasDerivAt (curvePrimitive k) (k s) s := by
  have hleft : IntegrableOn k (Ioo (0 : ℝ) s) :=
    hi.mono_set (fun a ha => ⟨ha.1, ha.2.trans hs.2⟩)
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mpr hleft
  apply (intervalIntegral.integral_hasDerivAt_right hint
    hk.stronglyMeasurable.stronglyMeasurableAtFilter hc).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs.1] with a ha
  rw [curvePrimitive, intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]

theorem curvePrimitive_nonnegative {k : ℝ → ℝ}
    (hnn : ∀ a ∈ Ioo (0 : ℝ) 1, 0 ≤ k a) {s : ℝ} (hs : s ∈ Icc 0 1) :
    0 ≤ curvePrimitive k s := by
  apply integral_nonneg_of_ae
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
  exact hnn a ⟨ha.1, ha.2.trans_le hs.2⟩

end TfcTf000.P2Mass
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Literal entropy of the interpolated density

Strict layer cake uses the actual superlevel balls proved in
CurveDistribution. FTC change of variable then cancels the genuine ball
volume against k(s). The result identifies the literal density integral
with the scalar height expression. Its finite integral is an explicit
local hypothesis; the original consumer pays it from DensityDomain.
No strict entropy convexity, interaction convexity or uniqueness is
assumed here. In particular the m=2 entropy remains affine.
-/

noncomputable section
open MeasureTheory Set Filter

namespace TfcTf000.P2Mass

theorem bounded_strict_layercake {N : ℕ} {f : Profile N} {M : ℝ}
    (hi : Integrable f (lebesgue N)) (hnn : 0 ≤ᵐ[lebesgue N] f)
    (hb : f ≤ᵐ[lebesgue N] (fun _ => M)) :
    (∫ x, f x ∂lebesgue N) =
      ∫ h in Ioo (0 : ℝ) M, (lebesgue N).real {x | h < f x} := by
  rw [hi.integral_eq_integral_meas_lt hnn]
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    nullMeasurableSet_Ioi Ioo_subset_Ioi_self
  apply Eventually.of_forall
  intro h hh
  have hMh : M ≤ h := le_of_not_gt (fun hhM => hh.2 ⟨hh.1, hhM⟩)
  have hz : lebesgue N {x | h < f x} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hb] with x hx
    exact not_lt.mpr (hx.trans hMh)
  simp only [measureReal_def, hz, ENNReal.toReal_zero]

/-- This is an identity for the density itself, with a proved physical
superlevel distribution and finite entropy. -/
theorem layerCurve_entropy_eq {params : Parameters} (hN : 1 ≤ params.N)
    {k : ℝ → ℝ} (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    {L : ℝ} (hL : 0 < L) (hlower : ∀ s ∈ Ioo (0 : ℝ) 1, L ≤ k s)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1))
    (hc : ContinuousOn k (Ioo (0 : ℝ) 1)) {m : ℝ} (hm : 1 ≤ m)
    (hentropy : Integrable (fun x => layerCurve params.N k x ^ m) (lebesgue params.N)) :
    (∫ x, layerCurve params.N k x ^ m ∂lebesgue params.N) =
      heightEntropy m (curvePrimitive k) := by
  have hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s := fun s hs => hL.trans_le (hlower s hs)
  have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hb := layerCurve_bounds_and_support (N := params.N) hk hi hL hlower
  have hHnn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ curvePrimitive k s :=
    fun s hs => curvePrimitive_nonnegative (fun a ha => (hpos a ha).le) hs
  have hH := curvePrimitive_continuousOn hi
  have hHpow := hH.rpow_const (fun s hs => Or.inr hmpos.le)
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun a => curvePrimitive k a ^ m)
        (k s * m * curvePrimitive k s ^ (m - 1)) s := by
    intro s hs
    exact (curvePrimitive_hasDerivAt hk hi hs
      ((hc s hs).continuousAt (Ioo_mem_nhds hs.1 hs.2))).rpow_const (Or.inr hm)
  have hdnn : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 ≤ k s * m * curvePrimitive k s ^ (m - 1) := by
    intro s hs
    exact mul_nonneg (mul_nonneg (hpos s hs).le hmpos.le)
      (Real.rpow_nonneg (hHnn s ⟨hs.1.le, hs.2.le⟩) _)
  have hchange := integral_Icc_deriv_smul_of_deriv_nonneg
    (g := fun h : ℝ => (lebesgue params.N).real {x | h < layerCurve params.N k x ^ m})
    hHpow hd hdnn (by norm_num : (0 : ℝ) ≤ 1)
  rw [curvePrimitive_zero, Real.zero_rpow hmpos.ne',
    integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo] at hchange
  have hthreshold : ∀ s ∈ Ioo (0 : ℝ) 1,
      (lebesgue params.N).real {x | curvePrimitive k s ^ m < layerCurve params.N k x ^ m} =
        (k s)⁻¹ := by
    intro s hs
    have hset : {x | curvePrimitive k s ^ m < layerCurve params.N k x ^ m} =
        {x | curvePrimitive k s < layerCurve params.N k x} := by
      ext x
      exact Real.rpow_lt_rpow_iff (hHnn s ⟨hs.1.le, hs.2.le⟩) (hb x).1 hmpos
    rw [hset]
    exact layerCurve_superlevel_volume hN hk hi hpos hmono hs
      ((hc s hs).continuousAt (Ioo_mem_nhds hs.1 hs.2))
  have hintegrand : (∫ s in Ioo (0 : ℝ) 1,
      (k s * m * curvePrimitive k s ^ (m - 1)) •
        (lebesgue params.N).real {x | curvePrimitive k s ^ m < layerCurve params.N k x ^ m}) =
      heightEntropy m (curvePrimitive k) := by
    unfold heightEntropy
    calc
      _ = ∫ s in Ioo (0 : ℝ) 1, m * curvePrimitive k s ^ (m - 1) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        dsimp only
        rw [smul_eq_mul, hthreshold s hs]
        field_simp [(hpos s hs).ne']
      _ = _ := integral_const_mul _ _
  have hlayer := bounded_strict_layercake hentropy
    (Eventually.of_forall fun x => Real.rpow_nonneg (hb x).1 m)
    (Eventually.of_forall fun x =>
      Real.rpow_le_rpow (hb x).1 (hb x).2.1 hmpos.le)
  exact hlayer.trans (hchange.symm.trans hintegrand)

/-- The finite entropy premise of the local formula is discharged for
the actual legal density curve with the original real exponent q/2. -/
theorem layerCurve_original_entropy_eq {params : Parameters} (hp : params.IsAdmissible)
    (hq : 4 ≤ params.q) {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    {L : ℝ} (hL : 0 < L) (hlower : ∀ s ∈ Ioo (0 : ℝ) 1, L ≤ k s)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1))
    (hc : ContinuousOn k (Ioo (0 : ℝ) 1)) :
    (∫ x, layerCurve params.N k x ^ entropyExponent params ∂lebesgue params.N) =
      heightEntropy (entropyExponent params) (curvePrimitive k) := by
  have hdom := layerCurve_densityDomain hp.1 hk hi hL hlower
  apply layerCurve_entropy_eq hp.1 hk hi hL hlower hmono hc
  · unfold entropyExponent
    linarith
  · exact density_entropy_integrable hp hdom

end TfcTf000.P2Mass
end
end
