import Conjectures.Tfc.Tf039.CriticalProfileDefinitions
import Conjectures.Tfc.Tf039.P2MassBallLayers
import Conjectures.Tfc.Tf039.TF039RoughHeightInverse20261016
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.



noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.TF039RoughReconstruction20261016

def roughSlope {N : ℕ} (rho : Profile N) (s : ℝ) : ℝ :=
  (Set.Ioo (0 : ℝ) 1).indicator
    (fun t => derivWithin (TF039RoughHeightInverse20261016.roughHeight rho)
      (Set.Ioi t) t) s

def roughCurve {N : ℕ} (rho0 rho1 : Profile N) (theta : ℝ) : Profile N :=
  P2Mass.layerCurve N (fun s =>
    (1 - theta) * roughSlope rho0 s + theta * roughSlope rho1 s)

theorem roughSlope_data {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho) :
    Measurable (roughSlope rho) ∧ MonotoneOn (roughSlope rho) (Ioo 0 1) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, 0 < roughSlope rho s := by
  let h : ℝ → ℝ := TF039RoughHeightInverse20261016.roughHeight rho
  have hConv : ConvexOn ℝ (Ico (0 : ℝ) 1) h :=
    TF039RoughHeightInverse20261016.roughHeight_convexOn hrho
  have hMono := hConv.monotoneOn_rightDeriv
  have hStrict : StrictMonoOn h (Ico (0 : ℝ) 1) :=
    TF039RoughHeightInverse20261016.roughHeight_strictMonoOn hrho
  have hZero : h 0 = 0 := TF039RoughHeightInverse20261016.roughHeight_zero hrho
  refine ⟨?_, ?_, ?_⟩
  · exact (measurable_derivWithin_Ioi (f := h)).indicator measurableSet_Ioo
  · intro s hs t ht hst
    have hs' : s ∈ interior (Ico (0 : ℝ) 1) := by simpa only [interior_Ico] using hs
    have ht' : t ∈ interior (Ico (0 : ℝ) 1) := by simpa only [interior_Ico] using ht
    simpa only [roughSlope, indicator_of_mem hs, indicator_of_mem ht] using
      hMono hs' ht' hst
  · intro s hs
    have hs' : s ∈ interior (Ico (0 : ℝ) 1) := by simpa only [interior_Ico] using hs
    have hsIco : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have h0Ico : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
    have hpos : 0 < h s := by simpa only [hZero] using hStrict h0Ico hsIco hs.1
    have hslope : slope h 0 s ≤ derivWithin h (Iio s) s :=
      hConv.slope_le_leftDeriv_of_mem_interior h0Ico hs' hs.1
    have hderiv : derivWithin h (Iio s) s ≤ derivWithin h (Ioi s) s :=
      hConv.leftDeriv_le_rightDeriv_of_mem_interior hs'
    have hslopePos : 0 < slope h 0 s := by
      rw [slope_def_field, hZero]
      simpa only [sub_zero, sub_zero] using div_pos hpos hs.1
    have hkpos : 0 < derivWithin h (Ioi s) s := hslopePos.trans_le (hslope.trans hderiv)
    simpa only [roughSlope, indicator_of_mem hs] using hkpos

theorem roughSlope_primitive {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    IntervalIntegrable (roughSlope rho) volume 0 s ∧
      (∫ t in (0 : ℝ)..s, roughSlope rho t) =
        TF039RoughHeightInverse20261016.roughHeight rho s := by
  let h : ℝ → ℝ := TF039RoughHeightInverse20261016.roughHeight rho
  have hConv : ConvexOn ℝ (Ico (0 : ℝ) 1) h :=
    TF039RoughHeightInverse20261016.roughHeight_convexOn hrho
  have hZero : h 0 = 0 := TF039RoughHeightInverse20261016.roughHeight_zero hrho
  have hCont : ContinuousOn h (Icc (0 : ℝ) s) :=
    (TF039RoughHeightInverse20261016.roughHeight_continuousOn hrho).mono (by
      intro t ht
      exact ⟨ht.1, lt_of_le_of_lt ht.2 hs.2⟩)
  have hDeriv : ∀ t ∈ Ioo (0 : ℝ) s,
      HasDerivWithinAt h (roughSlope rho t) (Ioi t) t := by
    intro t ht
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_trans ht.2 hs.2⟩
    have htInterior : t ∈ interior (Ico (0 : ℝ) 1) := by
      simpa only [interior_Ico] using ht01
    simpa only [roughSlope, indicator_of_mem ht01] using
      hConv.hasDerivWithinAt_rightDeriv_of_mem_interior htInterior
  have hNonneg : ∀ t ∈ Ioo (0 : ℝ) s, 0 ≤ roughSlope rho t := by
    intro t ht
    exact ((roughSlope_data hrho).2.2 t ⟨ht.1, lt_trans ht.2 hs.2⟩).le
  have hIntegrableOn : IntegrableOn (roughSlope rho) (Ioc (0 : ℝ) s) :=
    intervalIntegral.integrableOn_deriv_right_of_nonneg hCont hDeriv hNonneg
  have hIntervalIntegrable : IntervalIntegrable (roughSlope rho) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).2 hIntegrableOn
  refine ⟨hIntervalIntegrable, ?_⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    hs.1 hCont hDeriv hIntervalIntegrable
  simpa only [hZero, sub_zero] using hFTC

/- The right derivative reads the strict superlevel even when the level has
positive measure. This is the first unpaid bridge toward rough AE endpoints. -/
private theorem rrp_heightMass_hasDerivWithinAt_right {N : ℕ} {rho : Profile N}
    (hInt : Integrable rho (lebesgue N)) {a : ℝ} (ha : 0 < a) :
    HasDerivWithinAt (P2Mass.heightMass rho)
      ((lebesgue N).real {x | a < rho x}) (Ioi a) a := by
  let μ := lebesgue N
  let S : Set (Space N) := {x | a / 2 < rho x}
  let E : Set (Space N) := {x | a < rho x}
  let B : Space N → ℝ := S.indicator (fun _ => 1)
  let Q : ℝ → Space N → ℝ := fun t x =>
    (min (rho x) t - min (rho x) a) / (t - a)
  have hSmeas : NullMeasurableSet S μ := by
    change NullMeasurableSet (rho ⁻¹' Ioi (a / 2)) μ
    exact hInt.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  have hEmeas : NullMeasurableSet E μ := by
    change NullMeasurableSet (rho ⁻¹' Ioi a) μ
    exact hInt.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  have hSfinite : μ S < ⊤ := hInt.measure_gt_lt_top (by linarith : 0 < a / 2)
  have hBInt : Integrable B μ :=
    (integrableOn_const hSfinite.ne).integrable_indicator₀ hSmeas
  have hQMeas (t : ℝ) : AEStronglyMeasurable (Q t) μ := by
    change AEStronglyMeasurable
      (fun x => (P2Mass.clippedDensity rho t x - P2Mass.clippedDensity rho a x) /
        (t - a)) μ
    exact (((P2Mass.clippedDensity_measurable hInt.1 t).aemeasurable.sub
      (P2Mass.clippedDensity_measurable hInt.1 a).aemeasurable).div_const _).aestronglyMeasurable
  have hQBound (t : ℝ) (ht : a < t) (x : Space N) : ‖Q t x‖ ≤ B x := by
    have htpos : 0 < t - a := sub_pos.mpr ht
    by_cases hx : a < rho x
    · have hxS : x ∈ S := lt_trans (by linarith : a / 2 < a) hx
      have hnum0 : 0 ≤ min (rho x) t - min (rho x) a :=
        sub_nonneg.mpr (min_le_min_left _ ht.le)
      have hq0 : 0 ≤ Q t x := div_nonneg hnum0 htpos.le
      have hq1 : Q t x ≤ 1 := by
        apply (div_le_iff₀ htpos).2
        change min (rho x) t - min (rho x) a ≤ 1 * (t - a)
        rw [one_mul, min_eq_right hx.le]
        exact sub_le_sub_right (min_le_right _ _) a
      simpa only [Real.norm_eq_abs, abs_of_nonneg hq0, B,
        indicator_of_mem hxS] using hq1
    · have hxle : rho x ≤ a := le_of_not_gt hx
      have hqa : Q t x = 0 := by
        simp only [Q, min_eq_left (hxle.trans ht.le), min_eq_left hxle, sub_self,
          zero_div]
      rw [hqa, norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hQLim (x : Space N) :
      Tendsto (fun t => Q t x) (𝓝[Ioi a] a) (𝓝 (E.indicator (fun _ => (1 : ℝ)) x)) := by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      change a < rho x at hx
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds hx).filter_mono
          nhdsWithin_le_nhds] with t ht htx
      symm
      have htne : t - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
      simp only [Q, min_eq_right htx.le, min_eq_right hx.le]
      exact div_self htne
    · rw [indicator_of_notMem hx]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      symm
      have hxle : rho x ≤ a := le_of_not_gt hx
      simp only [Q, min_eq_left (hxle.trans ht.le), min_eq_left hxle,
        sub_self, zero_div]
  have hDCT : Tendsto (fun t => ∫ x, Q t x ∂μ) (𝓝[Ioi a] a)
      (𝓝 (∫ x, E.indicator (fun _ => (1 : ℝ)) x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall hQMeas)
      (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact Eventually.of_forall (hQBound t ht))
      hBInt (Eventually.of_forall hQLim)
  have hEIntegral : (∫ x, E.indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real E := by
    calc
      _ = ∫ x, (toMeasurable μ E).indicator (fun _ => (1 : ℝ)) x ∂μ :=
        integral_congr_ae (indicator_ae_eq_of_ae_eq_set hEmeas.toMeasurable_ae_eq.symm)
      _ = μ.real (toMeasurable μ E) := integral_indicator_one (measurableSet_toMeasurable μ E)
      _ = μ.real E := congrArg ENNReal.toReal (measure_congr hEmeas.toMeasurable_ae_eq)
  have hIntegralQ (t : ℝ) (ht : a < t) :
      (∫ x, Q t x ∂μ) = slope (P2Mass.heightMass rho) a t := by
    have ht0 : 0 ≤ t := ha.le.trans ht.le
    have hIt := P2Mass.clippedDensity_integrable hInt ht0
    have hIa := P2Mass.clippedDensity_integrable hInt ha.le
    change Integrable (fun x : Space N => min (rho x) t) μ at hIt
    change Integrable (fun x : Space N => min (rho x) a) μ at hIa
    calc
      _ = ((∫ x, P2Mass.clippedDensity rho t x ∂μ) -
          (∫ x, P2Mass.clippedDensity rho a x ∂μ)) / (t - a) := by
        dsimp only [Q]
        rw [integral_div, integral_sub hIt hIa]
        rfl
      _ = slope (P2Mass.heightMass rho) a t := by
        rw [slope_def_field]
        rfl
  have hSlopeLim : Tendsto (slope (P2Mass.heightMass rho) a)
      (𝓝[Ioi a] a) (𝓝 (μ.real E)) := by
    rw [← hEIntegral]
    exact hDCT.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hIntegralQ t ht)
  exact (hasDerivWithinAt_iff_tendsto_slope'
    (show a ∉ Ioi a by exact lt_irrefl a)).2 hSlopeLim


private theorem rrm_threshold_iff {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho)
    {s z : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (hz : 0 ≤ z) :
    z < TF039RoughHeightInverse20261016.roughHeight rho s ↔
      P2Mass.heightMass rho z < s := by
  have hInt : Integrable rho (lebesgue N) :=
    memLp_one_iff_integrable.mp hrho.memLp_one
  obtain ⟨hh0, hhA⟩ :=
    TF039RoughHeightInverse20261016.roughHeight_spec hrho hs
  constructor
  · intro hzh
    have hle : P2Mass.heightMass rho z ≤ s := by
      rw [← hhA]
      exact (P2Mass.heightMass_monoOn hInt) hz hh0 hzh.le
    have hzOne : P2Mass.heightMass rho z < 1 := hle.trans_lt hs.2
    have hstrict := TF039RoughHeightInverse20261016.heightMass_strict_below_one
      hrho hz hzh hzOne
    rwa [hhA] at hstrict
  · intro hAs
    by_contra hnot
    have hhz : TF039RoughHeightInverse20261016.roughHeight rho s ≤ z :=
      le_of_not_gt hnot
    have hle := (P2Mass.heightMass_monoOn hInt) hh0 hz hhz
    rw [hhA] at hle
    exact (not_le_of_gt hAs) hle

private theorem rrm_heightMass_bounds {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho)
    {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ P2Mass.heightMass rho z ∧ P2Mass.heightMass rho z ≤ 1 := by
  have hInt : Integrable rho (lebesgue N) :=
    memLp_one_iff_integrable.mp hrho.memLp_one
  have hClip : Integrable (P2Mass.clippedDensity rho z) (lebesgue N) :=
    P2Mass.clippedDensity_integrable hInt hz
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hrho.nonnegative] with x hx
    exact le_min hx hz
  · rw [← hrho.mass]
    apply integral_mono hClip hInt
    intro x
    exact min_le_left _ _


/- Append inside TfcTf000.TF039RoughReconstruction20261016 after the moment author's
   actual-green private rrm_threshold_iff and rrm_heightMass_bounds. -/

private theorem rrp_heightMass_eq_of_roughHeight_eq {N : ℕ}
    {rho sigma : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho)
    (hsigma : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity sigma)
    (hheight : ∀ s ∈ Ico (0 : ℝ) 1,
      TF039RoughHeightInverse20261016.roughHeight rho s =
        TF039RoughHeightInverse20261016.roughHeight sigma s)
    {z : ℝ} (hz : 0 ≤ z) :
    P2Mass.heightMass rho z = P2Mass.heightMass sigma z := by
  have hrhoBounds := rrm_heightMass_bounds hrho hz
  have hsigmaBounds := rrm_heightMass_bounds hsigma hz
  have hcut (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      P2Mass.heightMass rho z < s ↔ P2Mass.heightMass sigma z < s := by
    calc
      P2Mass.heightMass rho z < s ↔
          z < TF039RoughHeightInverse20261016.roughHeight rho s :=
        (rrm_threshold_iff hrho hs hz).symm
      _ ↔ z < TF039RoughHeightInverse20261016.roughHeight sigma s := by
        rw [hheight s hs]
      _ ↔ P2Mass.heightMass sigma z < s := rrm_threshold_iff hsigma hs hz
  apply le_antisymm
  · by_contra hnot
    have hlt : P2Mass.heightMass sigma z < P2Mass.heightMass rho z :=
      lt_of_not_ge hnot
    let s := (P2Mass.heightMass sigma z + P2Mass.heightMass rho z) / 2
    have hs : s ∈ Ico (0 : ℝ) 1 := by
      dsimp [s]
      constructor <;> linarith [hrhoBounds.1, hrhoBounds.2, hsigmaBounds.1, hlt]
    have hsigmaLt : P2Mass.heightMass sigma z < s := by dsimp [s]; linarith
    have hrhoLt : P2Mass.heightMass rho z < s := (hcut s hs).mpr hsigmaLt
    dsimp [s] at hrhoLt
    linarith
  · by_contra hnot
    have hlt : P2Mass.heightMass rho z < P2Mass.heightMass sigma z :=
      lt_of_not_ge hnot
    let s := (P2Mass.heightMass rho z + P2Mass.heightMass sigma z) / 2
    have hs : s ∈ Ico (0 : ℝ) 1 := by
      dsimp [s]
      constructor <;> linarith [hrhoBounds.1, hsigmaBounds.1, hsigmaBounds.2, hlt]
    have hrhoLt : P2Mass.heightMass rho z < s := by dsimp [s]; linarith
    have hsigmaLt : P2Mass.heightMass sigma z < s := (hcut s hs).mp hrhoLt
    dsimp [s] at hsigmaLt
    linarith

/- Append inside TfcTf000.TF039RoughReconstruction20261016 after
   rrp_heightMass_hasDerivWithinAt_right. -/

private theorem rrp_superlevels_eq_of_heightMass_eq {N : ℕ}
    {rho sigma : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho)
    (hsigma : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity sigma)
    (hmass : ∀ z : ℝ, 0 ≤ z →
      P2Mass.heightMass rho z = P2Mass.heightMass sigma z)
    (t : ℝ) (ht : 0 < t) :
    lebesgue N {x | t < rho x} = lebesgue N {x | t < sigma x} := by
  have hIρ : Integrable rho (lebesgue N) := memLp_one_iff_integrable.mp hrho.memLp_one
  have hIσ : Integrable sigma (lebesgue N) := memLp_one_iff_integrable.mp hsigma.memLp_one
  have hDρ := rrp_heightMass_hasDerivWithinAt_right hIρ ht
  have hDσ := rrp_heightMass_hasDerivWithinAt_right hIσ ht
  have hDρOnσ : HasDerivWithinAt (P2Mass.heightMass sigma)
      ((lebesgue N).real {x | t < rho x}) (Ioi t) t :=
    hDρ.congr
      (fun z hz => (hmass z (le_trans ht.le hz.le)).symm)
      (hmass t ht.le).symm
  have hreal : (lebesgue N).real {x | t < rho x} =
      (lebesgue N).real {x | t < sigma x} := by
    calc
      (lebesgue N).real {x | t < rho x} =
          derivWithin (P2Mass.heightMass sigma) (Ioi t) t :=
        (hDρOnσ.derivWithin (uniqueDiffWithinAt_Ioi t)).symm
      _ = (lebesgue N).real {x | t < sigma x} :=
        hDσ.derivWithin (uniqueDiffWithinAt_Ioi t)
  have hfρ : lebesgue N {x | t < rho x} ≠ ⊤ := (hIρ.measure_gt_lt_top ht).ne
  have hfσ : lebesgue N {x | t < sigma x} ≠ ⊤ := (hIσ.measure_gt_lt_top ht).ne
  exact (ENNReal.toReal_eq_toReal_iff' hfρ hfσ).mp hreal

/- Append inside TfcTf000.TF039RoughReconstruction20261016. The hypothesis is the
   strict-superlevel consequence still to be paid by the heightMass bridge. -/

private theorem rrp_centeredRadial_ae_eq_of_superlevels {N : ℕ} (hN : 1 ≤ N)
    {rho sigma : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho)
    (hsigma : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity sigma)
    (hcrho : CriticalProfile.CenteredRadial rho)
    (hcsigma : CriticalProfile.CenteredRadial sigma)
    (hlevels : ∀ t : ℝ, 0 < t →
      lebesgue N {x | t < rho x} = lebesgue N {x | t < sigma x}) :
    rho =ᵐ[lebesgue N] sigma := by
  obtain ⟨U, hUanti, hUnn, hUae⟩ := hcrho
  obtain ⟨V, hVanti, hVnn, hVae⟩ := hcsigma
  let ustar : Profile N := OriginalRearrangement.radialRepresentative U
  let vstar : Profile N := OriginalRearrangement.radialRepresentative V
  have hInt : Integrable rho (lebesgue N) := memLp_one_iff_integrable.mp hrho.memLp_one
  have huMeas : AEMeasurable ustar (lebesgue N) :=
    (aemeasurable_congr hUae).mp hInt.1.aemeasurable
  have hvMeas : AEMeasurable vstar (lebesgue N) :=
    (aemeasurable_congr hVae).mp
      (memLp_one_iff_integrable.mp hsigma.memLp_one).1.aemeasurable
  have hSource : AEMeasurable rho (lebesgue N) := hInt.1.aemeasurable
  have hcriterionU : OriginalRearrangement.IsSymmetricDecreasingRearrangement rho ustar := by
    refine ⟨hSource, hrho.nonnegative, fun t ht => hInt.measure_gt_lt_top ht,
      huMeas, OriginalRearrangement.radialRepresentative_nonnegative hUnn, ?_, ?_⟩
    · refine ⟨U, hUanti, hUnn, ?_⟩
      intro x hx
      simp only [ustar, OriginalRearrangement.radialRepresentative, if_neg hx]
    · intro t ht
      have heq : ({x | t < rho x} : Set (Space N)) =ᵐ[lebesgue N]
          {x | t < ustar x} := by
        filter_upwards [hUae] with x hx
        change (t < rho x) ↔ (t < ustar x)
        rw [hx]
      exact (measure_congr heq).symm
  have hcriterionV : OriginalRearrangement.IsSymmetricDecreasingRearrangement rho vstar := by
    refine ⟨hSource, hrho.nonnegative, fun t ht => hInt.measure_gt_lt_top ht,
      hvMeas, OriginalRearrangement.radialRepresentative_nonnegative hVnn, ?_, ?_⟩
    · refine ⟨V, hVanti, hVnn, ?_⟩
      intro x hx
      simp only [vstar, OriginalRearrangement.radialRepresentative, if_neg hx]
    · intro t ht
      have heq : ({x | t < sigma x} : Set (Space N)) =ᵐ[lebesgue N]
          {x | t < vstar x} := by
        filter_upwards [hVae] with x hx
        change (t < sigma x) ↔ (t < vstar x)
        rw [hx]
      exact (measure_congr heq).symm.trans (hlevels t ht).symm
  exact (hUae.trans (hcriterionU.unique_ae hN hcriterionV)).trans hVae.symm


/-- The inverse superlevel has exactly the remaining clipped mass as its
Lebesgue measure on the physical mass interval. -/
private theorem rrm_threshold_measure {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho)
    {z : ℝ} (hz : 0 ≤ z) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1))
      {s : ℝ | z < TF039RoughHeightInverse20261016.roughHeight rho s} =
      ENNReal.ofReal (1 - P2Mass.heightMass rho z) := by
  have hAz0 := (rrm_heightMass_bounds hrho hz).1
  rw [Measure.restrict_apply' measurableSet_Ioo]
  have hset :
      {s : ℝ | z < TF039RoughHeightInverse20261016.roughHeight rho s} ∩
        Set.Ioo (0 : ℝ) 1 =
      Set.Ioo (P2Mass.heightMass rho z) 1 := by
    ext s
    constructor
    · intro hs
      have hsI : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.2.1.le, hs.2.2⟩
      exact ⟨(rrm_threshold_iff hrho hsI hz).mp hs.1, hs.2.2⟩
    · intro hs
      have hs0 : 0 < s := lt_of_le_of_lt hAz0 hs.1
      have hsI : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs0.le, hs.2⟩
      exact ⟨(rrm_threshold_iff hrho hsI hz).mpr hs.1, hs0, hs.2⟩
  rw [hset]
  simp


private theorem rrm_roughHeight_aeMeasurable {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho) :
    AEMeasurable (TF039RoughHeightInverse20261016.roughHeight rho)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hmono : MonotoneOn (TF039RoughHeightInverse20261016.roughHeight rho)
      (Set.Ioo (0 : ℝ) 1) :=
    (TF039RoughHeightInverse20261016.roughHeight_strictMonoOn hrho).monotoneOn.mono
      (fun _ hs => ⟨hs.1.le, hs.2⟩)
  exact aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hmono


private theorem rrm_one_sub_heightMass {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho)
    {z : ℝ} (hz : 0 ≤ z) :
    1 - P2Mass.heightMass rho z =
      ∫ x, max (rho x - z) 0 ∂lebesgue N := by
  have hInt : Integrable rho (lebesgue N) :=
    memLp_one_iff_integrable.mp hrho.memLp_one
  have hClip : Integrable (P2Mass.clippedDensity rho z) (lebesgue N) :=
    P2Mass.clippedDensity_integrable hInt hz
  calc
    1 - P2Mass.heightMass rho z =
        (∫ x, rho x ∂lebesgue N) -
          (∫ x, P2Mass.clippedDensity rho z x ∂lebesgue N) := by
            rw [hrho.mass]
            rfl
    _ = ∫ x, rho x - P2Mass.clippedDensity rho z x ∂lebesgue N := by
      rw [integral_sub hInt hClip]
    _ = ∫ x, max (rho x - z) 0 ∂lebesgue N := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change rho x - min (rho x) z = max (rho x - z) 0
      rcases le_total (rho x) z with hle | hge
      · rw [min_eq_left hle, sub_self, max_eq_right (sub_nonpos.mpr hle)]
      · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge)]


private theorem rrm_scalar_tail {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (max (r - z) 0)) =
      ENNReal.ofReal (r ^ 2 / 2) := by
  let F : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (max (r - z) 0)
  have htail : (∫⁻ z in Set.Ioi (0 : ℝ) \ Set.Iio r, F z) = 0 := by
    calc
      _ = ∫⁻ z in Set.Ioi (0 : ℝ) \ Set.Iio r, (0 : ℝ≥0∞) := by
        apply setLIntegral_congr_fun (by measurability)
        intro z hz
        have hzr : r ≤ z := le_of_not_gt hz.2
        change ENNReal.ofReal (max (r - z) 0) = 0
        rw [max_eq_right (sub_nonpos.mpr hzr)]
        simp
      _ = 0 := by simp
  have hloc :
      (∫⁻ z in Set.Ioi (0 : ℝ) ∩ Set.Iio r, F z) =
        ∫⁻ z in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (r - z) := by
    change (∫⁻ z in Set.Ioo (0 : ℝ) r, F z) = _
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro z hz
    change ENNReal.ofReal (max (r - z) 0) = ENNReal.ofReal (r - z)
    rw [max_eq_left (sub_nonneg.mpr hz.2.le)]
  have hsplit := lintegral_inter_add_sdiff (μ := volume) (B := Set.Iio r) F
    (Set.Ioi (0 : ℝ)) measurableSet_Iio
  have hlin :
      (∫⁻ z in Set.Ioi (0 : ℝ), F z) =
        ∫⁻ z in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (r - z) := by
    rw [← hsplit, hloc, htail, add_zero]
  have hi : IntegrableOn (fun z : ℝ => r - z) (Set.Ioo (0 : ℝ) r) :=
    ((continuous_const.sub continuous_id).continuousOn.integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) r)]
      (fun z : ℝ => r - z) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun z hz => sub_nonneg.mpr hz.2.le)
  have hreal : (∫ z in Set.Ioo (0 : ℝ) r, r - z) = r ^ 2 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr]
    change (∫ z in (0 : ℝ)..r, (fun _ : ℝ => r) z - (id : ℝ → ℝ) z) =
      r ^ 2 / 2
    rw [intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable 0 r),
      intervalIntegral.integral_const]
    simp only [id_eq]
    rw [integral_id]
    norm_num
    ring
  calc
    (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (max (r - z) 0)) =
        ∫⁻ z in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (r - z) := hlin
    _ = ENNReal.ofReal (∫ z in Set.Ioo (0 : ℝ) r, r - z) :=
      (ofReal_integral_eq_lintegral_ofReal hi hnn).symm
    _ = ENNReal.ofReal (r ^ 2 / 2) := by rw [hreal]


private theorem rrm_inverse_lintegral_eq_tail {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho) :
    (∫⁻ s in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (TF039RoughHeightInverse20261016.roughHeight rho s)) =
      ∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (1 - P2Mass.heightMass rho z) := by
  have hmeas := rrm_roughHeight_aeMeasurable hrho
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)]
      TF039RoughHeightInverse20261016.roughHeight rho :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun s hs =>
        (TF039RoughHeightInverse20261016.roughHeight_spec hrho
          ⟨hs.1.le, hs.2⟩).1)
  calc
    (∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (TF039RoughHeightInverse20261016.roughHeight rho s)) =
        ∫⁻ z in Set.Ioi (0 : ℝ),
          (volume.restrict (Set.Ioo (0 : ℝ) 1))
            {s : ℝ | z < TF039RoughHeightInverse20261016.roughHeight rho s} :=
      lintegral_eq_lintegral_meas_lt
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) hnonneg hmeas
    _ = ∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (1 - P2Mass.heightMass rho z) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro z hz
      exact rrm_threshold_measure hrho hz.le

private theorem rrm_tail_lintegral_eq_half {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho) :
    (∫⁻ z in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (1 - P2Mass.heightMass rho z)) =
        ENNReal.ofReal ((1 : ℝ) / 2) := by
  let ν : Measure (Space N) := lebesgue N
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  letI : SFinite ν := by
    dsimp [ν, lebesgue]
    infer_instance
  have hInt : Integrable rho ν := memLp_one_iff_integrable.mp hrho.memLp_one
  have hSqInt : Integrable (fun x => rho x ^ 2) ν :=
    (memLp_two_iff_integrable_sq hInt.1).mp hrho.memLp_two
  have hHalfInt : Integrable (fun x => rho x ^ 2 / 2) ν := hSqInt.div_const 2
  have hM : AEMeasurable
      (fun p : ℝ × Space N => ENNReal.ofReal (max (rho p.2 - p.1) 0))
      (μ.prod ν) := by
    have hRho : AEMeasurable (fun p : ℝ × Space N => rho p.2) (μ.prod ν) :=
      hInt.aemeasurable.comp_snd
    have hZ : AEMeasurable (fun p : ℝ × Space N => p.1) (μ.prod ν) :=
      measurable_fst.aemeasurable
    exact ((hRho.sub hZ).max measurable_const.aemeasurable).ennreal_ofReal
  have hInner (z : ℝ) (hz : 0 ≤ z) :
      ENNReal.ofReal (1 - P2Mass.heightMass rho z) =
        ∫⁻ x, ENNReal.ofReal (max (rho x - z) 0) ∂ν := by
    have hClip : Integrable (P2Mass.clippedDensity rho z) ν :=
      P2Mass.clippedDensity_integrable hInt hz
    have hTailEq :
        (fun x => rho x - P2Mass.clippedDensity rho z x) =
          (fun x => max (rho x - z) 0) := by
      funext x
      change rho x - min (rho x) z = max (rho x - z) 0
      rcases le_total (rho x) z with hle | hge
      · rw [min_eq_left hle, sub_self, max_eq_right (sub_nonpos.mpr hle)]
      · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge)]
    have hTailInt : Integrable (fun x => max (rho x - z) 0) ν := by
      rw [← hTailEq]
      exact hInt.sub hClip
    rw [rrm_one_sub_heightMass hrho hz]
    exact ofReal_integral_eq_lintegral_ofReal hTailInt
      (Eventually.of_forall fun x => le_max_right _ _)
  have hSq : (∫ x, rho x ^ 2 ∂ν) = 1 := by
    simpa only [ν, massL2, sq_abs] using hrho.square
  have hHalf : (∫ x, rho x ^ 2 / 2 ∂ν) = (1 : ℝ) / 2 := by
    rw [integral_div, hSq]
  calc
    (∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (1 - P2Mass.heightMass rho z)) =
        ∫⁻ z in Set.Ioi (0 : ℝ), ∫⁻ x,
          ENNReal.ofReal (max (rho x - z) 0) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with z hz
      exact hInner z hz.le
    _ = ∫⁻ x, ∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (max (rho x - z) 0) ∂volume ∂ν :=
      lintegral_lintegral_swap hM
    _ = ∫⁻ x, ENNReal.ofReal (rho x ^ 2 / 2) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hrho.nonnegative] with x hx
      exact rrm_scalar_tail hx
    _ = ENNReal.ofReal ((1 : ℝ) / 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hHalfInt
        (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (by norm_num))]
      rw [hHalf]

theorem roughHeight_second_moment {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho) :
    IntegrableOn (TF039RoughHeightInverse20261016.roughHeight rho)
      (Set.Ioo (0 : ℝ) 1) ∧
      (∫ s in Set.Ioo (0 : ℝ) 1,
        TF039RoughHeightInverse20261016.roughHeight rho s) =
          (1 : ℝ) / 2 := by
  have hmeas := rrm_roughHeight_aeMeasurable hrho
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)]
      TF039RoughHeightInverse20261016.roughHeight rho :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun s hs =>
        (TF039RoughHeightInverse20261016.roughHeight_spec hrho
          ⟨hs.1.le, hs.2⟩).1)
  have hLin :
      (∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (TF039RoughHeightInverse20261016.roughHeight rho s)) =
          ENNReal.ofReal ((1 : ℝ) / 2) :=
    (rrm_inverse_lintegral_eq_tail hrho).trans (rrm_tail_lintegral_eq_half hrho)
  have hfinite :
      (∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (TF039RoughHeightInverse20261016.roughHeight rho s)) ≠ ∞ := by
    rw [hLin]
    exact ENNReal.ofReal_ne_top
  have hInt : IntegrableOn (TF039RoughHeightInverse20261016.roughHeight rho)
      (Set.Ioo (0 : ℝ) 1) :=
    (lintegral_ofReal_ne_top_iff_integrable
      hmeas.aestronglyMeasurable hnonneg).mp hfinite
  refine ⟨hInt, ?_⟩
  have hRealNN : 0 ≤ (∫ s in Set.Ioo (0 : ℝ) 1,
      TF039RoughHeightInverse20261016.roughHeight rho s) :=
    integral_nonneg_of_ae hnonneg
  have hEq : ENNReal.ofReal
      (∫ s in Set.Ioo (0 : ℝ) 1,
        TF039RoughHeightInverse20261016.roughHeight rho s) =
        ENNReal.ofReal ((1 : ℝ) / 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt hnonneg, hLin]
  simpa only [ENNReal.toReal_ofReal hRealNN,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    using congrArg ENNReal.toReal hEq


/- Complete private helpers for the positive measurable, possibly unbounded
   ball-layer mass route. Append inside namespace
   TfcTf000.TF039RoughReconstruction20261016 after the two frozen definitions.
   No global IntegrableOn k or uniform lower bound is assumed. -/

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

private theorem rrg_ballLayer_row_integrable (N : ℕ) (k : ℝ → ℝ) (s : ℝ) :
    Integrable (P2Mass.ballLayer N k s) (lebesgue N) := by
  have heq : P2Mass.ballLayer N k s =
      (Metric.ball (0 : Space N) (P2Mass.ballRadius N (k s))).indicator (fun _ => k s) := by
    funext x
    simp only [P2Mass.ballLayer, indicator, Metric.mem_ball, dist_zero_right]
  rw [heq]
  exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball

private theorem rrg_ballLayer_nonnegative {N : ℕ} (k : ℝ → ℝ)
    {s : ℝ} (hs : 0 < k s) (x : Space N) :
    0 ≤ P2Mass.ballLayer N k s x := by
  unfold P2Mass.ballLayer
  split_ifs
  · exact hs.le
  · exact le_rfl

private theorem rrg_ballLayer_prod_integrable {N : ℕ} (hN : 1 ≤ N)
    {k : ℝ → ℝ} (hk : Measurable k)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s) :
    Integrable (fun z : ℝ × Space N => P2Mass.ballLayer N k z.1 z.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (lebesgue N)) := by
  let tau : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  letI : IsFiniteMeasure tau := by dsimp only [tau]; infer_instance
  have hm : AEStronglyMeasurable (fun z : ℝ × Space N => P2Mass.ballLayer N k z.1 z.2)
      (tau.prod (lebesgue N)) :=
    (P2Mass.ballLayer_measurable hk).aestronglyMeasurable
  have hmem : ∀ᵐ s ∂tau, s ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall (fun s => rrg_ballLayer_row_integrable N k s)
  · have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) tau := integrable_const _
    apply hconst.mono' hm.norm.integral_prod_right'
    filter_upwards [hmem] with s hs
    have hn : 0 ≤ ∫ x, ‖P2Mass.ballLayer N k s x‖ ∂lebesgue N :=
      integral_nonneg (fun _ => norm_nonneg _)
    rw [Real.norm_of_nonneg hn]
    calc
      (∫ x, ‖P2Mass.ballLayer N k s x‖ ∂lebesgue N) =
          ∫ x, P2Mass.ballLayer N k s x ∂lebesgue N :=
        integral_congr_ae (Filter.Eventually.of_forall fun x =>
          Real.norm_of_nonneg (rrg_ballLayer_nonnegative k (hpos s hs) x))
      _ = 1 := P2Mass.ballLayer_row_mass hN k (hpos s hs)
      _ ≤ 1 := le_rfl

private theorem rrg_layerCurve_integrable_mass_one {N : ℕ} (hN : 1 ≤ N)
    {k : ℝ → ℝ} (hk : Measurable k)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s) :
    Integrable (P2Mass.layerCurve N k) (lebesgue N) ∧
      (∫ x, P2Mass.layerCurve N k x ∂lebesgue N) = 1 := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hprod := rrg_ballLayer_prod_integrable hN hk hpos
  have hcurve : Integrable (P2Mass.layerCurve N k) (lebesgue N) := by
    exact hprod.integral_prod_right
  refine ⟨hcurve, ?_⟩
  have hswap := integral_integral_swap
    (f := fun (s : ℝ) (x : Space N) => P2Mass.ballLayer N k s x) hprod
  unfold P2Mass.layerCurve
  rw [← hswap]
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1, (1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      exact P2Mass.ballLayer_row_mass hN k (hpos s hs)
    _ = 1 := by norm_num [setIntegral_const, measureReal_def]


/- Append after general-mass-fragment-v1 in the same namespace. This is the
   exact real spatial overlap of two genuine ball layers. -/

private theorem rrg_ballLayer_overlap_ordered {N : ℕ} (hN : 1 ≤ N)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    (∫ x : Space N,
      (if ‖x‖ < P2Mass.ballRadius N a then a else 0) *
        (if ‖x‖ < P2Mass.ballRadius N b then b else 0) ∂lebesgue N) = a := by
  let S := Metric.ball (0 : Space N) (P2Mass.ballRadius N b)
  have hr : P2Mass.ballRadius N b ≤ P2Mass.ballRadius N a :=
    P2Mass.ballRadius_antitone ha hab
  have hfun : (fun x : Space N =>
      (if ‖x‖ < P2Mass.ballRadius N a then a else 0) *
        (if ‖x‖ < P2Mass.ballRadius N b then b else 0)) =
      S.indicator (fun _ => a * b) := by
    funext x
    by_cases hx : ‖x‖ < P2Mass.ballRadius N b
    · have hxa : ‖x‖ < P2Mass.ballRadius N a := hx.trans_le hr
      simp only [if_pos hx, if_pos hxa, S, indicator_of_mem
        (show x ∈ Metric.ball (0 : Space N) (P2Mass.ballRadius N b) by
          simpa only [Metric.mem_ball, dist_zero_right] using hx)]
    · simp only [if_neg hx, mul_zero, S, indicator_of_notMem
        (show x ∉ Metric.ball (0 : Space N) (P2Mass.ballRadius N b) by
          simpa only [Metric.mem_ball, dist_zero_right] using hx)]
  rw [hfun, integral_indicator_const _ measurableSet_ball, smul_eq_mul,
    P2Mass.ballRadius_ball_mass hN hb]
  field_simp [hb.ne']

private theorem rrg_ballLayer_overlap {N : ℕ} (hN : 1 ≤ N)
    (k : ℝ → ℝ) {s t : ℝ} (hs : 0 < k s) (ht : 0 < k t) :
    (∫ x : Space N, P2Mass.ballLayer N k s x * P2Mass.ballLayer N k t x
      ∂lebesgue N) = min (k s) (k t) := by
  by_cases hst : k s ≤ k t
  · rw [min_eq_left hst]
    simpa only [P2Mass.ballLayer] using
      (rrg_ballLayer_overlap_ordered hN hs ht hst)
  · have hts : k t ≤ k s := le_of_not_ge hst
    rw [min_eq_right hts]
    calc
      (∫ x : Space N, P2Mass.ballLayer N k s x * P2Mass.ballLayer N k t x
        ∂lebesgue N) =
          ∫ x : Space N, P2Mass.ballLayer N k t x * P2Mass.ballLayer N k s x
            ∂lebesgue N :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
      _ = k t := by
        simpa only [P2Mass.ballLayer] using
          (rrg_ballLayer_overlap_ordered hN ht hs hts)


/- Append after general-mass-fragment-v1.  The row can fail to be integrable
   at x = 0 when k diverges near 1, so the clipping identity is deliberately
   asserted only at spatial almost every x. -/

private theorem rrg_split_row_of_integrable {N : ℕ} {k : ℝ → ℝ}
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (x : Space N)
    (hrow : IntegrableOn (fun a => P2Mass.ballLayer N k a x) (Ioo (0 : ℝ) 1)) :
    P2Mass.layerCurve N k x =
      (∫ a in Ioo (0 : ℝ) s, P2Mass.ballLayer N k a x) +
        ∫ a in Ioo s 1, P2Mass.ballLayer N k a x := by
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
    integral_Ioc_eq_integral_Ioo, P2Mass.layerCurve] using hsplit.symm

private theorem rrg_layerCurve_min_primitive_of_integrable {N : ℕ} {k : ℝ → ℝ}
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (x : Space N)
    (hrow : IntegrableOn (fun a => P2Mass.ballLayer N k a x) (Ioo (0 : ℝ) 1))
    (hkleft : IntegrableOn k (Ioo (0 : ℝ) s)) :
    min (P2Mass.layerCurve N k x) ((∫ a in Ioo (0 : ℝ) s, k a)) =
      ∫ a in Ioo (0 : ℝ) s, P2Mass.ballLayer N k a x := by
  have hsplit := rrg_split_row_of_integrable hs x hrow
  have hsubset : Ioo (0 : ℝ) s ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨ha.1, ha.2.trans hs.2⟩
  have hrightsubset : Ioo s 1 ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨hs.1.trans ha.1, ha.2⟩
  by_cases hb : ‖x‖ < P2Mass.ballRadius N (k s)
  · have hprefix : (∫ a in Ioo (0 : ℝ) s, P2Mass.ballLayer N k a x) =
        (∫ a in Ioo (0 : ℝ) s, k a) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      have hradius := P2Mass.ballRadius_antitone (N := N) (hpos a (hsubset ha))
        (hmono (hsubset ha) hs ha.2.le)
      exact if_pos (hb.trans_le hradius)
    have hrightnn : 0 ≤ ∫ a in Ioo s 1, P2Mass.ballLayer N k a x := by
      apply integral_nonneg_of_ae
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo]
        with a ha
      unfold P2Mass.ballLayer
      split_ifs
      · exact (hpos a (hrightsubset ha)).le
      · exact le_rfl
    have hle : (∫ a in Ioo (0 : ℝ) s, k a) ≤ P2Mass.layerCurve N k x := by
      rw [hsplit, hprefix]
      linarith
    rw [min_eq_right hle, hprefix]
  · have htail : (∫ a in Ioo s 1, P2Mass.ballLayer N k a x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo]
        with a ha
      have hradius := P2Mass.ballRadius_antitone (N := N) (hpos s hs)
        (hmono hs (hrightsubset ha) ha.1.le)
      exact if_neg (fun hx => hb (hx.trans_le hradius))
    have hrowleft := hrow.mono_set hsubset
    have hle : (∫ a in Ioo (0 : ℝ) s, P2Mass.ballLayer N k a x) ≤
        (∫ a in Ioo (0 : ℝ) s, k a) := by
      apply integral_mono_ae hrowleft hkleft
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo]
        with a ha
      unfold P2Mass.ballLayer
      split_ifs
      · exact le_rfl
      · exact (hpos a (hsubset ha)).le
    rw [hsplit, htail, add_zero, min_eq_left hle]

private theorem rrg_layerCurve_min_primitive_ae {N : ℕ} (hN : 1 ≤ N)
    {k : ℝ → ℝ} (hk : Measurable k)
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hkleft : IntegrableOn k (Ioo (0 : ℝ) s)) :
    ∀ᵐ x ∂lebesgue N,
      min (P2Mass.layerCurve N k x) ((∫ a in Ioo (0 : ℝ) s, k a)) =
        ∫ a in Ioo (0 : ℝ) s, P2Mass.ballLayer N k a x := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  let tau : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  letI : IsFiniteMeasure tau := by dsimp only [tau]; infer_instance
  have hprod := rrg_ballLayer_prod_integrable hN hk hpos
  filter_upwards [hprod.prod_left_ae] with x hrow
  exact rrg_layerCurve_min_primitive_of_integrable hpos hmono hs x hrow hkleft


/- Append after rough-height-ae-fragment-v2.  This discharges the actual
   clipped-mass relation for a possibly unbounded slope, with only a local
   primitive at the tested s. -/

private theorem rrg_heightMass_layerCurve_primitive {N : ℕ} (hN : 1 ≤ N)
    {k : ℝ → ℝ} (hk : Measurable k)
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hkleft : IntegrableOn k (Ioo (0 : ℝ) s)) :
    P2Mass.heightMass (P2Mass.layerCurve N k)
      (∫ a in Ioo (0 : ℝ) s, k a) = s := by
  have hsubset : Ioo (0 : ℝ) s ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨ha.1, ha.2.trans hs.2⟩
  have hprod := (rrg_ballLayer_prod_integrable hN hk hpos).mono_measure
    (Measure.prod_mono (Measure.restrict_mono_set volume hsubset) le_rfl)
  have hswap := integral_integral_swap
    (f := fun (a : ℝ) (x : Space N) => P2Mass.ballLayer N k a x) hprod
  unfold P2Mass.heightMass P2Mass.clippedDensity
  calc
    _ = ∫ x : Space N, (∫ a in Ioo (0 : ℝ) s,
        P2Mass.ballLayer N k a x) ∂lebesgue N := by
      apply integral_congr_ae
      exact rrg_layerCurve_min_primitive_ae hN hk hpos hmono hs hkleft
    _ = ∫ a : ℝ in Ioo (0 : ℝ) s, ∫ x : Space N,
        P2Mass.ballLayer N k a x ∂lebesgue N := hswap.symm
    _ = ∫ a in Ioo (0 : ℝ) s, (1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      exact P2Mass.ballLayer_row_mass hN k (hpos a (hsubset ha))
    _ = s := by norm_num [setIntegral_const, measureReal_def, hs.1.le]


/- Append after the general mass fragment.  No boundedness or row L1
   at every x is required for these literal curve properties. -/

private theorem rrg_layerCurve_measurable {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) : Measurable (P2Mass.layerCurve N k) := by
  letI : SFinite (volume.restrict (Ioo (0 : ℝ) 1)) := inferInstance
  exact ((P2Mass.ballLayer_measurable hk).stronglyMeasurable.integral_prod_left').measurable

private theorem rrg_layerCurve_nonnegative {N : ℕ} {k : ℝ → ℝ}
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s) (x : Space N) :
    0 ≤ P2Mass.layerCurve N k x := by
  unfold P2Mass.layerCurve
  apply integral_nonneg_of_ae
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo]
    with s hs
  exact rrg_ballLayer_nonnegative k (hpos s hs) x

/- Append after the frozen roughSlope_data and roughSlope_primitive heads.
   The positivity argument handles theta = 0 and theta = 1 without a
   stronger strict coefficient hypothesis. -/

private theorem rrg_mixedSlope_data {N : ℕ} {rho0 rho1 : Profile N}
    (h0 : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho0)
    (h1 : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho1)
    {theta : ℝ} (htheta : theta ∈ Icc (0 : ℝ) 1) :
    Measurable (fun s => (1 - theta) * roughSlope rho0 s +
      theta * roughSlope rho1 s) ∧
    MonotoneOn (fun s => (1 - theta) * roughSlope rho0 s +
      theta * roughSlope rho1 s) (Ioo (0 : ℝ) 1) ∧
    ∀ s ∈ Ioo (0 : ℝ) 1,
      0 < (1 - theta) * roughSlope rho0 s + theta * roughSlope rho1 s := by
  obtain ⟨hm0, hmono0, hp0⟩ := roughSlope_data h0
  obtain ⟨hm1, hmono1, hp1⟩ := roughSlope_data h1
  have hA : 0 ≤ 1 - theta := sub_nonneg.mpr htheta.2
  have hB : 0 ≤ theta := htheta.1
  refine ⟨(measurable_const.mul hm0).add (measurable_const.mul hm1), ?_, ?_⟩
  · intro s hs t ht hst
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hmono0 hs ht hst) hA)
      (mul_le_mul_of_nonneg_left (hmono1 hs ht hst) hB)
  · intro s hs
    have hmin : 0 < min (roughSlope rho0 s) (roughSlope rho1 s) :=
      lt_min (hp0 s hs) (hp1 s hs)
    have hle : ((1 - theta) + theta) *
        min (roughSlope rho0 s) (roughSlope rho1 s) ≤
        (1 - theta) * roughSlope rho0 s + theta * roughSlope rho1 s := by
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hA)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hB)
    have hsum : (1 - theta) + theta = 1 := by ring
    rw [hsum, one_mul] at hle
    exact hmin.trans_le hle


/- Private L1-only version of the accepted inverse-height argument.  The
   public FullUnitDensity inverse API requires L2, which is exactly the
   conclusion still needed for the rough curve; these private helpers break
   that proof dependency without changing the frozen roughHeight value. -/

private theorem rrg_heightMass_strict_below_one {N : ℕ} {rho : Profile N}
    (hInt : Integrable rho (lebesgue N))
    (hmass : (∫ x, rho x ∂lebesgue N) = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (haOne : P2Mass.heightMass rho a < 1) :
    P2Mass.heightMass rho a < P2Mass.heightMass rho b := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hMono : P2Mass.heightMass rho a ≤ P2Mass.heightMass rho b :=
    (P2Mass.heightMass_monoOn hInt) ha hb hab.le
  by_contra hnot
  have hEqMass : P2Mass.heightMass rho a = P2Mass.heightMass rho b :=
    le_antisymm hMono (le_of_not_gt hnot)
  have hEqAE : P2Mass.clippedDensity rho a =ᵐ[lebesgue N]
      P2Mass.clippedDensity rho b := by
    apply (integral_eq_iff_of_ae_le
      (P2Mass.clippedDensity_integrable hInt ha)
      (P2Mass.clippedDensity_integrable hInt hb) ?_).mp
    · exact hEqMass
    · exact Eventually.of_forall fun x => min_le_min_left (rho x) hab.le
  have hLe : ∀ᵐ x ∂lebesgue N, rho x ≤ a := by
    filter_upwards [hEqAE] with x hx
    by_contra hnotLe
    have hax : a < rho x := lt_of_not_ge hnotLe
    have haxEq : min (rho x) a = a := min_eq_right hax.le
    have hStrict : a < min (rho x) b := lt_min hax hab
    exact (ne_of_lt hStrict) (haxEq.symm.trans hx)
  have hClipAE : P2Mass.clippedDensity rho a =ᵐ[lebesgue N] rho := by
    filter_upwards [hLe] with x hx
    exact min_eq_left hx
  have hOne : P2Mass.heightMass rho a = 1 := by
    calc
      P2Mass.heightMass rho a = ∫ x, rho x ∂lebesgue N :=
        integral_congr_ae hClipAE
      _ = 1 := hmass
  exact (ne_of_lt haOne) hOne

private theorem rrg_heightMass_tendsto_one_atTop {N : ℕ} {rho : Profile N}
    (hInt : Integrable rho (lebesgue N))
    (hmass : (∫ x, rho x ∂lebesgue N) = 1) :
    Tendsto (P2Mass.heightMass rho) atTop (𝓝 1) := by
  have hMeas : ∀ᶠ h : ℝ in atTop,
      AEStronglyMeasurable (P2Mass.clippedDensity rho h) (lebesgue N) :=
    Eventually.of_forall fun h => P2Mass.clippedDensity_measurable hInt.1 h
  have hBound : ∀ᶠ h : ℝ in atTop, ∀ᵐ x ∂lebesgue N,
      ‖P2Mass.clippedDensity rho h x‖ ≤ ‖rho x‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with h hh
    exact Eventually.of_forall fun x => P2Mass.norm_min_le hh
  have hPoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun h : ℝ => P2Mass.clippedDensity rho h x) atTop (𝓝 (rho x)) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (rho x)] with h hh
    exact (min_eq_left hh).symm
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (l := (atTop : Filter ℝ)) (μ := lebesgue N) (fun x => ‖rho x‖)
    hMeas hBound hInt.norm hPoint
  change Tendsto (fun h : ℝ => ∫ x, P2Mass.clippedDensity rho h x ∂lebesgue N)
    atTop (𝓝 1)
  simpa only [hmass] using hDCT

private theorem rrg_exists_unique_height {N : ℕ} {rho : Profile N}
    (hnonneg : 0 ≤ᵐ[lebesgue N] rho)
    (hInt : Integrable rho (lebesgue N))
    (hmass : (∫ x, rho x ∂lebesgue N) = 1)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∃! h : ℝ, 0 ≤ h ∧ P2Mass.heightMass rho h = s := by
  have hZero : P2Mass.heightMass rho 0 = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hnonneg] with x hx
    exact min_eq_right hx
  have hEventually : ∀ᶠ b : ℝ in atTop,
      0 ≤ b ∧ s < P2Mass.heightMass rho b := by
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      (rrg_heightMass_tendsto_one_atTop hInt hmass).eventually
        (Ioi_mem_nhds hs.2)] with b hb hbs
    exact ⟨hb, hbs⟩
  obtain ⟨b, hb, hbs⟩ := hEventually.exists
  have hCont : ContinuousOn (P2Mass.heightMass rho) (Icc 0 b) :=
    (P2Mass.heightMass_continuousOn hInt).mono (fun _ hx => hx.1)
  have hIV := intermediate_value_Icc hb hCont
  rw [hZero] at hIV
  obtain ⟨h, hh, hValue⟩ := hIV ⟨hs.1, hbs.le⟩
  refine ⟨h, ⟨hh.1, hValue⟩, ?_⟩
  intro h' hh'
  rcases lt_trichotomy h h' with hlt | heq | hgt
  · have hStrict := rrg_heightMass_strict_below_one hInt hmass hh.1 hlt
      (by rw [hValue]; exact hs.2)
    exact False.elim ((not_lt_of_ge (by rw [hValue, hh'.2])) hStrict)
  · exact heq.symm
  · have hStrict := rrg_heightMass_strict_below_one hInt hmass hh'.1 hgt
      (by rw [hh'.2]; exact hs.2)
    exact False.elim ((not_lt_of_ge (by rw [hValue, hh'.2])) hStrict)

private theorem rrg_roughHeight_spec_of_unitL1 {N : ℕ} {rho : Profile N}
    (hnonneg : 0 ≤ᵐ[lebesgue N] rho)
    (hInt : Integrable rho (lebesgue N))
    (hmass : (∫ x, rho x ∂lebesgue N) = 1)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    0 ≤ TF039RoughHeightInverse20261016.roughHeight rho s ∧
      P2Mass.heightMass rho
        (TF039RoughHeightInverse20261016.roughHeight rho s) = s := by
  obtain ⟨h, hh, _⟩ := rrg_exists_unique_height hnonneg hInt hmass hs
  have hw : ∃ h ∈ Ici (0 : ℝ), P2Mass.heightMass rho h = s :=
    ⟨h, hh.1, hh.2⟩
  exact ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩


/- Append after unit-l1-inverse-fragment-v1. -/

private theorem rrg_roughHeight_zero_of_unitL1 {N : ℕ} {rho : Profile N}
    (hnonneg : 0 ≤ᵐ[lebesgue N] rho)
    (hInt : Integrable rho (lebesgue N))
    (hmass : (∫ x, rho x ∂lebesgue N) = 1) :
    TF039RoughHeightInverse20261016.roughHeight rho 0 = 0 := by
  have hs0 : (0 : ℝ) ∈ Ico 0 1 := by norm_num
  obtain ⟨w, hw, hUnique⟩ := rrg_exists_unique_height hnonneg hInt hmass hs0
  have hZero : P2Mass.heightMass rho 0 = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hnonneg] with x hx
    exact min_eq_right hx
  exact (hUnique _ (rrg_roughHeight_spec_of_unitL1 hnonneg hInt hmass hs0)).trans
    (hUnique 0 ⟨le_rfl, hZero⟩).symm


/- Exact frozen roughCurve_height head. Append after the three scalar heads,
   rrg_mixedSlope_data, generalized AE clipping and mass helpers, and
   private unit-L1 inverse lemmas. This pays the frozen height identity before the still-unpaid L2 square head. -/

theorem roughCurve_height {N : ℕ} (hN : 1 ≤ N) {rho0 rho1 : Profile N}
    (h0 : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho0)
    (h1 : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho1)
    {theta : ℝ} (htheta : theta ∈ Icc (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    TF039RoughHeightInverse20261016.roughHeight (roughCurve rho0 rho1 theta) s =
      (1 - theta) * TF039RoughHeightInverse20261016.roughHeight rho0 s +
        theta * TF039RoughHeightInverse20261016.roughHeight rho1 s := by
  let k : ℝ → ℝ := fun a =>
    (1 - theta) * roughSlope rho0 a + theta * roughSlope rho1 a
  obtain ⟨hk, hmono, hpos⟩ := rrg_mixedSlope_data h0 h1 htheta
  have hcurveI : Integrable (roughCurve rho0 rho1 theta) (lebesgue N) :=
    (rrg_layerCurve_integrable_mass_one hN hk hpos).1
  have hcurveMass : (∫ x, roughCurve rho0 rho1 theta x ∂lebesgue N) = 1 :=
    (rrg_layerCurve_integrable_mass_one hN hk hpos).2
  have hcurveNN : 0 ≤ᵐ[lebesgue N] (roughCurve rho0 rho1 theta) :=
    Eventually.of_forall (fun x => rrg_layerCurve_nonnegative hpos x)
  by_cases hs0 : s = 0
  · subst s
    rw [rrg_roughHeight_zero_of_unitL1 hcurveNN hcurveI hcurveMass,
      TF039RoughHeightInverse20261016.roughHeight_zero h0,
      TF039RoughHeightInverse20261016.roughHeight_zero h1]
    ring
  · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have hsIoo : s ∈ Ioo (0 : ℝ) 1 := ⟨hspos, hs.2⟩
    have hInt0 : IntegrableOn (roughSlope rho0) (Ioo (0 : ℝ) s) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mp
        (roughSlope_primitive h0 hs).1
    have hInt1 : IntegrableOn (roughSlope rho1) (Ioo (0 : ℝ) s) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mp
        (roughSlope_primitive h1 hs).1
    have hIntK : IntegrableOn k (Ioo (0 : ℝ) s) :=
      (hInt0.const_mul (1 - theta)).add (hInt1.const_mul theta)
    have hp0 : (∫ a in Ioo (0 : ℝ) s, roughSlope rho0 a) =
        TF039RoughHeightInverse20261016.roughHeight rho0 s := by
      simpa only [intervalIntegral.integral_of_le hs.1,
        integral_Ioc_eq_integral_Ioo] using (roughSlope_primitive h0 hs).2
    have hp1 : (∫ a in Ioo (0 : ℝ) s, roughSlope rho1 a) =
        TF039RoughHeightInverse20261016.roughHeight rho1 s := by
      simpa only [intervalIntegral.integral_of_le hs.1,
        integral_Ioc_eq_integral_Ioo] using (roughSlope_primitive h1 hs).2
    have hPrim : (∫ a in Ioo (0 : ℝ) s, k a) =
        (1 - theta) * TF039RoughHeightInverse20261016.roughHeight rho0 s +
          theta * TF039RoughHeightInverse20261016.roughHeight rho1 s := by
      change (∫ a in Ioo (0 : ℝ) s,
        (1 - theta) * roughSlope rho0 a + theta * roughSlope rho1 a) = _
      rw [integral_add (hInt0.const_mul _) (hInt1.const_mul _),
        integral_const_mul, integral_const_mul, hp0, hp1]
    have hMass : P2Mass.heightMass (roughCurve rho0 rho1 theta)
        ((1 - theta) * TF039RoughHeightInverse20261016.roughHeight rho0 s +
          theta * TF039RoughHeightInverse20261016.roughHeight rho1 s) = s := by
      change P2Mass.heightMass (P2Mass.layerCurve N k)
        ((1 - theta) * TF039RoughHeightInverse20261016.roughHeight rho0 s +
          theta * TF039RoughHeightInverse20261016.roughHeight rho1 s) = s
      rw [← hPrim]
      exact rrg_heightMass_layerCurve_primitive hN hk hpos hmono hsIoo hIntK
    have hCandidateNonneg : 0 ≤
        (1 - theta) * TF039RoughHeightInverse20261016.roughHeight rho0 s +
          theta * TF039RoughHeightInverse20261016.roughHeight rho1 s := by
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr htheta.2)
          (TF039RoughHeightInverse20261016.roughHeight_spec h0 hs).1)
        (mul_nonneg htheta.1
          (TF039RoughHeightInverse20261016.roughHeight_spec h1 hs).1)
    obtain ⟨w, hw, hUnique⟩ :=
      rrg_exists_unique_height hcurveNN hcurveI hcurveMass hs
    exact (hUnique _
      (rrg_roughHeight_spec_of_unitL1 hcurveNN hcurveI hcurveMass hs)).trans
      (hUnique _ ⟨hCandidateNonneg, hMass⟩).symm

/- Append after unit-l1-inverse-fragment-v1. This is the extended inverse
   layer-cake area law without an L2 assumption. Adapted from the moment
   author's FullUnitDensity proof, with the actual frozen invFunOn height. -/

private theorem rrg_threshold_iff_of_unitL1 {N : ℕ} {rho : Profile N}
    (hnonneg : 0 ≤ᵐ[lebesgue N] rho)
    (hInt : Integrable rho (lebesgue N))
    (hmass : (∫ x, rho x ∂lebesgue N) = 1)
    {s z : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hz : 0 ≤ z) :
    z < TF039RoughHeightInverse20261016.roughHeight rho s ↔
      P2Mass.heightMass rho z < s := by
  obtain ⟨hh0, hhA⟩ := rrg_roughHeight_spec_of_unitL1 hnonneg hInt hmass hs
  constructor
  · intro hzh
    have hle : P2Mass.heightMass rho z ≤ s := by
      rw [← hhA]
      exact (P2Mass.heightMass_monoOn hInt) hz hh0 hzh.le
    have hzOne : P2Mass.heightMass rho z < 1 := hle.trans_lt hs.2
    have hstrict := rrg_heightMass_strict_below_one hInt hmass hz hzh hzOne
    rwa [hhA] at hstrict
  · intro hAs
    by_contra hnot
    have hhz : TF039RoughHeightInverse20261016.roughHeight rho s ≤ z :=
      le_of_not_gt hnot
    have hle := (P2Mass.heightMass_monoOn hInt) hh0 hz hhz
    rw [hhA] at hle
    exact (not_le_of_gt hAs) hle

private theorem rrg_heightMass_bounds_of_unitL1 {N : ℕ} {rho : Profile N}
    (hnonneg : 0 ≤ᵐ[lebesgue N] rho)
    (hInt : Integrable rho (lebesgue N))
    (hmass : (∫ x, rho x ∂lebesgue N) = 1)
    {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ P2Mass.heightMass rho z ∧ P2Mass.heightMass rho z ≤ 1 := by
  have hClip : Integrable (P2Mass.clippedDensity rho z) (lebesgue N) :=
    P2Mass.clippedDensity_integrable hInt hz
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hnonneg] with x hx
    exact le_min hx hz
  · rw [← hmass]
    apply integral_mono hClip hInt
    intro x
    exact min_le_left _ _

private theorem rrg_threshold_measure_of_unitL1 {N : ℕ} {rho : Profile N}
    (hnonneg : 0 ≤ᵐ[lebesgue N] rho)
    (hInt : Integrable rho (lebesgue N))
    (hmass : (∫ x, rho x ∂lebesgue N) = 1)
    {z : ℝ} (hz : 0 ≤ z) :
    (volume.restrict (Ioo (0 : ℝ) 1))
      {s : ℝ | z < TF039RoughHeightInverse20261016.roughHeight rho s} =
      ENNReal.ofReal (1 - P2Mass.heightMass rho z) := by
  have hAz0 := (rrg_heightMass_bounds_of_unitL1 hnonneg hInt hmass hz).1
  rw [Measure.restrict_apply' measurableSet_Ioo]
  have hset :
      {s : ℝ | z < TF039RoughHeightInverse20261016.roughHeight rho s} ∩
        Ioo (0 : ℝ) 1 =
      Ioo (P2Mass.heightMass rho z) 1 := by
    ext s
    constructor
    · intro hs
      have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨hs.2.1.le, hs.2.2⟩
      exact ⟨(rrg_threshold_iff_of_unitL1 hnonneg hInt hmass hsI hz).mp hs.1,
        hs.2.2⟩
    · intro hs
      have hs0 : 0 < s := lt_of_le_of_lt hAz0 hs.1
      have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨hs0.le, hs.2⟩
      exact ⟨(rrg_threshold_iff_of_unitL1 hnonneg hInt hmass hsI hz).mpr hs.1,
        hs0, hs.2⟩
  rw [hset]
  simp

private theorem rrg_roughHeight_strictMonoOn_of_unitL1 {N : ℕ} {rho : Profile N}
    (hnonneg : 0 ≤ᵐ[lebesgue N] rho)
    (hInt : Integrable rho (lebesgue N))
    (hmass : (∫ x, rho x ∂lebesgue N) = 1) :
    StrictMonoOn (TF039RoughHeightInverse20261016.roughHeight rho) (Ico 0 1) := by
  intro s hs t ht hst
  obtain ⟨hsNonneg, hsValue⟩ := rrg_roughHeight_spec_of_unitL1 hnonneg hInt hmass hs
  obtain ⟨htNonneg, htValue⟩ := rrg_roughHeight_spec_of_unitL1 hnonneg hInt hmass ht
  by_contra hnot
  have hrev : TF039RoughHeightInverse20261016.roughHeight rho t ≤
      TF039RoughHeightInverse20261016.roughHeight rho s := le_of_not_gt hnot
  have hle := (P2Mass.heightMass_monoOn hInt) htNonneg hsNonneg hrev
  rw [htValue, hsValue] at hle
  exact (not_le_of_gt hst) hle

private theorem rrg_roughHeight_aeMeasurable_of_unitL1 {N : ℕ} {rho : Profile N}
    (hnonneg : 0 ≤ᵐ[lebesgue N] rho)
    (hInt : Integrable rho (lebesgue N))
    (hmass : (∫ x, rho x ∂lebesgue N) = 1) :
    AEMeasurable (TF039RoughHeightInverse20261016.roughHeight rho)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hmono : MonotoneOn (TF039RoughHeightInverse20261016.roughHeight rho)
      (Ioo (0 : ℝ) 1) :=
    (rrg_roughHeight_strictMonoOn_of_unitL1 hnonneg hInt hmass).monotoneOn.mono
      (fun _ hs => ⟨hs.1.le, hs.2⟩)
  exact aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hmono

private theorem rrg_inverse_lintegral_eq_tail_of_unitL1 {N : ℕ} {rho : Profile N}
    (hnonneg : 0 ≤ᵐ[lebesgue N] rho)
    (hInt : Integrable rho (lebesgue N))
    (hmass : (∫ x, rho x ∂lebesgue N) = 1) :
    (∫⁻ s in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (TF039RoughHeightInverse20261016.roughHeight rho s)) =
      ∫⁻ z in Ioi (0 : ℝ),
        ENNReal.ofReal (1 - P2Mass.heightMass rho z) := by
  have hmeas := rrg_roughHeight_aeMeasurable_of_unitL1 hnonneg hInt hmass
  have hnonnegHeight : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)]
      TF039RoughHeightInverse20261016.roughHeight rho :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun s hs =>
        (rrg_roughHeight_spec_of_unitL1 hnonneg hInt hmass
          ⟨hs.1.le, hs.2⟩).1)
  calc
    (∫⁻ s in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (TF039RoughHeightInverse20261016.roughHeight rho s)) =
        ∫⁻ z in Ioi (0 : ℝ),
          (volume.restrict (Ioo (0 : ℝ) 1))
            {s : ℝ | z < TF039RoughHeightInverse20261016.roughHeight rho s} :=
      lintegral_eq_lintegral_meas_lt
        (volume.restrict (Ioo (0 : ℝ) 1)) hnonnegHeight hmeas
    _ = ∫⁻ z in Ioi (0 : ℝ),
        ENNReal.ofReal (1 - P2Mass.heightMass rho z) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro z hz
      exact rrg_threshold_measure_of_unitL1 hnonneg hInt hmass hz.le


/- Append after the moment author's `rrm_scalar_tail` and our private unit-L1
   inverse bridge.  This is an extended (ENNReal) square identity and does
   not assume the curve has L2.  It is not yet the inverse-area identity. -/

private theorem rrg_one_sub_heightMass_of_unitL1 {N : ℕ} {rho : Profile N}
    (hInt : Integrable rho (lebesgue N))
    (hmass : (∫ x, rho x ∂lebesgue N) = 1)
    {z : ℝ} (hz : 0 ≤ z) :
    1 - P2Mass.heightMass rho z =
      ∫ x, max (rho x - z) 0 ∂lebesgue N := by
  have hClip : Integrable (P2Mass.clippedDensity rho z) (lebesgue N) :=
    P2Mass.clippedDensity_integrable hInt hz
  calc
    1 - P2Mass.heightMass rho z =
        (∫ x, rho x ∂lebesgue N) -
          (∫ x, P2Mass.clippedDensity rho z x ∂lebesgue N) := by
            rw [hmass]
            rfl
    _ = ∫ x, rho x - P2Mass.clippedDensity rho z x ∂lebesgue N := by
      rw [integral_sub hInt hClip]
    _ = ∫ x, max (rho x - z) 0 ∂lebesgue N := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change rho x - min (rho x) z = max (rho x - z) 0
      rcases le_total (rho x) z with hle | hge
      · rw [min_eq_left hle, sub_self, max_eq_right (sub_nonpos.mpr hle)]
      · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge)]

private theorem rrg_tail_lintegral_eq_square_of_unitL1 {N : ℕ} {rho : Profile N}
    (hnonneg : 0 ≤ᵐ[lebesgue N] rho)
    (hInt : Integrable rho (lebesgue N))
    (hmass : (∫ x, rho x ∂lebesgue N) = 1) :
    (∫⁻ z in Ioi (0 : ℝ),
      ENNReal.ofReal (1 - P2Mass.heightMass rho z)) =
      ∫⁻ x, ENNReal.ofReal (rho x ^ 2 / 2) ∂lebesgue N := by
  let ν : Measure (Space N) := lebesgue N
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  letI : SFinite ν := by dsimp only [ν]; unfold lebesgue; infer_instance
  have hM : AEMeasurable
      (fun p : ℝ × Space N => ENNReal.ofReal (max (rho p.2 - p.1) 0))
      (μ.prod ν) := by
    have hRho : AEMeasurable (fun p : ℝ × Space N => rho p.2) (μ.prod ν) :=
      hInt.aemeasurable.comp_snd
    have hZ : AEMeasurable (fun p : ℝ × Space N => p.1) (μ.prod ν) :=
      measurable_fst.aemeasurable
    exact ((hRho.sub hZ).max measurable_const.aemeasurable).ennreal_ofReal
  have hInner (z : ℝ) (hz : 0 ≤ z) :
      ENNReal.ofReal (1 - P2Mass.heightMass rho z) =
        ∫⁻ x, ENNReal.ofReal (max (rho x - z) 0) ∂ν := by
    have hClip : Integrable (P2Mass.clippedDensity rho z) ν :=
      P2Mass.clippedDensity_integrable hInt hz
    have hTailEq :
        (fun x => rho x - P2Mass.clippedDensity rho z x) =
          (fun x => max (rho x - z) 0) := by
      funext x
      change rho x - min (rho x) z = max (rho x - z) 0
      rcases le_total (rho x) z with hle | hge
      · rw [min_eq_left hle, sub_self, max_eq_right (sub_nonpos.mpr hle)]
      · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge)]
    have hTailInt : Integrable (fun x => max (rho x - z) 0) ν := by
      rw [← hTailEq]
      exact hInt.sub hClip
    rw [rrg_one_sub_heightMass_of_unitL1 hInt hmass hz]
    exact ofReal_integral_eq_lintegral_ofReal hTailInt
      (Eventually.of_forall fun x => le_max_right _ _)
  calc
    (∫⁻ z in Ioi (0 : ℝ),
        ENNReal.ofReal (1 - P2Mass.heightMass rho z)) =
        ∫⁻ z in Ioi (0 : ℝ), ∫⁻ x,
          ENNReal.ofReal (max (rho x - z) 0) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with z hz
      exact hInner z hz.le
    _ = ∫⁻ x, ∫⁻ z in Ioi (0 : ℝ),
        ENNReal.ofReal (max (rho x - z) 0) ∂volume ∂ν :=
      lintegral_lintegral_swap hM
    _ = ∫⁻ x, ENNReal.ofReal (rho x ^ 2 / 2) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hnonneg] with x hx
      exact rrm_scalar_tail hx


/- Append after the private L1 inverse-area and tail-square lemmas. The
   half-area premise is a real intermediate identity, discharged for the
   frozen mixed curve from roughCurve_height and both original moments. -/

private theorem rrg_fullUnitDensity_of_inverse_half_area {N : ℕ}
    (rho : Profile N) (hmeas : Measurable rho) (hnonneg : ∀ x, 0 ≤ rho x)
    (hInt : Integrable rho (lebesgue N))
    (hmass : (∫ x, rho x ∂lebesgue N) = 1)
    (hAreaInt : IntegrableOn
      (TF039RoughHeightInverse20261016.roughHeight rho) (Ioo (0 : ℝ) 1))
    (hArea : (∫ s in Ioo (0 : ℝ) 1,
      TF039RoughHeightInverse20261016.roughHeight rho s) = (1 : ℝ) / 2) :
    CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho := by
  have hnnAE : 0 ≤ᵐ[lebesgue N] rho := Eventually.of_forall hnonneg
  have hHeightNN : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)]
      TF039RoughHeightInverse20261016.roughHeight rho :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun s hs =>
        (rrg_roughHeight_spec_of_unitL1 hnnAE hInt hmass
          ⟨hs.1.le, hs.2⟩).1)
  have hHeightLIntegral :
      (∫⁻ s in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (TF039RoughHeightInverse20261016.roughHeight rho s)) =
        ENNReal.ofReal ((1 : ℝ) / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hAreaInt hHeightNN, hArea]
  have hSqLIntegral :
      (∫⁻ x, ENNReal.ofReal (rho x ^ 2 / 2) ∂lebesgue N) =
        ENNReal.ofReal ((1 : ℝ) / 2) := by
    rw [← rrg_tail_lintegral_eq_square_of_unitL1 hnnAE hInt hmass,
      ← rrg_inverse_lintegral_eq_tail_of_unitL1 hnnAE hInt hmass]
    exact hHeightLIntegral
  have hSqMeas : AEStronglyMeasurable (fun x => rho x ^ 2 / 2)
      (lebesgue N) := by
    exact ((hmeas.pow_const (2 : ℕ)).div_const 2).aestronglyMeasurable
  have hSqNN : 0 ≤ᵐ[lebesgue N] (fun x => rho x ^ 2 / 2) :=
    Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (by norm_num)
  have hSqIntHalf : Integrable (fun x => rho x ^ 2 / 2) (lebesgue N) :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hSqMeas hSqNN).mp
      (by rw [hSqLIntegral]; simp)
  have hSqRealHalf : (∫ x, rho x ^ 2 / 2 ∂lebesgue N) = (1 : ℝ) / 2 := by
    have h := ofReal_integral_eq_lintegral_ofReal hSqIntHalf hSqNN
    rw [hSqLIntegral] at h
    have hIPos : 0 ≤ ∫ x, rho x ^ 2 / 2 ∂lebesgue N :=
      integral_nonneg_of_ae hSqNN
    have ht := congrArg ENNReal.toReal h
    simpa only [ENNReal.toReal_ofReal hIPos,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using ht
  have hSqReal : (∫ x, rho x ^ 2 ∂lebesgue N) = 1 := by
    calc
      (∫ x, rho x ^ 2 ∂lebesgue N) =
          ∫ x, (2 : ℝ) * (rho x ^ 2 / 2) ∂lebesgue N := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => by ring)
      _ = 2 * (∫ x, rho x ^ 2 / 2 ∂lebesgue N) := integral_const_mul _ _
      _ = 1 := by rw [hSqRealHalf]; ring
  exact CriticalAlphaZeroFullM1FinitePart20261013.fullUnitDensity_of_measurable_unit_moments
    hmeas hnonneg hmass hSqReal


/- Append after the actual frozen roughCurve_height head and the third
   author's roughHeight_second_moment head. -/

private theorem rrg_roughCurve_half_area {N : ℕ} (hN : 1 ≤ N)
    {rho0 rho1 : Profile N}
    (h0 : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho0)
    (h1 : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho1)
    {theta : ℝ} (htheta : theta ∈ Icc (0 : ℝ) 1) :
    IntegrableOn
      (TF039RoughHeightInverse20261016.roughHeight
        (roughCurve rho0 rho1 theta)) (Ioo (0 : ℝ) 1) ∧
      (∫ s in Ioo (0 : ℝ) 1,
        TF039RoughHeightInverse20261016.roughHeight
          (roughCurve rho0 rho1 theta) s) = (1 : ℝ) / 2 := by
  have hInt0 := (roughHeight_second_moment h0).1
  have hInt1 := (roughHeight_second_moment h1).1
  have hEq : TF039RoughHeightInverse20261016.roughHeight
        (roughCurve rho0 rho1 theta) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (fun s => (1 - theta) * TF039RoughHeightInverse20261016.roughHeight rho0 s +
        theta * TF039RoughHeightInverse20261016.roughHeight rho1 s) := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo]
      with s hs
    exact roughCurve_height hN h0 h1 htheta ⟨hs.1.le, hs.2⟩
  have hInt : IntegrableOn
      (TF039RoughHeightInverse20261016.roughHeight
        (roughCurve rho0 rho1 theta)) (Ioo (0 : ℝ) 1) :=
    ((hInt0.const_mul _).add (hInt1.const_mul _)).congr hEq.symm
  refine ⟨hInt, ?_⟩
  calc
    (∫ s in Ioo (0 : ℝ) 1,
        TF039RoughHeightInverse20261016.roughHeight
          (roughCurve rho0 rho1 theta) s) =
        ∫ s in Ioo (0 : ℝ) 1,
          (1 - theta) * TF039RoughHeightInverse20261016.roughHeight rho0 s +
            theta * TF039RoughHeightInverse20261016.roughHeight rho1 s :=
      integral_congr_ae hEq
    _ = (1 - theta) *
          (∫ s in Ioo (0 : ℝ) 1,
            TF039RoughHeightInverse20261016.roughHeight rho0 s) +
        theta *
          (∫ s in Ioo (0 : ℝ) 1,
            TF039RoughHeightInverse20261016.roughHeight rho1 s) := by
      rw [integral_add (hInt0.const_mul _) (hInt1.const_mul _),
        integral_const_mul, integral_const_mul]
    _ = (1 : ℝ) / 2 := by
      rw [(roughHeight_second_moment h0).2, (roughHeight_second_moment h1).2]
      ring


/- Append after corrected general mass and mixed-slope helpers. This pays
   positive-radius row integrability from the inverse ball volume, so the
   zero-origin Bochner value never enters the CenteredRadial witness. -/

private theorem rrg_ball_real_mass {N : ℕ} {r : ℝ} (hr : 0 < r) :
    (lebesgue N).real (Metric.ball (0 : Space N) r) =
      r ^ N * P2Mass.unitBallMass N := by
  have hv := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hr
  change (lebesgue N (Metric.ball 0 r)).toReal =
    r ^ N * (lebesgue N (Metric.ball 0 1)).toReal
  simpa only [finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)] using congrArg ENNReal.toReal hv

private theorem rrg_ballLayer_radial_bound {N : ℕ} (hN : 1 ≤ N)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hinside : r < P2Mass.ballRadius N a) :
    a ≤ (r ^ N * P2Mass.unitBallMass N)⁻¹ := by
  have hsubset : Metric.ball (0 : Space N) r ⊆
      Metric.ball (0 : Space N) (P2Mass.ballRadius N a) :=
    Metric.ball_subset_ball hinside.le
  have hvolLE : (lebesgue N).real (Metric.ball (0 : Space N) r) ≤
      (lebesgue N).real
        (Metric.ball (0 : Space N) (P2Mass.ballRadius N a)) :=
    measureReal_mono hsubset measure_ball_lt_top.ne
  rw [rrg_ball_real_mass hr, P2Mass.ballRadius_ball_mass hN ha] at hvolLE
  have hvpos : 0 < r ^ N * P2Mass.unitBallMass N :=
    mul_pos (pow_pos hr _) (P2Mass.unitBallMass_pos N)
  have hmul := mul_le_mul_of_nonneg_right hvolLE ha.le
  rw [inv_mul_cancel₀ ha.ne'] at hmul
  rw [inv_eq_one_div]
  apply (le_div_iff₀ hvpos).mpr
  change a * (r ^ N * P2Mass.unitBallMass N) ≤ 1
  nlinarith only [hmul]

private theorem rrg_radial_row_integrable {N : ℕ} (hN : 1 ≤ N)
    {k : ℝ → ℝ} (hk : Measurable k)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s =>
      if r < P2Mass.ballRadius N (k s) then k s else 0) (Ioo (0 : ℝ) 1) := by
  let C : ℝ := (r ^ N * P2Mass.unitBallMass N)⁻¹
  have hCnonneg : 0 ≤ C := by
    dsimp only [C]
    exact inv_nonneg.mpr
      (mul_nonneg (pow_nonneg hr.le _) (P2Mass.unitBallMass_pos N).le)
  have hm : Measurable (fun s =>
      if r < P2Mass.ballRadius N (k s) then k s else 0) := by
    have hradius : Measurable (fun s => P2Mass.ballRadius N (k s)) := by
      unfold P2Mass.ballRadius
      fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const hradius) hk measurable_const
  have hConst : Integrable (fun _ : ℝ => C)
      (volume.restrict (Ioo (0 : ℝ) 1)) := integrable_const _
  apply hConst.mono' hm.aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo]
    with s hs
  change ‖(if r < P2Mass.ballRadius N (k s) then k s else 0)‖ ≤ C
  split_ifs with hinside
  · rw [Real.norm_eq_abs, abs_of_pos (hpos s hs)]
    exact rrg_ballLayer_radial_bound hN hr (hpos s hs) hinside
  · simpa only [norm_zero] using hCnonneg

private theorem rrg_layerCurve_centeredRadial {N : ℕ} (hN : 1 ≤ N)
    {k : ℝ → ℝ} (hk : Measurable k)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s) :
    CriticalProfile.CenteredRadial (P2Mass.layerCurve N k) := by
  let U : ℝ → ℝ := fun r => ∫ s in Ioo (0 : ℝ) 1,
    if r < P2Mass.ballRadius N (k s) then k s else 0
  have hUmono : AntitoneOn U (Ioi (0 : ℝ)) := by
    intro r hr t ht hrt
    have hIr := rrg_radial_row_integrable hN hk hpos hr
    have hIt := rrg_radial_row_integrable hN hk hpos ht
    dsimp only [U]
    apply integral_mono_ae hIt hIr
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo]
      with s hs
    by_cases hbt : t < P2Mass.ballRadius N (k s)
    · have hbr : r < P2Mass.ballRadius N (k s) := hrt.trans_lt hbt
      simp only [if_pos hbt, if_pos hbr, le_refl]
    · simp only [if_neg hbt]
      split_ifs
      · exact (hpos s hs).le
      · exact le_rfl
  have hUnonneg : ∀ r : ℝ, 0 < r → 0 ≤ U r := by
    intro r hr
    dsimp only [U]
    apply integral_nonneg_of_ae
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo]
      with s hs
    split_ifs
    · exact (hpos s hs).le
    · exact le_rfl
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  refine ⟨U, hUmono, hUnonneg, ?_⟩
  filter_upwards [hne] with x hx
  simp only [OriginalRearrangement.radialRepresentative, if_neg hx]
  rfl


/- Exact frozen head. Insert AFTER roughCurve_height and
   rrg_roughCurve_half_area: the height proof is L1-only, so this ordering
   avoids circularly assuming the required L2 conclusion. -/

theorem roughCurve_fullM1 {N : ℕ} (hN : 1 ≤ N) {rho0 rho1 : Profile N}
    (h0 : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho0)
    (h1 : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho1)
    {theta : ℝ} (htheta : theta ∈ Icc (0 : ℝ) 1) :
    CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity
      (roughCurve rho0 rho1 theta) ∧
      CriticalProfile.CenteredRadial (roughCurve rho0 rho1 theta) := by
  let k : ℝ → ℝ := fun s =>
    (1 - theta) * roughSlope rho0 s + theta * roughSlope rho1 s
  obtain ⟨hk, _, hpos⟩ := rrg_mixedSlope_data h0 h1 htheta
  obtain ⟨hInt, hMass⟩ := rrg_layerCurve_integrable_mass_one hN hk hpos
  have hArea := rrg_roughCurve_half_area hN h0 h1 htheta
  have hFull : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity
      (roughCurve rho0 rho1 theta) :=
    rrg_fullUnitDensity_of_inverse_half_area
      (roughCurve rho0 rho1 theta)
      (rrg_layerCurve_measurable hk)
      (rrg_layerCurve_nonnegative hpos)
      hInt hMass hArea.1 hArea.2
  have hRad : CriticalProfile.CenteredRadial (roughCurve rho0 rho1 theta) :=
    rrg_layerCurve_centeredRadial hN hk hpos
  exact ⟨hFull, hRad⟩

/- Append inside TfcTf000.TF039RoughReconstruction20261016 after all six frozen
   provider heads and the three private endpoint bridges. -/

theorem roughCurve_endpoints {N : ℕ} (hN : 1 ≤ N) {rho0 rho1 : Profile N}
    (h0 : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho0)
    (h1 : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho1)
    (hc0 : CriticalProfile.CenteredRadial rho0)
    (hc1 : CriticalProfile.CenteredRadial rho1) :
    roughCurve rho0 rho1 0 =ᵐ[lebesgue N] rho0 ∧
      roughCurve rho0 rho1 1 =ᵐ[lebesgue N] rho1 := by
  have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hcCurve0 := roughCurve_fullM1 hN h0 h1 ht0
  have hcCurve1 := roughCurve_fullM1 hN h0 h1 ht1
  have hHeight0 : ∀ s ∈ Ico (0 : ℝ) 1,
      TF039RoughHeightInverse20261016.roughHeight (roughCurve rho0 rho1 0) s =
        TF039RoughHeightInverse20261016.roughHeight rho0 s := by
    intro s hs
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using
      (roughCurve_height hN h0 h1 ht0 hs)
  have hHeight1 : ∀ s ∈ Ico (0 : ℝ) 1,
      TF039RoughHeightInverse20261016.roughHeight (roughCurve rho0 rho1 1) s =
        TF039RoughHeightInverse20261016.roughHeight rho1 s := by
    intro s hs
    simpa only [sub_self, zero_mul, one_mul, zero_add] using
      (roughCurve_height hN h0 h1 ht1 hs)
  have hMass0 : ∀ z : ℝ, 0 ≤ z →
      P2Mass.heightMass (roughCurve rho0 rho1 0) z = P2Mass.heightMass rho0 z :=
    fun z hz => rrp_heightMass_eq_of_roughHeight_eq hcCurve0.1 h0 hHeight0 hz
  have hMass1 : ∀ z : ℝ, 0 ≤ z →
      P2Mass.heightMass (roughCurve rho0 rho1 1) z = P2Mass.heightMass rho1 z :=
    fun z hz => rrp_heightMass_eq_of_roughHeight_eq hcCurve1.1 h1 hHeight1 hz
  have hLevels0 : ∀ t : ℝ, 0 < t →
      lebesgue N {x | t < roughCurve rho0 rho1 0 x} =
        lebesgue N {x | t < rho0 x} :=
    rrp_superlevels_eq_of_heightMass_eq hcCurve0.1 h0 hMass0
  have hLevels1 : ∀ t : ℝ, 0 < t →
      lebesgue N {x | t < roughCurve rho0 rho1 1 x} =
        lebesgue N {x | t < rho1 x} :=
    rrp_superlevels_eq_of_heightMass_eq hcCurve1.1 h1 hMass1
  exact ⟨rrp_centeredRadial_ae_eq_of_superlevels hN hcCurve0.1 h0
      hcCurve0.2 hc0 hLevels0,
    rrp_centeredRadial_ae_eq_of_superlevels hN hcCurve1.1 h1
      hcCurve1.2 hc1 hLevels1⟩


end TfcTf000.TF039RoughReconstruction20261016
