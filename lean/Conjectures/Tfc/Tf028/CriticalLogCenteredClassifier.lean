import Conjectures.Tfc.Tf028.CriticalLogAngularConvex
import Conjectures.Tfc.Tf028.CriticalLogIntervalTransport
import Conjectures.Tfc.Tf028.CriticalLogMaximizer
import Conjectures.Tfc.Tf028.CriticalLogSpatialVariation
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace TfcTf000.CriticalLog
open NewtonRepresentation NewtonAngular



private def logRadialDensity (N : ℕ) (U : ℝ → ℝ) : Profile N :=
  fun x => U ‖x‖

private def logRadialWeight (N : ℕ) (R : ℝ) (U : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) R)).withDensity
    (fun r => ENNReal.ofReal
      (AlphaZero.sphereCoefficient N * r ^ (N - 1) * U r))

private def logRadialSpaceTransport (N : ℕ) (a0 : ℝ)
    (tau : ℝ → ℝ) : Space N → Space N :=
  fun x => radialTransportRatio a0 tau ‖x‖ • x

private def logTransportRemainder (beta : ℝ) (phi : ℝ → ℝ)
    (r : ℝ) : ℝ :=
  phi r ^ (1 - beta) - 1 + (beta - 1) * Real.log (phi r)

private def logLineTransport (R1 R2 aR : ℝ) (tau : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  if |t| ≤ R1 then
    if 0 ≤ t then tau t else -tau (-t)
  else
    if 0 ≤ t then R2 + aR * (t - R1)
    else -(R2 + aR * (-t - R1))

private def logClosedTransportData (N : ℕ) (R1 R2 a0 aR : ℝ)
    (U1 U2 : ℝ → ℝ) : Prop :=
  let tau := radialMassTransport N R2 U1 U2
  let Q := radialTransportRatio a0 tau
  let D := radialTransportSlope R1 a0 aR tau
  let phi := radialTransportJacobian N R1 a0 aR tau
  let xi := radialLogDivergencePrimitive N phi
  0 < R1 ∧ 0 < R2 ∧ 0 < a0 ∧ 0 < aR ∧
  ContinuousOn U1 (Icc (0 : ℝ) R1) ∧
  ContinuousOn U2 (Icc (0 : ℝ) R2) ∧
  (∀ r ∈ Ico (0 : ℝ) R1, 0 < U1 r) ∧
  (∀ r ∈ Ico (0 : ℝ) R2, 0 < U2 r) ∧
  (∀ r : ℝ, R1 ≤ r → U1 r = 0) ∧
  (∀ r : ℝ, R2 ≤ r → U2 r = 0) ∧
  radialMass N U1 R1 = 1 ∧ radialMass N U2 R2 = 1 ∧
  tau 0 = 0 ∧ tau R1 = R2 ∧
  ContinuousOn tau (Icc (0 : ℝ) R1) ∧
  StrictMonoOn tau (Icc (0 : ℝ) R1) ∧
  BijOn tau (Icc (0 : ℝ) R1) (Icc (0 : ℝ) R2) ∧
  ContinuousOn Q (Icc (0 : ℝ) R1) ∧
  ContinuousOn D (Icc (0 : ℝ) R1) ∧
  ContinuousOn phi (Icc (0 : ℝ) R1) ∧
  (∀ r ∈ Icc (0 : ℝ) R1,
    HasDerivWithinAt tau (D r) (Icc (0 : ℝ) R1) r) ∧
  (∀ r ∈ Icc (0 : ℝ) R1, 0 < Q r ∧ 0 < D r ∧ 0 < phi r) ∧
  (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ r ∈ Icc (0 : ℝ) R1,
    lo ≤ Q r ∧ Q r ≤ hi ∧ lo ≤ D r ∧ D r ≤ hi ∧
    lo ≤ phi r ∧ phi r ≤ hi) ∧
  (∀ r ∈ Icc (0 : ℝ) R1, U2 (tau r) * phi r = U1 r) ∧
  (∀ r ∈ Icc (0 : ℝ) R1,
    (tau r) ^ N = (N : ℝ) *
      ∫ s : ℝ in (0 : ℝ)..r, phi s * s ^ (N - 1)) ∧
  xi 0 = 0 ∧ ContinuousOn xi (Icc (0 : ℝ) R1) ∧
  (∀ r ∈ Ioc (0 : ℝ) R1, xi r / r ≤ Real.log (tau r / r))

private theorem log_original_pair_closed_data
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta)
    {rho1 rho2 : Profile N}
    (hmax1 : IsGlobalMaximizer N beta rho1) (hrad1 : CenteredRadial rho1)
    (hmax2 : IsGlobalMaximizer N beta rho2) (hrad2 : CenteredRadial rho2) :
    let eta1 := logContinuousRepresentative N beta rho1
    let eta2 := logContinuousRepresentative N beta rho2
    ∃ R1 R2 a0 aR : ℝ, ∃ U1 U2 : ℝ → ℝ,
      eta1 = logRadialDensity N U1 ∧
      eta2 = logRadialDensity N U2 ∧
      IsGlobalMaximizer N beta eta1 ∧ IsGlobalMaximizer N beta eta2 ∧
      logClosedTransportData N R1 R2 a0 aR U1 U2 := by
  have hc1 := hmax1.logContinuousRepresentative_data hN hb
  have hc2 := hmax2.logContinuousRepresentative_data hN hb
  have hg := hmax1.logRadialTransport_geometry hN hb hrad1 hmax2 hrad2
  rcases hg with ⟨R1, hR1, R2, hR2, U1, U2, a0, aR, ha0, haR,
    hrep1, hrep2, hU1, hU2, hp1, hp2, hz1, hz2, hm1, hm2,
    ht0, htR, ht, htm, htb, hQ, hD, hphi, hjet, hpos, hbound,
    hrel, hmass, hxi0, hxi, hjensen⟩
  refine ⟨R1, R2, a0, aR, U1, U2, funext hrep1, funext hrep2,
    hc1.2.1, hc2.2.1, ?_⟩
  exact ⟨hR1, hR2, ha0, haR, hU1, hU2, hp1, hp2, hz1, hz2,
    hm1, hm2, ht0, htR, ht, htm, htb, hQ, hD, hphi, hjet,
    hpos, hbound, hrel, hmass, hxi0, hxi, hjensen⟩

private theorem log_radial_profile_data
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta)
    {R : ℝ} (hR : 0 < R) {U : ℝ → ℝ}
    (hc : ContinuousOn U (Icc (0 : ℝ) R))
    (hp : ∀ r ∈ Ico (0 : ℝ) R, 0 < U r)
    (hz : ∀ r : ℝ, R ≤ r → U r = 0)
    (hm : radialMass N U R = 1) :
    let f := logRadialDensity N U
    NonnegativeAE f ∧ MemLp f 1 (lebesgue N) ∧
    MemLp f (ENNReal.ofReal beta) (lebesgue N) ∧
    (∫ x, f x ∂lebesgue N) = 1 ∧ FiniteFarEnergy f ∧
    Continuous f ∧ HasCompactSupport f := by
  letI : Fact (0 < N) := ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  letI : SigmaFinite (lebesgue N) := by
    change SigmaFinite (volume : Measure (Space N))
    infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by
    change (volume : Measure (Space N)).IsAddHaarMeasure
    infer_instance
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by
    change IsFiniteMeasureOnCompacts (volume : Measure (Space N))
    infer_instance
  let f : Profile N := logRadialDensity N U
  have hnn : ∀ x : Space N, 0 ≤ f x := by
    intro x
    by_cases hx : ‖x‖ < R
    · exact (hp ‖x‖ ⟨norm_nonneg x, hx⟩).le
    · change 0 ≤ U ‖x‖
      rw [hz ‖x‖ (le_of_not_gt hx)]
  have hclip : f = fun x : Space N => U (min ‖x‖ R) := by
    funext x
    by_cases hx : ‖x‖ ≤ R
    · simp only [f, logRadialDensity, min_eq_left hx]
    · have hxr : R ≤ ‖x‖ := (lt_of_not_ge hx).le
      simp only [f, logRadialDensity, min_eq_right hxr,
        hz ‖x‖ hxr, hz R le_rfl]
  have hcont : Continuous f := by
    rw [hclip]
    exact hc.comp_continuous (continuous_norm.min continuous_const) (fun x =>
      ⟨le_min (norm_nonneg x) hR.le, min_le_right _ _⟩)
  have hsupp : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space N) R) ?_
    intro x hx
    have hxr : R < ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    exact hz ‖x‖ hxr.le
  have h1 : MemLp f 1 (lebesgue N) :=
    hcont.memLp_of_hasCompactSupport hsupp
  have hbLp : MemLp f (ENNReal.ofReal beta) (lebesgue N) :=
    hcont.memLp_of_hasCompactSupport hsupp
  have hmass : (∫ x, f x ∂lebesgue N) = 1 := by
    have hpolar := integral_eq_polar hN (memLp_one_iff_integrable.mp h1)
    have hrow : ∀ s ∈ Ioi (0 : ℝ),
        (∫ theta : UnitSphere N, f (s • theta.1) ∂angularMeasure N) =
          AlphaZero.sphereCoefficient N * U s := by
      intro s hs
      calc
        (∫ theta : UnitSphere N, f (s • theta.1) ∂angularMeasure N) =
            ∫ _theta : UnitSphere N, U s ∂angularMeasure N := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun theta => congrArg U
            (norm_positive_smul_sphere theta hs))
        _ = AlphaZero.sphereCoefficient N * U s := by
          rw [integral_const, smul_eq_mul, AlphaZero.angularMeasure_mass_allN hN]
    have hrestrict :
        (∫ s in Ioi (0 : ℝ), s ^ (N - 1) *
          (AlphaZero.sphereCoefficient N * U s)) =
        ∫ s in Ioc (0 : ℝ) R, s ^ (N - 1) *
          (AlphaZero.sphereCoefficient N * U s) := by
      calc
        _ = ∫ s in Ioi (0 : ℝ), (Ioc (0 : ℝ) R).indicator
            (fun s => s ^ (N - 1) * (AlphaZero.sphereCoefficient N * U s)) s := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro s hs
          by_cases hsr : s ≤ R
          · rw [Set.indicator_of_mem (s := Ioc (0 : ℝ) R) ⟨hs, hsr⟩]
          · rw [Set.indicator_of_notMem
                (s := Ioc (0 : ℝ) R) (fun h => hsr h.2)]
            dsimp only
            simp only [hz s (le_of_lt (lt_of_not_ge hsr)), mul_zero, zero_mul]
        _ = _ := by
          rw [integral_indicator measurableSet_Ioc,
            Measure.restrict_restrict_of_subset
              (show Ioc (0 : ℝ) R ⊆ Ioi (0 : ℝ) from fun _ hs => hs.1)]
    calc
      (∫ x, f x ∂lebesgue N) =
          ∫ s in Ioi (0 : ℝ), s ^ (N - 1) *
            (AlphaZero.sphereCoefficient N * U s) := by
        rw [hpolar]
        exact setIntegral_congr_fun measurableSet_Ioi (fun s hs => by rw [hrow s hs])
      _ = ∫ s in Ioc (0 : ℝ) R, s ^ (N - 1) *
            (AlphaZero.sphereCoefficient N * U s) := hrestrict
      _ = radialMass N U R := by
        rw [radialMass, intervalIntegral.integral_of_le hR.le, ← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        ring
      _ = 1 := hm
  have hiFar : Integrable (AlphaZero.pairIntegrand (farLogKernel N) f f)
      ((lebesgue N).prod (lebesgue N)) := by
    have hcp : Continuous (AlphaZero.pairIntegrand (farLogKernel N) f f) := by
      have hfun : AlphaZero.pairIntegrand (farLogKernel N) f f =
          (fun z : Space N × Space N => f z.1 * farLogKernel N (z.1 - z.2) * f z.2) := by
        funext z
        rfl
      have hf1 : Continuous (fun z : Space N × Space N => f z.1) :=
        hcont.comp continuous_fst
      have hf2 : Continuous (fun z : Space N × Space N => f z.2) :=
        hcont.comp continuous_snd
      have hk : Continuous (fun z : Space N × Space N => farLogKernel N (z.1 - z.2)) :=
        (farLogKernel_continuous N).comp (continuous_fst.sub continuous_snd)
      rw [hfun]
      exact (hf1.mul hk).mul hf2
    have hsp : HasCompactSupport (AlphaZero.pairIntegrand (farLogKernel N) f f) := by
      refine HasCompactSupport.intro
        ((isCompact_closedBall (0 : Space N) R).prod
          (isCompact_closedBall (0 : Space N) R)) ?_
      intro z hz'
      have hz' : z.1 ∉ Metric.closedBall (0 : Space N) R ∨
          z.2 ∉ Metric.closedBall (0 : Space N) R := by
        simpa only [mem_prod, not_and_or] using hz'
      rcases hz' with hx | hy
      · have hfx : f z.1 = 0 := hz ‖z.1‖ (by
          exact (lt_of_not_ge (fun h => hx (by simpa using h))).le)
        simp only [AlphaZero.pairIntegrand, hfx, mul_zero, zero_mul]
      · have hfy : f z.2 = 0 := hz ‖z.2‖ (by
          exact (lt_of_not_ge (fun h => hy (by simpa using h))).le)
        simp only [AlphaZero.pairIntegrand, hfy, mul_zero]
    exact hcp.integrable_of_hasCompactSupport hsp
  exact ⟨Eventually.of_forall hnn, h1, hbLp, hmass,
    finite_far_of_pair_integrable (Eventually.of_forall hnn) hiFar, hcont, hsupp⟩

private theorem log_radial_weighted_polar_map
    {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {U : ℝ → ℝ} (hc : ContinuousOn U (Icc (0 : ℝ) R))
    (hp : ∀ r ∈ Ico (0 : ℝ) R, 0 < U r)
    (hz : ∀ r : ℝ, R ≤ r → U r = 0)
    (hm : radialMass N U R = 1) :
    let f := logRadialDensity N U
    let nu := logRadialWeight N R U
    let P : UnitSphere N × ℝ → Space N := fun p => p.2 • p.1.1
    IsProbabilityMeasure nu ∧ NullSingletonClass nu ∧
      MeasurePreserving P
        (ENNReal.ofReal ((AlphaZero.sphereCoefficient N)⁻¹) •
          ((angularMeasure N).prod nu))
        ((lebesgue N).withDensity (fun x => ENNReal.ofReal (f x))) := by
  letI : Fact (0 < N) := ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  letI : (lebesgue N).IsAddHaarMeasure := by
    change (volume : Measure (Space N)).IsAddHaarMeasure
    infer_instance
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by
    change IsFiniteMeasureOnCompacts (volume : Measure (Space N))
    infer_instance
  letI : IsFiniteMeasure (angularMeasure N) := by
    dsimp only [angularMeasure]
    infer_instance
  let f : Profile N := logRadialDensity N U
  let nu : Measure ℝ := logRadialWeight N R U
  let P : UnitSphere N × ℝ → Space N := fun p => p.2 • p.1.1
  let S : ℝ := AlphaZero.sphereCoefficient N
  let w : ℝ → ℝ := fun r => S * r ^ (N - 1) * U r
  have hS : 0 < S := AlphaZero.sphereCoefficient_pos hN
  have hf := log_radial_profile_data hN (by norm_num : 1 < (2 : ℝ)) hR hc hp hz hm
  have hfnn : ∀ x : Space N, 0 ≤ f x := by
    intro x
    by_cases hx : ‖x‖ < R
    · exact (hp ‖x‖ ⟨norm_nonneg x, hx⟩).le
    · change 0 ≤ U ‖x‖
      rw [hz ‖x‖ (le_of_not_gt hx)]
  have hwc : ContinuousOn w (Icc (0 : ℝ) R) :=
    (continuous_const.continuousOn.mul
      ((continuous_id.pow (N - 1)).continuousOn)).mul hc
  have hwi : Integrable w (volume.restrict (Ioc (0 : ℝ) R)) :=
    hwc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hwn : ∀ r ∈ Ioc (0 : ℝ) R, 0 ≤ w r := by
    intro r hr
    have hu : 0 ≤ U r := by
      rcases lt_or_eq_of_le hr.2 with hlt | heq
      · exact (hp r ⟨hr.1.le, hlt⟩).le
      · rw [heq, hz R le_rfl]
    exact mul_nonneg (mul_nonneg hS.le (pow_nonneg hr.1.le _)) hu
  have hwnAE : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) R)] w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hwn r hr
  have hwm : AEMeasurable (fun r => ENNReal.ofReal (w r))
      (volume.restrict (Ioc (0 : ℝ) R)) := hwi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hwmass : (∫ r in Ioc (0 : ℝ) R, w r) = 1 := by
    calc
      _ = radialMass N U R := by
        rw [radialMass, intervalIntegral.integral_of_le hR.le, ← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        dsimp only [w, S]
        ring
      _ = 1 := hm
  have hnu : IsProbabilityMeasure nu := by
    refine ⟨?_⟩
    change (volume.restrict (Ioc (0 : ℝ) R)).withDensity
      (fun r => ENNReal.ofReal (w r)) univ = 1
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwi hwnAE, hwmass, ENNReal.ofReal_one]
  letI : IsProbabilityMeasure nu := hnu
  have hnull : NullSingletonClass nu := by
    change NullSingletonClass ((volume.restrict (Ioc (0 : ℝ) R)).withDensity
      (fun r => ENNReal.ofReal (w r)))
    infer_instance
  let kappa : Measure (Space N) :=
    (lebesgue N).withDensity (fun x => ENNReal.ofReal (f x))
  have hkappa : IsProbabilityMeasure kappa := by
    refine ⟨?_⟩
    change (lebesgue N).withDensity (fun x => ENNReal.ofReal (f x)) univ = 1
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (memLp_one_iff_integrable.mp hf.2.1)
        (Eventually.of_forall hfnn), hf.2.2.2.1, ENNReal.ofReal_one]
  letI : IsProbabilityMeasure kappa := hkappa
  let source : Measure (UnitSphere N × ℝ) :=
    ENNReal.ofReal S⁻¹ • ((angularMeasure N).prod nu)
  letI : IsFiniteMeasure source := by
    dsimp only [source]
    exact ((angularMeasure N).prod nu).smul_finite ENNReal.ofReal_ne_top
  have hP : Measurable P :=
    (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable
  have hmap : Measure.map P source = kappa := by
    apply Measure.ext
    intro A hA
    have hpre : MeasurableSet (P ⁻¹' A) := hP hA
    let b : UnitSphere N × ℝ → ℝ := (P ⁻¹' A).indicator (fun _ => 1)
    have hbmeas : Measurable b := measurable_const.indicator hpre
    have hbint : Integrable b ((angularMeasure N).prod nu) := by
      apply (integrable_const (1 : ℝ)).mono' hbmeas.aestronglyMeasurable
      exact Eventually.of_forall (fun p => by
        change ‖(P ⁻¹' A).indicator (fun _ => (1 : ℝ)) p‖ ≤ 1
        by_cases hpA : p ∈ P ⁻¹' A
        · rw [Set.indicator_of_mem hpA (fun _ => (1 : ℝ))]
          simpa only [norm_one] using (le_rfl : (1 : ℝ) ≤ 1)
        · rw [Set.indicator_of_notMem hpA (fun _ => (1 : ℝ))]
          simpa only [norm_zero] using (zero_le_one : (0 : ℝ) ≤ 1))
    let g : Profile N := A.indicator f
    have hgint : Integrable g (lebesgue N) := (memLp_one_iff_integrable.mp hf.2.1).indicator hA
    have hrow : ∀ r ∈ Ioi (0 : ℝ),
        (∫ theta : UnitSphere N, g (r • theta.1) ∂angularMeasure N) =
          U r * ∫ theta : UnitSphere N, b (theta, r) ∂angularMeasure N := by
      intro r hr
      calc
        _ = ∫ theta : UnitSphere N, U r * b (theta, r) ∂angularMeasure N := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun theta => by
            have hn := norm_positive_smul_sphere theta hr
            change A.indicator f (r • theta.1) =
              U r * (P ⁻¹' A).indicator (fun _ => (1 : ℝ)) (theta, r)
            by_cases hmem : r • theta.1 ∈ A
            · have hpreMem : (theta, r) ∈ P ⁻¹' A := hmem
              rw [Set.indicator_of_mem hmem f,
                Set.indicator_of_mem hpreMem (fun _ => (1 : ℝ)), mul_one]
              change U ‖r • theta.1‖ = U r
              rw [hn]
            · have hpreNotMem : (theta, r) ∉ P ⁻¹' A := hmem
              rw [Set.indicator_of_notMem hmem f,
                Set.indicator_of_notMem hpreNotMem (fun _ => (1 : ℝ)), mul_zero])
        _ = _ := integral_const_mul _ _
    have hrestrict :
        (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * U r *
          ∫ theta : UnitSphere N, b (theta, r) ∂angularMeasure N) =
        ∫ r in Ioc (0 : ℝ) R, r ^ (N - 1) * U r *
          ∫ theta : UnitSphere N, b (theta, r) ∂angularMeasure N := by
      calc
        _ = ∫ r in Ioi (0 : ℝ), (Ioc (0 : ℝ) R).indicator
            (fun r => r ^ (N - 1) * U r *
              ∫ theta : UnitSphere N, b (theta, r) ∂angularMeasure N) r := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro r hr
          by_cases hrR : r ≤ R
          · rw [Set.indicator_of_mem (s := Ioc (0 : ℝ) R) ⟨hr, hrR⟩]
          · rw [Set.indicator_of_notMem
                (s := Ioc (0 : ℝ) R) (fun h => hrR h.2)]
            dsimp only
            simp only [hz r (lt_of_not_ge hrR).le, mul_zero, zero_mul]
        _ = _ := by
          rw [integral_indicator measurableSet_Ioc,
            Measure.restrict_restrict measurableSet_Ioc]
          congr 1
          have hinter : Ioc (0 : ℝ) R ∩ Ioi (0 : ℝ) = Ioc (0 : ℝ) R := by
            ext r
            change (0 < r ∧ r ≤ R) ∧ 0 < r ↔ 0 < r ∧ r ≤ R
            tauto
          rw [hinter]
    have hpolar :
        (∫ x, g x ∂lebesgue N) =
        ∫ r in Ioc (0 : ℝ) R, r ^ (N - 1) * U r *
          ∫ theta : UnitSphere N, b (theta, r) ∂angularMeasure N := by
      calc
        _ = ∫ r in Ioi (0 : ℝ), r ^ (N - 1) *
            ∫ theta : UnitSphere N, g (r • theta.1) ∂angularMeasure N :=
          integral_eq_polar hN hgint
        _ = ∫ r in Ioi (0 : ℝ), r ^ (N - 1) * U r *
            ∫ theta : UnitSphere N, b (theta, r) ∂angularMeasure N := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro r hr
          dsimp only
          rw [hrow r hr]
          ring
        _ = _ := hrestrict
    have hsource : source.real (P ⁻¹' A) = ∫ x, g x ∂lebesgue N := by
      calc
        _ = ∫ p, b p ∂source := (integral_indicator_one hpre).symm
        _ = S⁻¹ * ∫ p, b p ∂(angularMeasure N).prod nu := by
          rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hS.le),
            smul_eq_mul]
        _ = S⁻¹ * ∫ r, (∫ theta : UnitSphere N, b (theta, r)
            ∂angularMeasure N) ∂nu := by
          rw [integral_prod_symm b hbint]
        _ = S⁻¹ * ∫ r in Ioc (0 : ℝ) R, w r *
            ∫ theta : UnitSphere N, b (theta, r) ∂angularMeasure N := by
          congr 1
          change (∫ r, (∫ theta : UnitSphere N, b (theta, r) ∂angularMeasure N)
            ∂(volume.restrict (Ioc (0 : ℝ) R)).withDensity
              (fun r => ENNReal.ofReal (w r))) = _
          rw [integral_withDensity_eq_integral_toReal_smul₀ hwm
            (Eventually.of_forall (fun r => ENNReal.ofReal_lt_top))]
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          rw [ENNReal.toReal_ofReal (hwn r hr), smul_eq_mul]
        _ = S⁻¹ * (S * ∫ r in Ioc (0 : ℝ) R, r ^ (N - 1) * U r *
            ∫ theta : UnitSphere N, b (theta, r) ∂angularMeasure N) := by
          congr 1
          rw [← integral_const_mul]
          apply setIntegral_congr_fun measurableSet_Ioc
          intro r hr
          dsimp only [w]
          ring
        _ = ∫ x, g x ∂lebesgue N := by
          rw [← hpolar]
          field_simp [hS.ne']
    have hkappaA : kappa.real A = ∫ x, g x ∂lebesgue N := by
      calc
        _ = ∫ x, A.indicator (fun _ : Space N => (1 : ℝ)) x ∂kappa :=
          (integral_indicator_one hA).symm
        _ = ∫ x, f x * A.indicator (fun _ : Space N => (1 : ℝ)) x
            ∂lebesgue N := by
          rw [integral_withDensity_eq_integral_toReal_smul₀
            hf.2.2.2.2.2.1.measurable.ennreal_ofReal.aemeasurable
            (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
          apply integral_congr_ae
          exact Eventually.of_forall (fun x => by
            dsimp only
            change (ENNReal.ofReal (f x)).toReal •
                A.indicator (fun _ => (1 : ℝ)) x =
              f x * A.indicator (fun _ => (1 : ℝ)) x
            rw [ENNReal.toReal_ofReal (hfnn x), smul_eq_mul])
        _ = ∫ x, g x ∂lebesgue N := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun x => by
            change f x * A.indicator (fun _ => (1 : ℝ)) x = A.indicator f x
            by_cases hx : x ∈ A
            · rw [Set.indicator_of_mem hx (fun _ => (1 : ℝ)),
                Set.indicator_of_mem hx f, mul_one]
            · rw [Set.indicator_of_notMem hx (fun _ => (1 : ℝ)),
                Set.indicator_of_notMem hx f, mul_zero])
    rw [Measure.map_apply hP hA]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top source _)
      (measure_ne_top kappa _)).mp (hsource.trans hkappaA.symm)
  exact ⟨hnu, hnull, ⟨hP, hmap⟩⟩

private theorem log_radial_pair_polar
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta)
    {R : ℝ} (hR : 0 < R) {U : ℝ → ℝ}
    (hc : ContinuousOn U (Icc (0 : ℝ) R))
    (hp : ∀ r ∈ Ico (0 : ℝ) R, 0 < U r)
    (hz : ∀ r : ℝ, R ≤ r → U r = 0)
    (hm : radialMass N U R = 1)
    {e : Space N} (he : ‖e‖ = 1) :
    let nu := logRadialWeight N R U
    Integrable (fun rs : ℝ × ℝ =>
      angularLogShell N e rs.1 rs.2) (nu.prod nu) ∧
    logPairEnergy (logRadialDensity N U) =
      -(∫ rs : ℝ × ℝ, angularLogShell N e rs.1 rs.2 ∂(nu.prod nu)) := by
  letI : Fact (0 < N) := ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  letI : SigmaFinite (lebesgue N) := by
    change SigmaFinite (volume : Measure (Space N))
    infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by
    change (volume : Measure (Space N)).IsAddHaarMeasure
    infer_instance
  letI : IsFiniteMeasure (angularMeasure N) := by
    dsimp only [angularMeasure]
    infer_instance
  let f : Profile N := logRadialDensity N U
  let nu : Measure ℝ := logRadialWeight N R U
  let S : ℝ := AlphaZero.sphereCoefficient N
  let sigma : Measure (UnitSphere N) := ENNReal.ofReal S⁻¹ • angularMeasure N
  have hS : 0 < S := AlphaZero.sphereCoefficient_pos hN
  have hangular : angularMeasure N univ = ENNReal.ofReal S := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (angularMeasure N) univ)]
    exact congrArg ENNReal.ofReal (AlphaZero.angularMeasure_mass_allN hN)
  have hsigma : IsProbabilityMeasure sigma := by
    refine ⟨?_⟩
    dsimp only [sigma]
    rw [ Measure.smul_apply, smul_eq_mul, hangular,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hS.le), inv_mul_cancel₀ hS.ne',
      ENNReal.ofReal_one]
  letI : IsProbabilityMeasure sigma := hsigma
  have hsigmaReal : sigma.real univ = 1 := by
    change (sigma univ).toReal = 1
    rw [measure_univ, ENNReal.toReal_one]
  have hf := log_radial_profile_data hN hb hR hc hp hz hm
  have hpolar := log_radial_weighted_polar_map hN hR hc hp hz hm
  letI : IsProbabilityMeasure nu := hpolar.1
  letI : NullSingletonClass nu := hpolar.2.1
  let kappa : Measure (Space N) := (lebesgue N).withDensity
    (fun x => ENNReal.ofReal (f x))
  let P : UnitSphere N × ℝ → Space N := fun p => p.2 • p.1.1
  have hP : MeasurePreserving P (sigma.prod nu) kappa := by
    dsimp only [sigma]
    rw [ Measure.prod_smul_left]
    exact hpolar.2.2
  letI : IsFiniteMeasure kappa := by
    rw [← hP.map_eq]
    infer_instance
  have hnn : ∀ x : Space N, 0 ≤ f x := by
    intro x
    by_cases hx : ‖x‖ < R
    · exact (hp ‖x‖ ⟨norm_nonneg x, hx⟩).le
    · rw [show f x = 0 from hz ‖x‖ (le_of_not_gt hx)]
  have hfm : Measurable (fun x => ENNReal.ofReal (f x)) :=
    hf.2.2.2.2.2.1.measurable.ennreal_ofReal
  have hweight : Measurable (fun z : Space N × Space N =>
      ENNReal.ofReal (f z.1) * ENNReal.ofReal (f z.2)) :=
    (hfm.comp measurable_fst).mul (hfm.comp measurable_snd)
  have hweightFinite : ∀ᵐ z ∂((lebesgue N).prod (lebesgue N)),
      ENNReal.ofReal (f z.1) * ENNReal.ofReal (f z.2) < (⊤ : ENNReal) :=
    Eventually.of_forall (fun z => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  let H : Space N × Space N → ℝ := fun z => Real.log ‖z.1 - z.2‖
  have hraw := (log_pair_data hN hb hf.1 hf.2.1 hf.2.2.1
    hf.2.2.2.1 hf.2.2.2.2.1).1
  have hH : Integrable H (kappa.prod kappa) := by
    rw [show kappa.prod kappa = ((lebesgue N).prod (lebesgue N)).withDensity
      (fun z => ENNReal.ofReal (f z.1) * ENNReal.ofReal (f z.2)) from
        MeasureTheory.prod_withDensity hfm hfm]
    apply (integrable_withDensity_iff_integrable_smul₀'
      hweight.aemeasurable hweightFinite).mpr
    apply hraw.neg.congr
    exact Eventually.of_forall (fun z => by
      dsimp only [Pi.neg_apply, AlphaZero.pairIntegrand]
      simp only [H, AlphaZero.pairIntegrand, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hnn z.1), ENNReal.toReal_ofReal (hnn z.2), smul_eq_mul]
      ring)
  have hPpair := hP.prod hP
  have hPull : Integrable
      (fun p : (UnitSphere N × ℝ) × (UnitSphere N × ℝ) => H (P p.1, P p.2))
      ((sigma.prod nu).prod (sigma.prod nu)) :=
    hPpair.integrable_comp_of_integrable hH
  have hperm : MeasurePreserving
      (fun p : (UnitSphere N × ℝ) × (UnitSphere N × ℝ) =>
        ((p.1.2, p.2.2), (p.1.1, p.2.1)))
      ((sigma.prod nu).prod (sigma.prod nu)) ((nu.prod nu).prod (sigma.prod sigma)) := by
    have h1 := (Measure.measurePreserving_swap (μ := sigma) (ν := nu)).prod
      (Measure.measurePreserving_swap (μ := sigma) (ν := nu))
    have h2 := measurePreserving_prodAssoc nu sigma (nu.prod sigma)
    have h3 := (MeasurePreserving.id nu).prod
      (MeasurePreserving.symm (MeasurableEquiv.prodAssoc)
        (measurePreserving_prodAssoc sigma nu sigma))
    have h4 := (MeasurePreserving.id nu).prod
      ((Measure.measurePreserving_swap (μ := sigma) (ν := nu)).prod (MeasurePreserving.id sigma))
    have h5 := (MeasurePreserving.id nu).prod (measurePreserving_prodAssoc nu sigma sigma)
    have h6 := MeasurePreserving.symm (MeasurableEquiv.prodAssoc)
      (measurePreserving_prodAssoc nu nu (sigma.prod sigma))
    have h := h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))
    exact h
  let K : (ℝ × ℝ) × (UnitSphere N × UnitSphere N) → ℝ :=
    fun p => Real.log ‖p.1.1 • p.2.1.1 - p.1.2 • p.2.2.1‖
  have hKm : Measurable K := by
    fun_prop
  have hK : Integrable K ((nu.prod nu).prod (sigma.prod sigma)) :=
    (hperm.integrable_comp hKm.aestronglyMeasurable).mp hPull
  have hrow : ∀ᵐ rs ∂nu.prod nu,
      (∫ ab : UnitSphere N × UnitSphere N, K (rs, ab) ∂sigma.prod sigma) =
        angularLogShell N e rs.1 rs.2 := by
    filter_upwards [hK.prod_right_ae] with rs hrs
    calc
      _ = ∫ theta : UnitSphere N,
          (∫ psi : UnitSphere N, Real.log ‖rs.1 • theta.1 - rs.2 • psi.1‖ ∂sigma)
          ∂sigma := integral_prod _ hrs
      _ = ∫ theta : UnitSphere N, angularLogShell N theta.1 rs.1 rs.2 ∂sigma := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun theta => by
          dsimp only [sigma]
          rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hS.le),
            smul_eq_mul]
          rfl)
      _ = ∫ _theta : UnitSphere N, angularLogShell N e rs.1 rs.2 ∂sigma := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun theta =>
          angularLogShell_eq_of_norm_eq ((by
            simpa only [Metric.mem_sphere, dist_zero_right] using theta.2 :
              ‖theta.1‖ = 1).trans he.symm) _ _)
      _ = angularLogShell N e rs.1 rs.2 := by
        rw [integral_const, smul_eq_mul, hsigmaReal, one_mul]
  have hshell : Integrable (fun rs : ℝ × ℝ => angularLogShell N e rs.1 rs.2)
      (nu.prod nu) := hK.integral_prod_left.congr hrow
  have hJ : logPairEnergy f = -(∫ z, H z ∂kappa.prod kappa) := by
    rw [show kappa.prod kappa = ((lebesgue N).prod (lebesgue N)).withDensity
      (fun z => ENNReal.ofReal (f z.1) * ENNReal.ofReal (f z.2)) from
        MeasureTheory.prod_withDensity hfm hfm,
      integral_withDensity_eq_integral_toReal_smul₀ hweight.aemeasurable hweightFinite,
      ← integral_neg]
    unfold logPairEnergy AlphaZero.pairEnergy
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by
      dsimp only
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hnn z.1),
        ENNReal.toReal_ofReal (hnn z.2), smul_eq_mul]
      dsimp only [AlphaZero.pairIntegrand, H]
      ring)
  refine ⟨hshell, ?_⟩
  calc
    logPairEnergy f = -(∫ z, H z ∂kappa.prod kappa) := hJ
    _ = -(∫ p, H (P p.1, P p.2) ∂(sigma.prod nu).prod (sigma.prod nu)) := by
      congr 1
      rw [← hPpair.map_eq]
      exact integral_map hPpair.measurable.aemeasurable
        (hPpair.map_eq.symm ▸ hH.aestronglyMeasurable)
    _ = -(∫ p, K p ∂(nu.prod nu).prod (sigma.prod sigma)) := by
      congr 1
      rw [← hperm.map_eq]
      exact (integral_map hperm.measurable.aemeasurable
        (hperm.map_eq.symm ▸ hK.aestronglyMeasurable)).symm
    _ = _ := by
      congr 1
      rw [integral_prod K hK]
      exact integral_congr_ae hrow

private theorem log_closed_transport_pushforward
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta)
    {R1 R2 a0 aR : ℝ} {U1 U2 : ℝ → ℝ}
    (hd : logClosedTransportData N R1 R2 a0 aR U1 U2) :
    let tau := radialMassTransport N R2 U1 U2
    let T := logRadialSpaceTransport N a0 tau
    let f1 := logRadialDensity N U1
    let f2 := logRadialDensity N U2
    Measure.map tau (logRadialWeight N R1 U1) =
      logRadialWeight N R2 U2 ∧
    Integrable (fun z : Space N × Space N =>
      -Real.log ‖T z.1 - T z.2‖ * f1 z.1 * f1 z.2)
      ((lebesgue N).prod (lebesgue N)) ∧
    logPairEnergy f2 =
      ∫ z, -Real.log ‖T z.1 - T z.2‖ * f1 z.1 * f1 z.2
        ∂((lebesgue N).prod (lebesgue N)) := by
  letI : Fact (0 < N) := ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  letI : SigmaFinite (lebesgue N) := by
    change SigmaFinite (volume : Measure (Space N))
    infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by
    change (volume : Measure (Space N)).IsAddHaarMeasure
    infer_instance
  letI : IsFiniteMeasure (angularMeasure N) := by
    dsimp only [angularMeasure]
    infer_instance
  let tau : ℝ → ℝ := radialMassTransport N R2 U1 U2
  let Q : ℝ → ℝ := radialTransportRatio a0 tau
  let f1 : Profile N := logRadialDensity N U1
  let f2 : Profile N := logRadialDensity N U2
  let nu1 : Measure ℝ := logRadialWeight N R1 U1
  let nu2 : Measure ℝ := logRadialWeight N R2 U2
  rcases hd with ⟨hR1, hR2, ha0, haR, hU1, hU2, hp1, hp2,
    hz1, hz2, hm1, hm2, ht0, htR, ht, htm, htb, hQ, hD, hphi,
    hjet, hpos, hbound, hrel, hmass, hxi0, hxi, hjensen⟩
  have hf1 := log_radial_profile_data hN hb hR1 hU1 hp1 hz1 hm1
  have hf2 := log_radial_profile_data hN hb hR2 hU2 hp2 hz2 hm2
  have hn1 := log_radial_weighted_polar_map hN hR1 hU1 hp1 hz1 hm1
  have hn2 := log_radial_weighted_polar_map hN hR2 hU2 hp2 hz2 hm2
  letI : IsProbabilityMeasure nu1 := hn1.1
  letI : IsProbabilityMeasure nu2 := hn2.1
  letI : NullSingletonClass nu1 := hn1.2.1
  letI : NullSingletonClass nu2 := hn2.2.1
  have hmem1 : ∀ᵐ r ∂nu1, r ∈ Ioc (0 : ℝ) R1 :=
    (MeasureTheory.withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_Ioc)
  have hmem2 : ∀ᵐ r ∂nu2, r ∈ Ioc (0 : ℝ) R2 :=
    (MeasureTheory.withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_Ioc)
  have hCDF : ∀ {R : ℝ} {U : ℝ → ℝ}, 0 < R →
      ContinuousOn U (Icc (0 : ℝ) R) →
      (∀ r ∈ Ico (0 : ℝ) R, 0 < U r) →
      (∀ r : ℝ, R ≤ r → U r = 0) →
      ∀ t ∈ Icc (0 : ℝ) R,
        logRadialWeight N R U (Iic t) = ENNReal.ofReal (radialMass N U t) := by
    intro R U hR hU hp hz t ht
    let w : ℝ → ℝ := fun r => AlphaZero.sphereCoefficient N * r ^ (N - 1) * U r
    have hwc : ContinuousOn w (Icc (0 : ℝ) t) := by
      exact (continuous_const.continuousOn.mul
        (continuous_id.pow (N - 1)).continuousOn).mul
          (hU.mono (Icc_subset_Icc le_rfl ht.2))
    have hwi : Integrable w (volume.restrict (Ioc (0 : ℝ) t)) :=
      hwc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hwn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) t)] w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hu : 0 ≤ U r := by
        by_cases hrR : r < R
        · exact (hp r ⟨hr.1.le, hrR⟩).le
        · rw [hz r (le_of_not_gt hrR)]
      exact mul_nonneg (mul_nonneg (AlphaZero.sphereCoefficient_pos hN).le
        (pow_nonneg hr.1.le _)) hu
    have hset : Iic t ∩ Ioc (0 : ℝ) R = Ioc (0 : ℝ) t := by
      ext r
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · intro h
        exact ⟨h.2.1, h.1⟩
      · intro h
        exact ⟨h.2, h.1, h.2.trans ht.2⟩
    calc
      _ = ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (w r) := by
        rw [logRadialWeight, MeasureTheory.withDensity_apply _ measurableSet_Iic,
          Measure.restrict_restrict measurableSet_Iic, hset]
      _ = ENNReal.ofReal (∫ r in Ioc (0 : ℝ) t, w r) :=
        (ofReal_integral_eq_lintegral_ofReal hwi hwn).symm
      _ = ENNReal.ofReal (radialMass N U t) := by
        congr 1
        rw [radialMass, intervalIntegral.integral_of_le ht.1, ← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        dsimp only [w]
        ring
  let clip : ℝ → ℝ := fun r => max 0 (min r R1)
  have hclip : ∀ r : ℝ, clip r ∈ Icc (0 : ℝ) R1 := fun r =>
    ⟨le_max_left _ _, max_le hR1.le (min_le_right _ _)⟩
  have hclipId : ∀ r ∈ Icc (0 : ℝ) R1, clip r = r := by
    intro r hr
    simp only [clip, min_eq_left hr.2, max_eq_right hr.1]
  let tg : ℝ → ℝ := fun r => tau (clip r)
  have htgC : Continuous tg := ht.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const)) hclip
  have htgRange : ∀ r : ℝ, tg r ∈ Icc (0 : ℝ) R2 := fun r => htb.mapsTo (hclip r)
  have htgAE : tg =ᵐ[nu1] tau := by
    filter_upwards [hmem1] with r hr
    exact congrArg tau (hclipId r ⟨hr.1.le, hr.2⟩)
  have htmass : ∀ r ∈ Icc (0 : ℝ) R1,
      radialMass N U2 (tau r) = radialMass N U1 r :=
    (radialMassTransport_data hN hR1 hR2 hU1 hU2 hp1 hp2 hm1 hm2).2.2.2.2.2.1
  have htgm : Measure.map tg nu1 = nu2 := by
    apply Measure.ext_of_Iic (Measure.map tg nu1) nu2
    intro a
    rw [Measure.map_apply htgC.measurable measurableSet_Iic]
    by_cases ha0 : a < 0
    · have hpre : tg ⁻¹' Iic a = ∅ := by
        ext r
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false]
        exact iff_false_intro
          (not_le.mpr (lt_of_lt_of_le ha0 (htgRange r).1))
      have htarget : nu2 (Iic a) = 0 := by
        have hAE : Iic a =ᵐ[nu2] (∅ : Set ℝ) := by
          filter_upwards [hmem2] with r hr
          change (r ≤ a) ↔ False
          exact iff_false_intro (not_le.mpr (lt_of_lt_of_le ha0 hr.1.le))
        rw [measure_congr hAE, measure_empty]
      rw [hpre, measure_empty, htarget]
    · by_cases haR : R2 ≤ a
      · have hpre : tg ⁻¹' Iic a = univ := by
          ext r
          simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
          exact (htgRange r).2.trans haR
        have htarget : nu2 (Iic a) = 1 := by
          have hAE : Iic a =ᵐ[nu2] (univ : Set ℝ) := by
            filter_upwards [hmem2] with r hr
            change (r ≤ a) ↔ True
            exact iff_true_intro (hr.2.trans haR)
          rw [measure_congr hAE, measure_univ]
        rw [hpre, measure_univ, htarget]
      · have ha : a ∈ Icc (0 : ℝ) R2 :=
          ⟨le_of_not_gt ha0, (lt_of_not_ge haR).le⟩
        obtain ⟨r, hr, htar⟩ := htb.surjOn ha
        have hpre : tg ⁻¹' Iic a =ᵐ[nu1] Iic r := by
          filter_upwards [hmem1, htgAE] with s hs hgs
          change (tg s ≤ a) ↔ (s ≤ r)
          rw [hgs, ← htar]
          constructor
          · intro hle
            by_contra hsr
            exact (not_le.mpr (htm hr ⟨hs.1.le, hs.2⟩ (lt_of_not_ge hsr))) hle
          · intro hsr
            exact htm.monotoneOn ⟨hs.1.le, hs.2⟩ hr hsr
        rw [measure_congr hpre, hCDF hR1 hU1 hp1 hz1 r hr,
          hCDF hR2 hU2 hp2 hz2 a ha, ← htar, htmass r hr]
  have htmap : Measure.map tau nu1 = nu2 :=
    (Measure.map_congr htgAE).symm.trans htgm
  let k1 : Measure (Space N) := (lebesgue N).withDensity
    (fun x => ENNReal.ofReal (f1 x))
  let k2 : Measure (Space N) := (lebesgue N).withDensity
    (fun x => ENNReal.ofReal (f2 x))
  let sigma : Measure (UnitSphere N) :=
    ENNReal.ofReal ((AlphaZero.sphereCoefficient N)⁻¹) • angularMeasure N
  letI : IsFiniteMeasure sigma := by
    dsimp only [sigma]
    exact (angularMeasure N).smul_finite ENNReal.ofReal_ne_top
  let P : UnitSphere N × ℝ → Space N := fun p => p.2 • p.1.1
  have hP1 : MeasurePreserving P (sigma.prod nu1) k1 := by
    dsimp only [sigma]
    rw [ Measure.prod_smul_left]
    exact hn1.2.2
  have hP2 : MeasurePreserving P (sigma.prod nu2) k2 := by
    dsimp only [sigma]
    rw [ Measure.prod_smul_left]
    exact hn2.2.2
  letI : IsFiniteMeasure k1 := by
    rw [← hP1.map_eq]
    infer_instance
  letI : IsFiniteMeasure k2 := by
    rw [← hP2.map_eq]
    infer_instance
  let shift : UnitSphere N × ℝ → UnitSphere N × ℝ := Prod.map id tg
  have hshift : MeasurePreserving shift (sigma.prod nu1) (sigma.prod nu2) :=
    (MeasurePreserving.id sigma).prod ⟨htgC.measurable, htgm⟩
  let Tg : Space N → Space N := fun x => Q (min ‖x‖ R1) • x
  have hTgC : Continuous Tg :=
    (hQ.comp_continuous (continuous_norm.min continuous_const)
      (fun x => ⟨le_min (norm_nonneg x) hR1.le, min_le_right _ _⟩)).smul continuous_id
  have hcomm : Tg ∘ P =ᵐ[sigma.prod nu1] P ∘ shift := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := sigma) (ν := nu1)).ae hmem1]
      with p hr
    have hn : ‖P p‖ = p.2 := norm_positive_smul_sphere p.1 hr.1
    have hgs : tg p.2 = tau p.2 := congrArg tau (hclipId p.2 ⟨hr.1.le, hr.2⟩)
    change Q (min ‖p.2 • p.1.1‖ R1) • (p.2 • p.1.1) = tg p.2 • p.1.1
    rw [hn, min_eq_left hr.2, hgs]
    have hratio : Q p.2 * p.2 = tau p.2 := by
      change radialTransportRatio a0 tau p.2 * p.2 = tau p.2
      rw [radialTransportRatio, if_neg hr.1.ne']
      exact div_mul_cancel₀ _ hr.1.ne'
    calc
      Q p.2 • (p.2 • p.1.1) = (Q p.2 * p.2) • p.1.1 := smul_smul _ _ _
      _ = tau p.2 • p.1.1 := congrArg (fun a : ℝ => a • p.1.1) hratio
  have hTgMap : Measure.map Tg k1 = k2 := by
    calc
      _ = Measure.map (Tg ∘ P) (sigma.prod nu1) := by
        rw [← hP1.map_eq, Measure.map_map hTgC.measurable hP1.measurable]
      _ = Measure.map (P ∘ shift) (sigma.prod nu1) := Measure.map_congr hcomm
      _ = k2 := (hP2.comp hshift).map_eq
  have hTg : MeasurePreserving Tg k1 k2 := ⟨hTgC.measurable, hTgMap⟩
  have hTgPair := hTg.prod hTg
  let H : Space N × Space N → ℝ := fun z => -Real.log ‖z.1 - z.2‖
  have hfm1 : Measurable (fun x => ENNReal.ofReal (f1 x)) :=
    hf1.2.2.2.2.2.1.measurable.ennreal_ofReal
  have hfm2 : Measurable (fun x => ENNReal.ofReal (f2 x)) :=
    hf2.2.2.2.2.2.1.measurable.ennreal_ofReal
  have hnn1 : ∀ x : Space N, 0 ≤ f1 x := by
    intro x
    by_cases hx : ‖x‖ < R1
    · exact (hp1 ‖x‖ ⟨norm_nonneg x, hx⟩).le
    · rw [show f1 x = 0 from hz1 ‖x‖ (le_of_not_gt hx)]
  have hnn2 : ∀ x : Space N, 0 ≤ f2 x := by
    intro x
    by_cases hx : ‖x‖ < R2
    · exact (hp2 ‖x‖ ⟨norm_nonneg x, hx⟩).le
    · rw [show f2 x = 0 from hz2 ‖x‖ (le_of_not_gt hx)]
  have hweight2 : Measurable (fun z : Space N × Space N =>
      ENNReal.ofReal (f2 z.1) * ENNReal.ofReal (f2 z.2)) :=
    (hfm2.comp measurable_fst).mul (hfm2.comp measurable_snd)
  have hweight2finite : ∀ᵐ z ∂((lebesgue N).prod (lebesgue N)),
      ENNReal.ofReal (f2 z.1) * ENNReal.ofReal (f2 z.2) < (⊤ : ENNReal) :=
    Eventually.of_forall (fun z => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hraw2 := (log_pair_data hN hb hf2.1 hf2.2.1 hf2.2.2.1
    hf2.2.2.2.1 hf2.2.2.2.2.1).1
  have hH2 : Integrable H (k2.prod k2) := by
    rw [show k2.prod k2 = ((lebesgue N).prod (lebesgue N)).withDensity
      (fun z => ENNReal.ofReal (f2 z.1) * ENNReal.ofReal (f2 z.2)) from
        MeasureTheory.prod_withDensity hfm2 hfm2]
    apply (integrable_withDensity_iff_integrable_smul₀' hweight2.aemeasurable
      hweight2finite).mpr
    apply hraw2.congr
    exact Eventually.of_forall (fun z => by
      simp only [H, AlphaZero.pairIntegrand, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hnn2 z.1), ENNReal.toReal_ofReal (hnn2 z.2), smul_eq_mul]
      ring)
  have hH1 : Integrable (fun z : Space N × Space N => H (Tg z.1, Tg z.2))
      (k1.prod k1) := hTgPair.integrable_comp_of_integrable hH2
  have hweight1 : Measurable (fun z : Space N × Space N =>
      ENNReal.ofReal (f1 z.1) * ENNReal.ofReal (f1 z.2)) :=
    (hfm1.comp measurable_fst).mul (hfm1.comp measurable_snd)
  have hweight1finite : ∀ᵐ z ∂((lebesgue N).prod (lebesgue N)),
      ENNReal.ofReal (f1 z.1) * ENNReal.ofReal (f1 z.2) < (⊤ : ENNReal) :=
    Eventually.of_forall (fun z => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hraw1 : Integrable (fun z : Space N × Space N =>
      H (Tg z.1, Tg z.2) * f1 z.1 * f1 z.2)
      ((lebesgue N).prod (lebesgue N)) := by
    have h := hH1
    rw [show k1.prod k1 = ((lebesgue N).prod (lebesgue N)).withDensity
      (fun z => ENNReal.ofReal (f1 z.1) * ENNReal.ofReal (f1 z.2)) from
        MeasureTheory.prod_withDensity hfm1 hfm1] at h
    have hw := (integrable_withDensity_iff_integrable_smul₀'
      hweight1.aemeasurable hweight1finite).mp h
    apply hw.congr
    exact Eventually.of_forall (fun z => by
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hnn1 z.1),
        ENNReal.toReal_ofReal (hnn1 z.2), smul_eq_mul]
      ring)
  have hrawEq : (fun z : Space N × Space N =>
      H (Tg z.1, Tg z.2) * f1 z.1 * f1 z.2) =
      (fun z => -Real.log ‖logRadialSpaceTransport N a0 tau z.1 -
          logRadialSpaceTransport N a0 tau z.2‖ * f1 z.1 * f1 z.2) := by
    funext z
    by_cases hx : ‖z.1‖ ≤ R1
    · by_cases hy : ‖z.2‖ ≤ R1
      · simp only [H, Tg, min_eq_left hx, min_eq_left hy,
          logRadialSpaceTransport, Q]
      · have hfz : f1 z.2 = 0 := hz1 ‖z.2‖ (lt_of_not_ge hy).le
        simp only [hfz, mul_zero]
    · have hfz : f1 z.1 = 0 := hz1 ‖z.1‖ (lt_of_not_ge hx).le
      simp only [hfz, mul_zero, zero_mul]
  have hJ2 : logPairEnergy f2 = ∫ z, H z ∂k2.prod k2 := by
    unfold logPairEnergy AlphaZero.pairEnergy
    rw [show k2.prod k2 = ((lebesgue N).prod (lebesgue N)).withDensity
      (fun z => ENNReal.ofReal (f2 z.1) * ENNReal.ofReal (f2 z.2)) from
        MeasureTheory.prod_withDensity hfm2 hfm2,
      integral_withDensity_eq_integral_toReal_smul₀ hweight2.aemeasurable hweight2finite]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by
      simp only [logPairEnergy, AlphaZero.pairEnergy, AlphaZero.pairIntegrand,
        H, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hnn2 z.1),
        ENNReal.toReal_ofReal (hnn2 z.2), smul_eq_mul]
      ring)
  have hJ1 : (∫ z, H (Tg z.1, Tg z.2) ∂k1.prod k1) =
      ∫ z, H (Tg z.1, Tg z.2) * f1 z.1 * f1 z.2
        ∂((lebesgue N).prod (lebesgue N)) := by
    rw [show k1.prod k1 = ((lebesgue N).prod (lebesgue N)).withDensity
      (fun z => ENNReal.ofReal (f1 z.1) * ENNReal.ofReal (f1 z.2)) from
        MeasureTheory.prod_withDensity hfm1 hfm1,
      integral_withDensity_eq_integral_toReal_smul₀ hweight1.aemeasurable hweight1finite]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by
      dsimp only
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hnn1 z.1),
        ENNReal.toReal_ofReal (hnn1 z.2), smul_eq_mul]
      ring)
  refine ⟨htmap, hrawEq ▸ hraw1, ?_⟩
  calc
    logPairEnergy f2 = ∫ z, H z ∂k2.prod k2 := hJ2
    _ = ∫ z, H (Tg z.1, Tg z.2) ∂k1.prod k1 := by
      rw [← hTgPair.map_eq]
      exact integral_map hTgPair.measurable.aemeasurable
        (hTgPair.map_eq.symm ▸ hH2.aestronglyMeasurable)
    _ = _ := hJ1.trans (congrArg (fun g => ∫ z, g z
      ∂((lebesgue N).prod (lebesgue N))) hrawEq)

private theorem log_closed_transport_local_delta
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta)
    {R1 R2 a0 aR : ℝ} {U1 U2 : ℝ → ℝ}
    (hd : logClosedTransportData N R1 R2 a0 aR U1 U2) :
    let tau := radialMassTransport N R2 U1 U2
    let phi := radialTransportJacobian N R1 a0 aR tau
    let f1 := logRadialDensity N U1
    let f2 := logRadialDensity N U2
    Integrable (fun x : Space N =>
      |f1 x| ^ beta * (phi ‖x‖ ^ (1 - beta) - 1)) (lebesgue N) ∧
    localLq beta f2 - localLq beta f1 =
      ∫ x, |f1 x| ^ beta * (phi ‖x‖ ^ (1 - beta) - 1) ∂lebesgue N := by
  have hd0 := hd
  letI : Fact (0 < N) := ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  letI : (lebesgue N).IsAddHaarMeasure := by
    change (volume : Measure (Space N)).IsAddHaarMeasure
    infer_instance
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by
    change IsFiniteMeasureOnCompacts (volume : Measure (Space N))
    infer_instance
  letI : IsFiniteMeasure (angularMeasure N) := by
    dsimp only [angularMeasure]
    infer_instance
  let tau : ℝ → ℝ := radialMassTransport N R2 U1 U2
  let phi : ℝ → ℝ := radialTransportJacobian N R1 a0 aR tau
  let f1 : Profile N := logRadialDensity N U1
  let f2 : Profile N := logRadialDensity N U2
  let nu1 : Measure ℝ := logRadialWeight N R1 U1
  let nu2 : Measure ℝ := logRadialWeight N R2 U2
  rcases hd with ⟨hR1, hR2, ha0, haR, hU1, hU2, hp1, hp2,
    hz1, hz2, hm1, hm2, ht0, htR, ht, htm, htb, hQ, hD, hphi,
    hjet, hpos, hbound, hrel, hmass, hxi0, hxi, hjensen⟩
  have hbeta : 0 < beta := lt_trans zero_lt_one hb
  have hb1 : 0 < beta - 1 := sub_pos.mpr hb
  have hf1 := log_radial_profile_data hN hb hR1 hU1 hp1 hz1 hm1
  have hf2 := log_radial_profile_data hN hb hR2 hU2 hp2 hz2 hm2
  have hn1 := log_radial_weighted_polar_map hN hR1 hU1 hp1 hz1 hm1
  have hn2 := log_radial_weighted_polar_map hN hR2 hU2 hp2 hz2 hm2
  letI : IsProbabilityMeasure nu1 := hn1.1
  letI : IsProbabilityMeasure nu2 := hn2.1
  have hmem1 : ∀ᵐ r ∂nu1, r ∈ Icc (0 : ℝ) R1 := by
    filter_upwards [(MeasureTheory.withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_Ioc)] with r hr
    exact ⟨hr.1.le, hr.2⟩
  have hmem2 : ∀ᵐ r ∂nu2, r ∈ Icc (0 : ℝ) R2 := by
    filter_upwards [(MeasureTheory.withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_Ioc)] with r hr
    exact ⟨hr.1.le, hr.2⟩
  have hmoment : ∀ {R : ℝ} {U : ℝ → ℝ}, 0 < R →
      ContinuousOn U (Icc (0 : ℝ) R) →
      (∀ r ∈ Ico (0 : ℝ) R, 0 < U r) →
      (∀ r : ℝ, R ≤ r → U r = 0) → radialMass N U R = 1 →
      Integrable (fun r => |U r| ^ (beta - 1)) (logRadialWeight N R U) ∧
      (∫ r, |U r| ^ (beta - 1) ∂logRadialWeight N R U) =
        localLq beta (logRadialDensity N U) := by
    intro R U hR hU hp hz hm
    let nu : Measure ℝ := logRadialWeight N R U
    let f : Profile N := logRadialDensity N U
    have hn := log_radial_weighted_polar_map hN hR hU hp hz hm
    letI : IsProbabilityMeasure nu := hn.1
    have hmem : ∀ᵐ r ∂nu, r ∈ Icc (0 : ℝ) R := by
      filter_upwards [(MeasureTheory.withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem measurableSet_Ioc)] with r hr
      exact ⟨hr.1.le, hr.2⟩
    have hG : Integrable (fun r => |U r| ^ (beta - 1)) nu := by
      have hGc : ContinuousOn (fun r => |U r| ^ (beta - 1)) (Icc (0 : ℝ) R) :=
        hU.abs.rpow_const (fun r hr => Or.inr hb1.le)
      have hGi := hGc.integrableOn_compact isCompact_Icc (μ := nu)
      rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at hGi
      exact hGi
    let w : ℝ → ℝ := fun r => AlphaZero.sphereCoefficient N * r ^ (N - 1) * U r
    have hwi : Integrable w (volume.restrict (Ioc (0 : ℝ) R)) :=
      ((continuous_const.continuousOn.mul
        (continuous_id.pow (N - 1)).continuousOn).mul hU).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
    have hUnn : ∀ r ∈ Ioc (0 : ℝ) R, 0 ≤ U r := by
      intro r hr
      rcases lt_or_eq_of_le hr.2 with hlt | heq
      · exact (hp r ⟨hr.1.le, hlt⟩).le
      · rw [heq, hz R le_rfl]
    have hwn : ∀ r ∈ Ioc (0 : ℝ) R, 0 ≤ w r := fun r hr =>
      mul_nonneg (mul_nonneg (AlphaZero.sphereCoefficient_pos hN).le
        (pow_nonneg hr.1.le _)) (hUnn r hr)
    have hpow : ∀ r ∈ Ioc (0 : ℝ) R,
        w r * |U r| ^ (beta - 1) =
          AlphaZero.sphereCoefficient N * r ^ (N - 1) * |U r| ^ beta := by
      intro r hr
      rw [abs_of_nonneg (hUnn r hr)]
      by_cases hu : U r = 0
      · rw [hu, Real.zero_rpow hb1.ne', Real.zero_rpow hbeta.ne']
        simp only [w, hu, mul_zero]
      · have hUpos : 0 < U r := lt_of_le_of_ne (hUnn r hr) (Ne.symm hu)
        have hpower : U r * U r ^ (beta - 1) = U r ^ beta := by
          calc
            _ = U r ^ (1 : ℝ) * U r ^ (beta - 1) := by rw [Real.rpow_one]
            _ = U r ^ ((1 : ℝ) + (beta - 1)) :=
              (Real.rpow_add hUpos 1 (beta - 1)).symm
            _ = _ := by congr 1; ring
        calc
          _ = AlphaZero.sphereCoefficient N * r ^ (N - 1) *
              (U r * U r ^ (beta - 1)) := by dsimp only [w]; ring
          _ = _ := by rw [hpower]
    have hf := log_radial_profile_data hN hb hR hU hp hz hm
    let F : Profile N := fun x => |f x| ^ beta
    have hFc : Continuous F := hf.2.2.2.2.2.1.abs.rpow_const
      (fun x => Or.inr hbeta.le)
    have hFs : HasCompactSupport F := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Space N) R) ?_
      intro x hx
      have hxr : R ≤ ‖x‖ := (lt_of_not_ge (fun h => hx (by simpa using h))).le
      simp only [F, f, logRadialDensity, hz ‖x‖ hxr, abs_zero,
        Real.zero_rpow hbeta.ne']
    have hpolar : localLq beta f = AlphaZero.sphereCoefficient N *
        ∫ r in Ioc (0 : ℝ) R, r ^ (N - 1) * |U r| ^ beta := by
      change (∫ x, F x ∂lebesgue N) = _
      rw [integral_eq_polar hN (hFc.integrable_of_hasCompactSupport hFs)]
      have hrow : ∀ r ∈ Ioi (0 : ℝ),
          (∫ theta : UnitSphere N, F (r • theta.1) ∂angularMeasure N) =
            AlphaZero.sphereCoefficient N * |U r| ^ beta := by
        intro r hr
        calc
          _ = ∫ _theta : UnitSphere N, |U r| ^ beta ∂angularMeasure N := by
            apply integral_congr_ae
            exact Eventually.of_forall (fun theta => by
              change |U ‖r • theta.1‖| ^ beta = _
              rw [norm_positive_smul_sphere theta hr])
          _ = _ := by
            rw [integral_const, smul_eq_mul, AlphaZero.angularMeasure_mass_allN hN]
      calc
        _ = ∫ r in Ioi (0 : ℝ), (Ioc (0 : ℝ) R).indicator
            (fun r => AlphaZero.sphereCoefficient N * (r ^ (N - 1) * |U r| ^ beta)) r := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro r hr
          dsimp only
          rw [hrow r hr]
          by_cases hrR : r ≤ R
          · rw [Set.indicator_of_mem (s := Ioc (0 : ℝ) R) ⟨hr, hrR⟩]
            ring
          · rw [Set.indicator_of_notMem (s := Ioc (0 : ℝ) R) (fun h => hrR h.2),
              hz r (lt_of_not_ge hrR).le, abs_zero, Real.zero_rpow hbeta.ne']
            simp only [mul_zero]
        _ = _ := by
          rw [integral_indicator measurableSet_Ioc,
            Measure.restrict_restrict measurableSet_Ioc]
          have hset : Ioc (0 : ℝ) R ∩ Ioi (0 : ℝ) = Ioc (0 : ℝ) R := by
            ext r
            simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
            tauto
          rw [hset, integral_const_mul]
    refine ⟨hG, ?_⟩
    calc
      _ = ∫ r in Ioc (0 : ℝ) R, w r * |U r| ^ (beta - 1) := by
        rw [logRadialWeight, integral_withDensity_eq_integral_toReal_smul₀
          hwi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
          (Eventually.of_forall (fun r => ENNReal.ofReal_lt_top))]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [ENNReal.toReal_ofReal (hwn r hr), smul_eq_mul]
      _ = AlphaZero.sphereCoefficient N *
          ∫ r in Ioc (0 : ℝ) R, r ^ (N - 1) * |U r| ^ beta := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        simpa only [mul_assoc] using hpow r hr
      _ = localLq beta f := hpolar.symm
  have hmom2 := hmoment hR2 hU2 hp2 hz2 hm2
  let tg : ℝ → ℝ := fun r => tau (max 0 (min r R1))
  have hclip : ∀ r : ℝ, max 0 (min r R1) ∈ Icc (0 : ℝ) R1 := fun r =>
    ⟨le_max_left _ _, max_le hR1.le (min_le_right _ _)⟩
  have htgC : Continuous tg := ht.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const)) hclip
  have htgAE : tg =ᵐ[nu1] tau := by
    filter_upwards [hmem1] with r hr
    simp only [tg, min_eq_left hr.2, max_eq_right hr.1]
  have htgMap : Measure.map tg nu1 = nu2 :=
    (Measure.map_congr htgAE).trans
      (log_closed_transport_pushforward hN hb hd0).1
  have htg : MeasurePreserving tg nu1 nu2 := ⟨htgC.measurable, htgMap⟩
  have hmomTransport : localLq beta f2 = ∫ r, |U2 (tg r)| ^ (beta - 1) ∂nu1 := by
    rw [← hmom2.2]
    change (∫ r, |U2 r| ^ (beta - 1) ∂nu2) =
      ∫ r, |U2 (tg r)| ^ (beta - 1) ∂nu1
    rw [← htg.map_eq]
    exact integral_map htg.measurable.aemeasurable
      (htg.map_eq.symm ▸ hmom2.1.aestronglyMeasurable)
  let S : ℝ := AlphaZero.sphereCoefficient N
  let sigma : Measure (UnitSphere N) := ENNReal.ofReal S⁻¹ • angularMeasure N
  have hS : 0 < S := AlphaZero.sphereCoefficient_pos hN
  letI : IsFiniteMeasure sigma := by
    dsimp only [sigma]
    exact (angularMeasure N).smul_finite ENNReal.ofReal_ne_top
  have hsigmaReal : sigma.real univ = 1 := by
    dsimp only [sigma]
    rw [ measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hS.le),
      AlphaZero.angularMeasure_mass_allN hN, inv_mul_cancel₀ hS.ne']
  let k1 : Measure (Space N) := (lebesgue N).withDensity
    (fun x => ENNReal.ofReal (f1 x))
  let P : UnitSphere N × ℝ → Space N := fun p => p.2 • p.1.1
  have hP : MeasurePreserving P (sigma.prod nu1) k1 := by
    dsimp only [sigma]
    rw [ Measure.prod_smul_left]
    exact hn1.2.2
  let psi : Profile N := fun x => |U2 (tg ‖x‖)| ^ (beta - 1)
  have hpsiC : Continuous psi :=
    (hU2.comp_continuous (htgC.comp continuous_norm)
      (fun x => htb.mapsTo (hclip ‖x‖))).abs.rpow_const (fun x => Or.inr hb1.le)
  have hnn : ∀ x : Space N, 0 ≤ f1 x := by
    intro x
    by_cases hx : ‖x‖ < R1
    · exact (hp1 ‖x‖ ⟨norm_nonneg x, hx⟩).le
    · rw [show f1 x = 0 from hz1 ‖x‖ (le_of_not_gt hx)]
  have hpsiSupport : HasCompactSupport (fun x : Space N => f1 x * psi x) :=
    hf1.2.2.2.2.2.2.mul_right
  have hpsiWeighted : Integrable (fun x : Space N => f1 x * psi x) (lebesgue N) :=
    (hf1.2.2.2.2.2.1.mul hpsiC).integrable_of_hasCompactSupport hpsiSupport
  have hpsiK : Integrable psi k1 := by
    apply (integrable_withDensity_iff_integrable_smul₀'
      hf1.2.2.2.2.2.1.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))).mpr
    apply hpsiWeighted.congr
    exact Eventually.of_forall (fun x => by
      dsimp only
      rw [ENNReal.toReal_ofReal (hnn x), smul_eq_mul])
  have hpsiPull := hP.integrable_comp_of_integrable hpsiK
  have hrow : ∀ᵐ r ∂nu1,
      (∫ theta : UnitSphere N, psi (P (theta, r)) ∂sigma) =
        |U2 (tg r)| ^ (beta - 1) := by
    filter_upwards [(MeasureTheory.withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_Ioc)] with r hr
    calc
      _ = ∫ _theta : UnitSphere N, |U2 (tg r)| ^ (beta - 1) ∂sigma := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun theta => by
          change |U2 (tg ‖r • theta.1‖)| ^ (beta - 1) = _
          rw [norm_positive_smul_sphere theta hr.1])
      _ = _ := by rw [integral_const, smul_eq_mul, hsigmaReal, one_mul]
  have hlocal2 : localLq beta f2 = ∫ x, f1 x * psi x ∂lebesgue N := by
    calc
      _ = ∫ r, |U2 (tg r)| ^ (beta - 1) ∂nu1 := hmomTransport
      _ = ∫ r, (∫ theta : UnitSphere N, psi (P (theta, r)) ∂sigma) ∂nu1 :=
        (integral_congr_ae hrow).symm
      _ = ∫ p, psi (P p) ∂sigma.prod nu1 :=
        (integral_prod_symm _ hpsiPull).symm
      _ = ∫ x, psi x ∂k1 := by
        rw [← hP.map_eq]
        exact (integral_map hP.measurable.aemeasurable
          (hP.map_eq.symm ▸ hpsiK.aestronglyMeasurable)).symm
      _ = _ := by
        rw [integral_withDensity_eq_integral_toReal_smul₀
          hf1.2.2.2.2.2.1.measurable.ennreal_ofReal.aemeasurable
          (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => by
          dsimp only
          rw [ENNReal.toReal_ofReal (hnn x), smul_eq_mul])
  have hweightedIdentity : (fun x : Space N => f1 x * psi x) =
      (fun x => |f1 x| ^ beta * phi ‖x‖ ^ (1 - beta)) := by
    funext x
    by_cases hx : ‖x‖ < R1
    · have hr : ‖x‖ ∈ Icc (0 : ℝ) R1 := ⟨norm_nonneg x, hx.le⟩
      have hu : 0 < U1 ‖x‖ := hp1 ‖x‖ ⟨norm_nonneg x, hx⟩
      have hph : 0 < phi ‖x‖ := (hpos ‖x‖ hr).2.2
      have hUr : U2 (tau ‖x‖) = U1 ‖x‖ / phi ‖x‖ :=
        (eq_div_iff hph.ne').mpr (hrel ‖x‖ hr)
      change U1 ‖x‖ * |U2 (tg ‖x‖)| ^ (beta - 1) =
        |U1 ‖x‖| ^ beta * phi ‖x‖ ^ (1 - beta)
      rw [show tg ‖x‖ = tau ‖x‖ by
        simp only [tg, min_eq_left hx.le, max_eq_right (norm_nonneg x)], hUr,
        abs_of_nonneg (div_nonneg hu.le hph.le), abs_of_nonneg hu.le,
        Real.div_rpow hu.le hph.le (beta - 1),
        show 1 - beta = -(beta - 1) by ring,
        Real.rpow_neg hph.le, Real.rpow_sub hu (beta) 1, Real.rpow_one]
      field_simp [hu.ne', (Real.rpow_pos_of_pos hph (beta - 1)).ne']
    · have hz : f1 x = 0 := hz1 ‖x‖ (le_of_not_gt hx)
      simp only [hz, zero_mul, abs_zero, Real.zero_rpow hbeta.ne']
  have hpowI : Integrable (fun x : Space N => |f1 x| ^ beta) (lebesgue N) := by
    have h := hf1.2.2.1.integrable_norm_rpow (by positivity : ENNReal.ofReal beta ≠ 0)
      ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hbeta.le, Real.norm_eq_abs] using h
  have hweightedI : Integrable (fun x : Space N =>
      |f1 x| ^ beta * phi ‖x‖ ^ (1 - beta)) (lebesgue N) :=
    hweightedIdentity ▸ hpsiWeighted
  have hdiff : (fun x : Space N => |f1 x| ^ beta * (phi ‖x‖ ^ (1 - beta) - 1)) =
      (fun x => |f1 x| ^ beta * phi ‖x‖ ^ (1 - beta) - |f1 x| ^ beta) := by
    funext x
    ring
  have hdiffI : Integrable
      (fun x : Space N => |f1 x| ^ beta * (phi ‖x‖ ^ (1 - beta) - 1))
      (lebesgue N) := by
    rw [hdiff]
    exact hweightedI.sub hpowI
  refine ⟨hdiffI, ?_⟩
  rw [hdiff, integral_sub hweightedI hpowI, ← hweightedIdentity, ← hlocal2]
  rfl

private theorem log_one_dimensional_full_interval_tangent
    {R1 R2 a0 aR : ℝ} {U1 U2 : ℝ → ℝ}
    (hd : logClosedTransportData 1 R1 R2 a0 aR U1 U2) :
    let tau := radialMassTransport 1 R2 U1 U2
    let D := radialTransportSlope R1 a0 aR tau
    let T := logLineTransport R1 R2 aR tau
    let A := intervalLogJacobianPrimitive (fun s => D |s|)
    ∃ c : ℝ, 0 < c ∧
      (∀ t ∈ Icc (-R1) R1, HasDerivAt T (D |t|) t ∧ c ≤ D |t|) ∧
      (∀ x y : ℝ, x ∈ Icc (-R1) R1 → y ∈ Icc (-R1) R1 →
        x < y → (A y - A x) / (y - x) ≤
          Real.log (|T y - T x| / |y - x|)) := by
  classical
  let tau := radialMassTransport 1 R2 U1 U2
  let D := radialTransportSlope R1 a0 aR tau
  let T := logLineTransport R1 R2 aR tau
  change ∃ c : ℝ, 0 < c ∧
    (∀ t ∈ Icc (-R1) R1, HasDerivAt T (D |t|) t ∧ c ≤ D |t|) ∧
    (∀ x y : ℝ, x ∈ Icc (-R1) R1 → y ∈ Icc (-R1) R1 →
      x < y →
        (intervalLogJacobianPrimitive (fun s => D |s|) y -
          intervalLogJacobianPrimitive (fun s => D |s|) x) / (y - x) ≤
        Real.log (|T y - T x| / |y - x|))
  rcases hd with ⟨hR1, hR2, ha0, haR, hU1, hU2, hp1, hp2, hz1, hz2,
    hm1, hm2, ht0, htR, ht, htm, htb, hQ, hD, hphi, hjet,
    hpos, hbound, hrel, hmass, hxi0, hxi, hjensen⟩
  have htau0 : tau 0 = 0 := ht0
  have htauR : tau R1 = R2 := htR
  have hD0 : D 0 = a0 := by
    simp only [D, radialTransportSlope, if_pos rfl, if_true]
  have hDR : D R1 = aR := by
    simp only [D, radialTransportSlope, if_neg hR1.ne', if_pos rfl, if_true]
  have hTcore : ∀ t ∈ Icc (0 : ℝ) R1, T t = tau t := by
    intro t ht
    simp only [T, logLineTransport, abs_of_nonneg ht.1,
      if_pos ht.2, if_pos ht.1]
  have hTtail : ∀ t ∈ Ici R1, T t = R2 + aR * (t - R1) := by
    intro t ht
    have htnn : 0 ≤ t := hR1.le.trans ht
    by_cases heq : t = R1
    · subst t
      rw [hTcore R1 ⟨hR1.le, le_rfl⟩, htauR]
      ring
    · have hgt : R1 < t := lt_of_le_of_ne ht (Ne.symm heq)
      simp only [T, logLineTransport, abs_of_nonneg htnn,
        if_neg (not_le.mpr hgt), if_pos htnn]
  have hoddPos : ∀ t : ℝ, 0 ≤ t → T (-t) = -T t := by
    intro t ht
    by_cases heq : t = 0
    · subst t
      simp only [neg_zero, hTcore 0 ⟨le_rfl, hR1.le⟩, htau0, neg_zero]
    · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm heq)
      have hn : ¬0 ≤ -t := by linarith
      by_cases hs : |t| ≤ R1
      · simp only [T, logLineTransport, abs_neg, if_pos hs,
          if_pos ht, if_neg hn, neg_neg]
      · simp only [T, logLineTransport, abs_neg, if_neg hs,
          if_pos ht, if_neg hn, neg_neg]
  have hodd : ∀ t : ℝ, T (-t) = -T t := by
    intro t
    by_cases ht : 0 ≤ t
    · exact hoddPos t ht
    · have hh := hoddPos (-t) (neg_nonneg.mpr (le_of_not_ge ht))
      have hh' : T t = -T (-t) := by simpa only [neg_neg] using hh
      linarith
  have hoddFun : (fun t : ℝ => -T (-t)) = T := by
    funext t
    rw [hodd t, neg_neg]
  have hright0 : HasDerivWithinAt T a0 (Ici (0 : ℝ)) 0 := by
    have hs : HasDerivWithinAt T (D 0) (Icc (0 : ℝ) R1) 0 :=
      (hjet 0 ⟨le_rfl, hR1.le⟩).congr hTcore (hTcore 0 ⟨le_rfl, hR1.le⟩)
    rw [hD0] at hs
    apply hs.mono_of_mem_nhdsWithin
    change Ici (0 : ℝ) ∩ Iic R1 ∈ 𝓝[Ici (0 : ℝ)] (0 : ℝ)
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hR1))
  have hleft0 : HasDerivWithinAt T a0 (Iic (0 : ℝ)) 0 := by
    have hn : HasDerivWithinAt (fun t : ℝ => -t) (-1) (Iic (0 : ℝ)) 0 :=
      (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
    have hmap : MapsTo (fun t : ℝ => -t) (Iic (0 : ℝ)) (Ici (0 : ℝ)) := by
      intro t ht
      have htt : t ≤ 0 := ht
      change 0 ≤ -t
      exact neg_nonneg.mpr htt
    have hh : HasDerivWithinAt (fun t : ℝ => -T (-t)) a0 (Iic (0 : ℝ)) 0 := by
      have hraw :=
        (hright0.comp_of_eq (0 : ℝ) hn hmap (by simp only [neg_zero])).neg
      unfold HasDerivWithinAt HasDerivAtFilter at hraw ⊢
      refine HasFDerivAtFilter.of_isLittleOTVS ?_
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, Function.comp_def,
        Pi.neg_apply, smul_eq_mul, mul_neg_one, neg_neg] using hraw.isLittleOTVS
    rw [hoddFun] at hh
    exact hh
  have hzero : HasDerivAt T (D 0) 0 := by
    rw [hD0]
    have hh := hleft0.union hright0
    rw [Iic_union_Ici] at hh
    exact hh.hasDerivAt Filter.univ_mem
  have hleftR : HasDerivWithinAt T aR (Iic R1) R1 := by
    have hs : HasDerivWithinAt T (D R1) (Icc (0 : ℝ) R1) R1 :=
      (hjet R1 ⟨hR1.le, le_rfl⟩).congr hTcore
        (hTcore R1 ⟨hR1.le, le_rfl⟩)
    rw [hDR] at hs
    apply hs.mono_of_mem_nhdsWithin
    change Ici (0 : ℝ) ∩ Iic R1 ∈ 𝓝[Iic R1] R1
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hR1))
      self_mem_nhdsWithin
  have hrightR : HasDerivWithinAt T aR (Ici R1) R1 := by
    have hl : HasDerivAt (fun t : ℝ => R2 + aR * (t - R1)) aR R1 := by
      have hi := (hasDerivAt_id R1).sub (hasDerivAt_const R1 R1)
      have hm := HasDerivAt.const_mul aR hi
      have ha := (hasDerivAt_const R1 R2).add hm
      apply HasDerivAt.of_isLittleO
      simpa only [Pi.add_apply, Pi.sub_apply, id_eq, sub_zero, mul_one,
        zero_add] using ha.isLittleO
    have hRR : R1 ∈ Ici R1 := by
      change R1 ≤ R1
      exact le_rfl
    exact hl.hasDerivWithinAt.congr hTtail (hTtail R1 hRR)
  have hedge : HasDerivAt T (D R1) R1 := by
    rw [hDR]
    have hh := hleftR.union hrightR
    rw [Iic_union_Ici] at hh
    exact hh.hasDerivAt Filter.univ_mem
  have hpositiveJet : ∀ t ∈ Icc (0 : ℝ) R1, HasDerivAt T (D t) t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      exact hzero
    by_cases htR1 : t = R1
    · subst t
      exact hedge
    have hs : HasDerivWithinAt T (D t) (Icc (0 : ℝ) R1) t :=
      (hjet t ht).congr hTcore (hTcore t ht)
    exact hs.hasDerivAt (Icc_mem_nhds
      (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (lt_of_le_of_ne ht.2 htR1))
  have hall : ∀ t ∈ Icc (-R1) R1, HasDerivAt T (D |t|) t := by
    intro t ht
    by_cases htnn : 0 ≤ t
    · simpa only [abs_of_nonneg htnn] using hpositiveJet t ⟨htnn, ht.2⟩
    · have htn : t < 0 := lt_of_not_ge htnn
      have hminus : -t ∈ Icc (0 : ℝ) R1 := by
        constructor <;> linarith [ht.1]
      have hh := ((hpositiveJet (-t) hminus).comp (x := t) (hasDerivAt_neg t)).neg
      have hh' : HasDerivAt (fun t' : ℝ => -T (-t')) (D (-t)) t := by
        apply HasDerivAt.of_isLittleO
        simpa only [smul_eq_mul, Function.comp_def, Pi.neg_apply, mul_neg_one, neg_neg] using hh.isLittleO
      rw [hoddFun] at hh'
      simpa only [abs_of_neg htn] using hh'
  rcases hbound with ⟨lo, hi, hlo, hhi, hbounds⟩
  have habs : MapsTo (fun t : ℝ => |t|) (Icc (-R1) R1) (Icc (0 : ℝ) R1) := by
    intro t ht
    exact ⟨abs_nonneg t, abs_le.mpr ht⟩
  have hDc : ContinuousOn (fun t : ℝ => D |t|) (Icc (-R1) R1) :=
    hD.comp continuous_abs.continuousOn habs
  have hlower : ∀ t ∈ Icc (-R1) R1, lo ≤ D |t| :=
    fun t ht => (hbounds |t| (habs ht)).2.2.1
  refine ⟨lo, hlo, fun t ht => ⟨hall t ht, hlower t ht⟩, ?_⟩
  intro x y hx hy hxy
  exact interval_transport_log_tangent hR1 hlo hDc hall hlower hx hy hxy

private theorem log_angular_radial_tangent
    {N : ℕ} (hN : 2 ≤ N)
    {R1 R2 a0 aR : ℝ} {U1 U2 : ℝ → ℝ}
    (hd : logClosedTransportData N R1 R2 a0 aR U1 U2)
    {X : Space N → Space N} (hX : ContDiff ℝ 1 X)
    (hfield : ∀ x : Space N, ‖x‖ ≤ R1 →
      X x = (radialLogDivergencePrimitive N
        (radialTransportJacobian N R1 a0 aR
          (radialMassTransport N R2 U1 U2)) ‖x‖ / ‖x‖) • x)
    {e : Space N} (he : ‖e‖ = 1)
    {r s : ℝ} (hr : r ∈ Ioc (0 : ℝ) R1)
    (hs : s ∈ Ioc (0 : ℝ) R1) (hrs : r ≠ s) :
    let tau := radialMassTransport N R2 U1 U2
    let phi := radialTransportJacobian N R1 a0 aR tau
    let xi := radialLogDivergencePrimitive N phi
    let A : ℝ := (AlphaZero.sphereCoefficient N)⁻¹ *
      ∫ theta : UnitSphere N,
        logPairedTangent X (r • e, s • theta.1) ∂angularMeasure N
    HasDerivAt (fun t : ℝ =>
      angularLogShell N e (r + t * xi r) (s + t * xi s)) A 0 ∧
    A ≤ angularLogShell N e (tau r) (tau s) - angularLogShell N e r s := by
  classical
  letI : Fact (0 < N) := ⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) hN⟩
  letI : (lebesgue N).IsAddHaarMeasure := by
    change (volume : Measure (Space N)).IsAddHaarMeasure
    infer_instance
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by
    change IsFiniteMeasureOnCompacts (volume : Measure (Space N))
    infer_instance
  letI : IsFiniteMeasure (angularMeasure N) := by
    unfold angularMeasure
    infer_instance
  let tau := radialMassTransport N R2 U1 U2
  let phi := radialTransportJacobian N R1 a0 aR tau
  let xi := radialLogDivergencePrimitive N phi
  let A : ℝ := (AlphaZero.sphereCoefficient N)⁻¹ *
    ∫ theta : UnitSphere N,
      logPairedTangent X (r • e, s • theta.1) ∂angularMeasure N
  let rt : ℝ → ℝ := fun t => r + t * xi r
  let st : ℝ → ℝ := fun t => s + t * xi s
  let u : ℝ → ℝ := fun t => angularLogShell N e (rt t) (st t)
  change HasDerivAt u A 0 ∧
    A ≤ angularLogShell N e (tau r) (tau s) - angularLogShell N e r s
  rcases hd with ⟨hR1, hR2, ha0, haR, hU1, hU2, hp1, hp2, hz1, hz2,
    hm1, hm2, ht0, htR, ht, htm, htb, hQ, hD, hphi, hjet,
    hpos, hbound, hrel, hmass, hxi0, hxi, hjensen⟩
  have htnr : 0 < tau r := by
    have hh := htm ⟨le_rfl, hR1.le⟩ ⟨hr.1.le, hr.2⟩ hr.1
    simpa only [ht0] using hh
  have htns : 0 < tau s := by
    have hh := htm ⟨le_rfl, hR1.le⟩ ⟨hs.1.le, hs.2⟩ hs.1
    simpa only [ht0] using hh
  have hjr : xi r / r ≤ Real.log (tau r) - Real.log r := by
    have hh := hjensen r hr
    rw [Real.log_div htnr.ne' hr.1.ne'] at hh
    exact hh
  have hjs : xi s / s ≤ Real.log (tau s) - Real.log s := by
    have hh := hjensen s hs
    rw [Real.log_div htns.ne' hs.1.ne'] at hh
    exact hh
  let z : ℝ → UnitSphere N → Space N :=
    fun t theta => rt t • e - st t • theta.1
  let v : UnitSphere N → Space N :=
    fun theta => xi r • e - xi s • theta.1
  let F : ℝ → UnitSphere N → ℝ := fun t theta => Real.log ‖z t theta‖
  let G : ℝ → UnitSphere N → ℝ :=
    fun t theta => inner ℝ (z t theta) (v theta) / ‖z t theta‖ ^ 2
  let gap : ℝ := |r - s|
  let M : ℝ := |xi r| + |xi s|
  let eps : ℝ := gap / (2 * (M + 1))
  have hgap : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hrs)
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have heps : 0 < eps := div_pos hgap (by positivity)
  have htheta : ∀ theta : UnitSphere N, ‖theta.1‖ = 1 := by
    intro theta
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hnormr : ‖r • e‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, he, mul_one]
  have hnorms : ∀ theta : UnitSphere N, ‖s • theta.1‖ = s := by
    intro theta
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, htheta theta, mul_one]
  have hv : ∀ theta : UnitSphere N, ‖v theta‖ ≤ M := by
    intro theta
    calc
      ‖v theta‖ ≤ ‖xi r • e‖ + ‖xi s • theta.1‖ := norm_sub_le _ _
      _ = M := by
        simp only [norm_smul, Real.norm_eq_abs, he, htheta theta, mul_one, M]
  have hzline : ∀ t : ℝ, ∀ theta : UnitSphere N,
      z t theta = z 0 theta + t • v theta := by
    intro t theta
    dsimp only [z, rt, st, v]
    simp only [zero_mul, add_zero, add_smul, mul_smul, smul_sub, zero_smul]
    abel
  have hepsM : eps * M ≤ gap / 2 := by
    calc
      eps * M ≤ eps * (M + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) heps.le
      _ = gap / 2 := by
        dsimp [eps]
        field_simp [ne_of_gt (show 0 < M + 1 by linarith)]
  have hzlower : ∀ theta : UnitSphere N, ∀ t ∈ Ioo (-eps) eps,
      gap / 2 ≤ ‖z t theta‖ := by
    intro theta t ht
    have hpert : ‖t • v theta‖ ≤ gap / 2 := by
      calc
        ‖t • v theta‖ = |t| * ‖v theta‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * M := mul_le_mul_of_nonneg_left (hv theta) (abs_nonneg t)
        _ ≤ eps * M :=
          mul_le_mul_of_nonneg_right (abs_lt.mpr ht).le hM
        _ ≤ gap / 2 := hepsM
    have hbase : gap ≤ ‖z 0 theta‖ := by
      simpa only [z, rt, st, zero_mul, add_zero, hnormr, hnorms theta, gap] using
        abs_norm_sub_norm_le (r • e) (s • theta.1)
    have htri : ‖z 0 theta‖ ≤ ‖z t theta‖ + ‖t • v theta‖ := by
      have heq : z 0 theta = z t theta - t • v theta :=
        eq_sub_iff_add_eq.mpr (hzline t theta).symm
      rw [heq]
      exact norm_sub_le _ _
    linarith
  have hzpos : ∀ theta : UnitSphere N, ∀ t ∈ Ioo (-eps) eps,
      0 < ‖z t theta‖ := fun theta t ht =>
    (half_pos hgap).trans_le (hzlower theta t ht)
  have hrtJet : ∀ t : ℝ, HasDerivAt rt (xi r) t := by
    intro t
    have hh := (hasDerivAt_const t r).add
      ((hasDerivAt_id t).mul_const (xi r))
    apply HasDerivAt.of_isLittleO
    simpa only [Pi.add_apply, id_eq, zero_add, one_mul, rt] using hh.isLittleO
  have hstJet : ∀ t : ℝ, HasDerivAt st (xi s) t := by
    intro t
    have hh := (hasDerivAt_const t s).add
      ((hasDerivAt_id t).mul_const (xi s))
    apply HasDerivAt.of_isLittleO
    simpa only [Pi.add_apply, id_eq, zero_add, one_mul, st] using hh.isLittleO
  have hrowJet : ∀ theta : UnitSphere N, ∀ t ∈ Ioo (-eps) eps,
      HasDerivAt (fun t' : ℝ => F t' theta) (G t theta) t := by
    intro theta t ht
    have hzJet : HasDerivAt (fun t' : ℝ => z t' theta) (v theta) t := by
      exact ((hrtJet t).smul_const e).sub ((hstJet t).smul_const theta.1)
    have hsq := hzJet.norm_sq
    have hlog := hsq.log (pow_ne_zero 2 (hzpos theta t ht).ne')
    have hhalf := HasDerivAt.const_mul (1 / 2 : ℝ) hlog
    have hfun : (fun t' : ℝ => (1 / 2 : ℝ) * Real.log (‖z t' theta‖ ^ 2)) =
        (fun t' : ℝ => F t' theta) := by
      funext t'
      rw [Real.log_pow]
      dsimp [F]
      ring
    have hvalue : (1 / 2 : ℝ) *
        ((2 * inner ℝ (z t theta) (v theta)) / ‖z t theta‖ ^ 2) = G t theta := by
      dsimp [G]
      ring
    rw [hfun, hvalue] at hhalf
    exact hhalf
  have hGbound : ∀ theta : UnitSphere N, ∀ t ∈ Ioo (-eps) eps,
      ‖G t theta‖ ≤ 2 * M / gap := by
    intro theta t ht
    have hzp := hzpos theta t ht
    have hnum : |inner ℝ (z t theta) (v theta)| ≤ ‖z t theta‖ * M :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hv theta) (norm_nonneg _))
    calc
      ‖G t theta‖ = |inner ℝ (z t theta) (v theta)| / ‖z t theta‖ ^ 2 := by
        change |inner ℝ (z t theta) (v theta) / ‖z t theta‖ ^ 2| =
          |inner ℝ (z t theta) (v theta)| / ‖z t theta‖ ^ 2
        rw [abs_div, abs_of_nonneg (sq_nonneg (‖z t theta‖))]
      _ ≤ (‖z t theta‖ * M) / ‖z t theta‖ ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = M / ‖z t theta‖ := by field_simp [hzp.ne']
      _ ≤ M / (gap / 2) :=
        div_le_div_of_nonneg_left hM (half_pos hgap) (hzlower theta t ht)
      _ = 2 * M / gap := by ring
  have hzeroMem : (0 : ℝ) ∈ Ioo (-eps) eps := ⟨by linarith, heps⟩
  have hFc : ∀ t ∈ Ioo (-eps) eps, Continuous (F t) := by
    intro t ht
    have hzc : Continuous (z t) := by dsimp [z]; fun_prop
    exact hzc.norm.log (fun theta => (hzpos theta t ht).ne')
  have hGc : Continuous (G 0) := by
    have hzc : Continuous (z 0) := by dsimp [z]; fun_prop
    have hvc : Continuous v := by dsimp [v]; fun_prop
    exact (hzc.inner hvc).div (hzc.norm.pow 2)
      (fun theta => pow_ne_zero 2 (hzpos theta 0 hzeroMem).ne')
  have hFmeas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (angularMeasure N) := by
    filter_upwards [Ioo_mem_nhds (by linarith : -eps < (0 : ℝ)) heps] with t ht
    exact (hFc t ht).aestronglyMeasurable
  have hFint : Integrable (F 0) (angularMeasure N) := by
    simpa only [F, z, rt, st, zero_mul, add_zero] using
      angularLogShell_row_integrable_all hN he hr.1 hs.1
  have hboundInt : Integrable (fun _ : UnitSphere N => 2 * M / gap)
      (angularMeasure N) := integrable_const _
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (μ := angularMeasure N)
    (bound := fun _ : UnitSphere N => 2 * M / gap) (s := Ioo (-eps) eps)
    (Ioo_mem_nhds (by linarith : -eps < (0 : ℝ)) heps)
    hFmeas hFint hGc.aestronglyMeasurable
    (Filter.Eventually.of_forall hGbound) hboundInt
    (Filter.Eventually.of_forall hrowJet)
  have hXr : X (r • e) = xi r • e := by
    have hball : ‖r • e‖ ≤ R1 := by rw [hnormr]; exact hr.2
    calc
      X (r • e) = (xi r / r) • (r • e) := by
        simpa only [hnormr] using hfield (r • e) hball
      _ = xi r • e := by rw [smul_smul, div_mul_cancel₀ _ hr.1.ne']
  have hXs : ∀ theta : UnitSphere N, X (s • theta.1) = xi s • theta.1 := by
    intro theta
    have hball : ‖s • theta.1‖ ≤ R1 := by rw [hnorms theta]; exact hs.2
    calc
      X (s • theta.1) = (xi s / s) • (s • theta.1) := by
        simpa only [hnorms theta] using hfield (s • theta.1) hball
      _ = xi s • theta.1 := by rw [smul_smul, div_mul_cancel₀ _ hs.1.ne']
  have hGzero : ∀ theta : UnitSphere N,
      G 0 theta = logPairedTangent X (r • e, s • theta.1) := by
    intro theta
    simp only [G, z, rt, st, v, zero_mul, add_zero, logPairedTangent, hXr, hXs theta]
  have hAvalue : (AlphaZero.sphereCoefficient N)⁻¹ *
      (∫ theta : UnitSphere N, G 0 theta ∂angularMeasure N) = A := by
    apply congrArg (fun q : ℝ => (AlphaZero.sphereCoefficient N)⁻¹ * q)
    exact integral_congr_ae (Filter.Eventually.of_forall hGzero)
  have huJet : HasDerivAt u A 0 := by
    have hh := HasDerivAt.const_mul (AlphaZero.sphereCoefficient N)⁻¹ hint.2
    rw [hAvalue] at hh
    change HasDerivAt u A 0 at hh
    exact hh
  have hrtLim : Tendsto rt (𝓝 (0 : ℝ)) (𝓝 r) := by
    simpa only [rt, zero_mul, add_zero] using (hrtJet 0).continuousAt.tendsto
  have hstLim : Tendsto st (𝓝 (0 : ℝ)) (𝓝 s) := by
    simpa only [st, zero_mul, add_zero] using (hstJet 0).continuousAt.tendsto
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < rt t ∧ 0 < st t ∧ rt t ≠ st t := by
    filter_upwards [hrtLim.eventually_const_lt hr.1,
      hstLim.eventually_const_lt hs.1,
      (hrtLim.sub hstLim).eventually_ne (sub_ne_zero.mpr hrs)] with t htr hts htne
    exact ⟨htr, hts, sub_ne_zero.mp htne⟩
  have hlogrJet : HasDerivAt (fun t : ℝ => Real.log (rt t)) (xi r / r) 0 := by
    have hr0 : rt 0 ≠ 0 := by
      simpa only [smul_eq_mul, rt, zero_mul, add_zero] using hr.1.ne'
    apply HasDerivAt.of_isLittleO
    simpa only [smul_eq_mul, rt, zero_mul, add_zero] using ((hrtJet 0).log hr0).isLittleO
  have hlogsJet : HasDerivAt (fun t : ℝ => Real.log (st t)) (xi s / s) 0 := by
    have hs0 : st 0 ≠ 0 := by
      simpa only [smul_eq_mul, st, zero_mul, add_zero] using hs.1.ne'
    apply HasDerivAt.of_isLittleO
    simpa only [smul_eq_mul, st, zero_mul, add_zero] using ((hstJet 0).log hs0).isLittleO
  refine ⟨huJet, ?_⟩
  by_cases hNtwo : N = 2
  · subst N
    by_cases hsr : s < r
    · have hnearOrder : ∀ᶠ t in 𝓝 (0 : ℝ), st t < rt t := by
        filter_upwards [(hrtLim.sub hstLim).eventually_const_lt (sub_pos.mpr hsr)] with t ht
        exact sub_pos.mp ht
      have hueq : u =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => Real.log (rt t)) := by
        filter_upwards [hnear, hnearOrder] with t ht horder
        have hh := angularLogCost_two_dimensions_all he (Real.log (rt t)) (Real.log (st t))
        have hl := (Real.log_lt_log ht.2.1 horder).le
        simpa only [u, angularLogCost, Real.exp_log ht.1, Real.exp_log ht.2.1,
          max_eq_left hl] using hh
      have hAj : A = xi r / r := huJet.unique (hlogrJet.congr_of_eventuallyEq hueq)
      have hj := angularLogCost_two_dimensions_tangent he
        (Real.log r) (Real.log s) (Real.log (tau r)) (Real.log (tau s))
      have hl := Real.log_lt_log hs.1 hsr
      simp only [if_pos hl, one_mul, zero_mul, add_zero, angularLogCost,
        Real.exp_log hr.1, Real.exp_log hs.1, Real.exp_log htnr, Real.exp_log htns] at hj
      rw [hAj]
      linarith
    · have hrs' : r < s := lt_of_le_of_ne (le_of_not_gt hsr) hrs
      have hnearOrder : ∀ᶠ t in 𝓝 (0 : ℝ), rt t < st t := by
        filter_upwards [(hstLim.sub hrtLim).eventually_const_lt (sub_pos.mpr hrs')] with t ht
        exact sub_pos.mp ht
      have hueq : u =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => Real.log (st t)) := by
        filter_upwards [hnear, hnearOrder] with t ht horder
        have hh := angularLogCost_two_dimensions_all he (Real.log (rt t)) (Real.log (st t))
        have hl := (Real.log_lt_log ht.1 horder).le
        simpa only [u, angularLogCost, Real.exp_log ht.1, Real.exp_log ht.2.1,
          max_eq_right hl] using hh
      have hAj : A = xi s / s := huJet.unique (hlogsJet.congr_of_eventuallyEq hueq)
      have hj := angularLogCost_two_dimensions_tangent he
        (Real.log r) (Real.log s) (Real.log (tau r)) (Real.log (tau s))
      have hl : ¬Real.log s < Real.log r := not_lt.mpr
        (Real.log_lt_log hr.1 hrs').le
      simp only [if_neg hl, one_mul, zero_mul, add_zero, zero_add, angularLogCost,
        Real.exp_log hr.1, Real.exp_log hs.1, Real.exp_log htnr, Real.exp_log htns] at hj
      rw [hAj]
      linarith
  · have hNthree : 3 ≤ N := by omega
    let g : ℝ → ℝ := fun a => angularLogCost N e a 0
    let d : ℝ := deriv g (Real.log r - Real.log s)
    have hgb := (angularLogCost_deriv_bounds_mono hNthree he).1
      (Real.log r - Real.log s)
    have hd0 : 0 ≤ d := hgb.1
    have hd1 : 0 ≤ 1 - d := sub_nonneg.mpr hgb.2
    have hgJet : HasDerivAt g d (Real.log r - Real.log s) := by
      have hh := angularLogCost_hasDerivAt_all hNthree he (Real.log r - Real.log s)
      have hv : d = angularCurvatureSlope ((N : ℝ) / 2 - 1) (Real.log r - Real.log s) :=
        hh.deriv
      rw [← hv] at hh
      exact hh
    have hlogDiff : HasDerivAt
        (fun t : ℝ => Real.log (rt t) - Real.log (st t))
        (xi r / r - xi s / s) 0 := by
      apply HasDerivAt.of_isLittleO
      simpa only [smul_eq_mul, Pi.sub_apply] using (hlogrJet.sub hlogsJet).isLittleO
    have hbase : Real.log r - Real.log s =
        (fun t : ℝ => Real.log (rt t) - Real.log (st t)) 0 := by
      simp only [rt, st, zero_mul, add_zero]
    have hchain := (hgJet.comp_of_eq (x := (0 : ℝ)) hlogDiff hbase).add hlogsJet
    have hvalue : d * (xi r / r - xi s / s) + xi s / s =
        d * (xi r / r) + (1 - d) * (xi s / s) := by ring
    have hfun : (g ∘ (fun t : ℝ => Real.log (rt t) - Real.log (st t))) +
        (fun t : ℝ => Real.log (st t)) =
        (fun t : ℝ => g (Real.log (rt t) - Real.log (st t)) + Real.log (st t)) := rfl
    rw [hvalue, hfun] at hchain
    have hueq : u =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => g (Real.log (rt t) - Real.log (st t)) + Real.log (st t)) := by
      filter_upwards [hnear] with t ht
      have hlogsNe : Real.log (rt t) ≠ Real.log (st t) := by
        intro heq
        exact ht.2.2 (Real.log_injOn_pos ht.1 ht.2.1 heq)
      have hh := angularLogCost_translate (by omega : 1 ≤ N) he hlogsNe
        (-Real.log (st t))
      have hz : Real.log (st t) + -Real.log (st t) = 0 := by ring
      rw [hz] at hh
      have hu : u t = angularLogCost N e (Real.log (rt t)) (Real.log (st t)) := by
        simp only [u, angularLogCost, Real.exp_log ht.1, Real.exp_log ht.2.1]
      dsimp only [g]
      rw [hu]
      have hh' : angularLogCost N e (Real.log (rt t) - Real.log (st t)) 0 =
          -Real.log (st t) + angularLogCost N e (Real.log (rt t)) (Real.log (st t)) := by
        simpa only [sub_eq_add_neg] using hh
      linarith only [hh']
    have hAj : A = d * (xi r / r) + (1 - d) * (xi s / s) :=
      huJet.unique (hchain.congr_of_eventuallyEq hueq)
    have hj := angularLogCost_tangent hNthree he
      (Real.log r) (Real.log s) (Real.log (tau r)) (Real.log (tau s))
    change angularLogCost N e (Real.log r) (Real.log s) +
      d * (Real.log (tau r) - Real.log r) +
      (1 - d) * (Real.log (tau s) - Real.log s) ≤
      angularLogCost N e (Real.log (tau r)) (Real.log (tau s)) at hj
    simp only [angularLogCost, Real.exp_log hr.1, Real.exp_log hs.1,
      Real.exp_log htnr, Real.exp_log htns] at hj
    have hlinear := add_le_add (mul_le_mul_of_nonneg_left hjr hd0)
      (mul_le_mul_of_nonneg_left hjs hd1)
    rw [hAj]
    linarith

set_option maxHeartbeats 800000 in
private theorem log_closed_transport_pair_tangent
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta)
    {R1 R2 a0 aR : ℝ} {U1 U2 : ℝ → ℝ}
    (hd : logClosedTransportData N R1 R2 a0 aR U1 U2)
    (hclass : DensityClass N beta (logRadialDensity N U1))
    {X : Space N → Space N} (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X)
    (hfield : ∀ x : Space N, ‖x‖ ≤ R1 →
      X x = (radialLogDivergencePrimitive N
        (radialTransportJacobian N R1 a0 aR
          (radialMassTransport N R2 U1 U2)) ‖x‖ / ‖x‖) • x) :
    let f1 := logRadialDensity N U1
    let f2 := logRadialDensity N U2
    Integrable (fun z : Space N × Space N =>
      logPairedTangent X z * f1 z.1 * f1 z.2)
      ((lebesgue N).prod (lebesgue N)) ∧
    (∫ z, logPairedTangent X z * f1 z.1 * f1 z.2
      ∂((lebesgue N).prod (lebesgue N))) ≤
        logPairEnergy f1 - logPairEnergy f2 := by
  have hd0 := hd
  letI : Fact (0 < N) := ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  letI : SigmaFinite (lebesgue N) := by
    change SigmaFinite (volume : Measure (Space N))
    infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by
    change (volume : Measure (Space N)).IsAddHaarMeasure
    infer_instance
  letI : IsFiniteMeasure (angularMeasure N) := by
    dsimp only [angularMeasure]
    infer_instance
  let f1 : Profile N := logRadialDensity N U1
  let f2 : Profile N := logRadialDensity N U2
  let tau : ℝ → ℝ := radialMassTransport N R2 U1 U2
  let phi : ℝ → ℝ := radialTransportJacobian N R1 a0 aR tau
  let xi : ℝ → ℝ := radialLogDivergencePrimitive N phi
  let T : Space N → Space N := logRadialSpaceTransport N a0 tau
  rcases hd with ⟨hR1, hR2, ha0, haR, hU1, hU2, hp1, hp2,
    hz1, hz2, hm1, hm2, ht0, htR, ht, htm, htb, hQ, hD, hphi,
    hjet, hpos, hbound, hrel, hmass, hxi0, hxi, hjensen⟩
  have hf1 := log_radial_profile_data hN hb hR1 hU1 hp1 hz1 hm1
  have hf2 := log_radial_profile_data hN hb hR2 hU2 hp2 hz2 hm2
  have hTangent := (hclass.logSpatialPair_hasDerivAt_zero hN hb
    hf1.2.2.2.2.1 hX hc).1
  have hpush := log_closed_transport_pushforward hN hb hd0
  have hnn : ∀ x : Space N, 0 ≤ f1 x := by
    intro x
    by_cases hx : ‖x‖ < R1
    · exact (hp1 ‖x‖ ⟨norm_nonneg x, hx⟩).le
    · rw [show f1 x = 0 from hz1 ‖x‖ (le_of_not_gt hx)]
  refine ⟨hTangent, ?_⟩
  rcases Nat.eq_or_lt_of_le hN with hN1 | hN2
  · subst N
    let e : Space 1 := EuclideanSpace.single (0 : Fin 1) 1
    have he : ‖e‖ = 1 := by simp only [e, EuclideanSpace.single, PiLp.norm_single, norm_one]
    have hcoord : ∀ x : Space 1, x = x (0 : Fin 1) • e := by
      intro x
      ext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      simp only [e, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
        if_pos rfl, if_true, smul_eq_mul, mul_one]
    have hnorm : ∀ x : Space 1, ‖x‖ = |x (0 : Fin 1)| := by
      intro x
      calc
        ‖x‖ = ‖x (0 : Fin 1) • e‖ := congrArg norm (hcoord x)
        _ = |x (0 : Fin 1)| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    let D : ℝ → ℝ := radialTransportSlope R1 a0 aR tau
    let L : ℝ → ℝ := logLineTransport R1 R2 aR tau
    let A : ℝ → ℝ := intervalLogJacobianPrimitive (fun s => D |s|)
    obtain ⟨c, hcpos, hLjet, hinterval⟩ := log_one_dimensional_full_interval_tangent hd0
    have hLm : StrictMonoOn L (Icc (-R1) R1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro s hs
        exact (hLjet s hs).1.continuousAt.continuousWithinAt
      · intro s hs
        have hs' : s ∈ Icc (-R1) R1 := interior_subset hs
        rw [(hLjet s hs').1.deriv]
        exact hcpos.trans_le (hLjet s hs').2
    have hphiD : phi = D := by
      funext s
      simp only [phi, radialTransportJacobian, Nat.sub_self, pow_zero, one_mul, D]
    have hApos : ∀ s : ℝ, 0 ≤ s → A s = xi s := by
      intro s hs
      by_cases hs0 : s = 0
      · simp only [hs0, A, intervalLogJacobianPrimitive,
          intervalIntegral.integral_same, xi, radialLogDivergencePrimitive, if_pos rfl, if_true]
      · change (∫ u : ℝ in (0 : ℝ)..s, Real.log (D |u|)) = xi s
        simp only [xi, radialLogDivergencePrimitive, hs0, if_false,
          Nat.sub_self, pow_zero, div_one, hphiD]
        apply intervalIntegral.integral_congr
        intro u hu
        have huIcc : u ∈ Icc (0 : ℝ) s := by
          simpa only [uIcc_of_le hs] using hu
        have hu0 : 0 ≤ u := huIcc.1
        dsimp only
        rw [abs_of_nonneg hu0, mul_one]
    have hAodd : ∀ s : ℝ, A (-s) = -A s := by
      intro s
      change (∫ u : ℝ in (0 : ℝ)..(-s), Real.log (D |u|)) =
        -(∫ u : ℝ in (0 : ℝ)..s, Real.log (D |u|))
      have hneg : (∫ u : ℝ in (0 : ℝ)..s, Real.log (D |-u|)) =
          ∫ u : ℝ in (-s)..(0 : ℝ), Real.log (D |u|) := by
        simpa only [neg_zero] using
          (intervalIntegral.integral_comp_neg (f := fun u : ℝ => Real.log (D |u|))
            (a := (0 : ℝ)) (b := s))
      calc
        _ = -(∫ u : ℝ in (-s)..(0 : ℝ), Real.log (D |u|)) := by
          rw [intervalIntegral.integral_symm]
        _ = -(∫ u : ℝ in (0 : ℝ)..s, Real.log (D |-u|)) := congrArg Neg.neg hneg.symm
        _ = _ := by simp only [abs_neg]
    have hXcoord : ∀ x : Space 1, ‖x‖ ≤ R1 → X x = A (x (0 : Fin 1)) • e := by
      intro x hx
      let s : ℝ := x (0 : Fin 1)
      have hscalar : xi |s| / |s| * s = A s := by
        by_cases hs : 0 ≤ s
        · rw [abs_of_nonneg hs, hApos s hs]
          by_cases hs0 : s = 0
          · have hxiZero : xi (0 : ℝ) = 0 := hxi0
            simp only [hs0, hxiZero, div_zero, zero_mul]
          · exact div_mul_cancel₀ _ hs0
        · have hsneg : s < 0 := lt_of_not_ge hs
          rw [abs_of_neg hsneg, ← hApos (-s) (neg_nonneg.mpr hsneg.le)]
          have hA := hAodd (-s)
          simp only [neg_neg] at hA
          rw [hA]
          field_simp [hsneg.ne]
      have hfield' : X x = (xi ‖x‖ / ‖x‖) • x := hfield x hx
      calc
        X x = (xi ‖x‖ / ‖x‖) • x := hfield'
        _ = (xi |s| / |s|) • x := by rw [hnorm x]
        _ = (xi |s| / |s|) • (s • e) :=
          congrArg (fun y : Space 1 => (xi |s| / |s|) • y) (hcoord x)
        _ = (xi |s| / |s| * s) • e := smul_smul _ _ _
        _ = A s • e := congrArg (fun t : ℝ => t • e) hscalar
    have hTcoord : ∀ x : Space 1, ‖x‖ ≤ R1 → T x = L (x (0 : Fin 1)) • e := by
      intro x hx
      let s : ℝ := x (0 : Fin 1)
      have habs : |s| ≤ R1 := by simpa only [s, ← hnorm x] using hx
      have hscalar : radialTransportRatio a0 tau |s| * s = L s := by
        by_cases hs0 : s = 0
        · have htZero : tau (0 : ℝ) = 0 := ht0
          simp only [hs0, radialTransportRatio, if_pos rfl, if_true, mul_zero,
            L, logLineTransport, abs_zero, hR1.le, htZero, le_refl, if_pos]
        · by_cases hs : 0 ≤ s
          · rw [radialTransportRatio, if_neg (abs_ne_zero.mpr hs0),
              abs_of_nonneg hs, div_mul_cancel₀ _ hs0]
            simp only [L, logLineTransport, habs, hs, if_true]
          · have hsneg : s < 0 := lt_of_not_ge hs
            rw [radialTransportRatio, if_neg (abs_ne_zero.mpr hs0), abs_of_neg hsneg]
            simp only [L, logLineTransport, habs, hs, if_true, if_false]
            field_simp [hs0]
      calc
        T x = radialTransportRatio a0 tau ‖x‖ • x := rfl
        _ = radialTransportRatio a0 tau |s| • x := by rw [hnorm x]
        _ = radialTransportRatio a0 tau |s| • (s • e) :=
          congrArg (fun y : Space 1 => radialTransportRatio a0 tau |s| • y) (hcoord x)
        _ = (radialTransportRatio a0 tau |s| * s) • e := smul_smul _ _ _
        _ = L s • e := congrArg (fun t : ℝ => t • e) hscalar
    have hpoint : ∀ z : Space 1 × Space 1,
        logPairedTangent X z * f1 z.1 * f1 z.2 ≤
          (-Real.log ‖z.1 - z.2‖ * f1 z.1 * f1 z.2) -
          (-Real.log ‖T z.1 - T z.2‖ * f1 z.1 * f1 z.2) := by
      intro z
      by_cases hx : ‖z.1‖ ≤ R1
      · by_cases hy : ‖z.2‖ ≤ R1
        · let a : ℝ := z.1 (0 : Fin 1)
          let b : ℝ := z.2 (0 : Fin 1)
          have ha : a ∈ Icc (-R1) R1 := by
            have h := hx
            rw [hnorm] at h
            exact abs_le.mp h
          have hb' : b ∈ Icc (-R1) R1 := by
            have h := hy
            rw [hnorm] at h
            exact abs_le.mp h
          have hnxy : ‖z.1 - z.2‖ = |a - b| := by
            rw [hcoord z.1, hcoord z.2, ← sub_smul, norm_smul, he, mul_one,
              Real.norm_eq_abs]
          have hnT : ‖T z.1 - T z.2‖ = |L a - L b| := by
            rw [hTcoord z.1 hx, hTcoord z.2 hy, ← sub_smul, norm_smul, he,
              mul_one, Real.norm_eq_abs]
          by_cases hab : a = b
          · have hxy : z.1 = z.2 := by rw [hcoord z.1, hcoord z.2]; exact congrArg (· • e) hab
            simp only [hxy, logPairedTangent, sub_self, inner_zero_left, norm_zero,
              zero_pow (by decide : 2 ≠ 0), zero_div, Real.log_zero, neg_zero,
              zero_mul]
            exact le_rfl
          · have hLab : L a ≠ L b := fun h => hab (hLm.injOn ha hb' h)
            have htangent : logPairedTangent X z = (A a - A b) / (a - b) := by
              have hzD : z.1 - z.2 = (a - b) • e := by
                calc
                  z.1 - z.2 = a • e - b • e := congrArg₂ (· - ·) (hcoord z.1) (hcoord z.2)
                  _ = (a - b) • e := (sub_smul a b e).symm
              have hXD : X z.1 - X z.2 = (A a - A b) • e := by
                calc
                  X z.1 - X z.2 = A a • e - A b • e :=
                    congrArg₂ (· - ·) (hXcoord z.1 hx) (hXcoord z.2 hy)
                  _ = (A a - A b) • e := (sub_smul (A a) (A b) e).symm
              change inner ℝ (z.1 - z.2) (X z.1 - X z.2) / ‖z.1 - z.2‖ ^ 2 =
                (A a - A b) / (a - b)
              rw [hzD, hXD, real_inner_smul_left, real_inner_smul_right,
                real_inner_self_eq_norm_sq, he, norm_smul, he, mul_one, Real.norm_eq_abs]
              rw [sq_abs]
              field_simp [sub_ne_zero.mpr hab]
            have hreal : (A a - A b) / (a - b) ≤ Real.log (|L a - L b| / |a - b|) := by
              rcases lt_or_gt_of_ne hab with hablt | habgt
              · have h : (A b - A a) / (b - a) ≤ Real.log (|L b - L a| / |b - a|) :=
                  hinterval a b ha hb' hablt
                have hAneg : A a - A b = -(A b - A a) := by ring
                have habneg : a - b = -(b - a) := by ring
                have hLneg : L a - L b = -(L b - L a) := by ring
                rw [hAneg, habneg, hLneg, neg_div_neg_eq, abs_neg, abs_neg]
                exact h
              · exact hinterval b a hb' ha habgt
            have hlog : Real.log (|L a - L b| / |a - b|) =
                Real.log ‖T z.1 - T z.2‖ - Real.log ‖z.1 - z.2‖ := by
              rw [hnT, hnxy, Real.log_div (abs_ne_zero.mpr (sub_ne_zero.mpr hLab))
                (abs_ne_zero.mpr (sub_ne_zero.mpr hab))]
            have hbound : logPairedTangent X z ≤
                Real.log ‖T z.1 - T z.2‖ - Real.log ‖z.1 - z.2‖ := by
              rw [htangent]
              exact hreal.trans_eq hlog
            have hmul := mul_le_mul_of_nonneg_right hbound
              (mul_nonneg (hnn z.1) (hnn z.2))
            nlinarith only [hmul]
        · rw [show f1 z.2 = 0 from hz1 ‖z.2‖ (lt_of_not_ge hy).le]
          simp only [mul_zero, sub_self, le_refl]
      · rw [show f1 z.1 = 0 from hz1 ‖z.1‖ (lt_of_not_ge hx).le]
        simp only [mul_zero, zero_mul, sub_self, le_refl]
    have hraw1 := (log_pair_data hN hb hf1.1 hf1.2.1 hf1.2.2.1
      hf1.2.2.2.1 hf1.2.2.2.2.1).1
    have hrawLiteral : Integrable (fun z : Space 1 × Space 1 =>
        -Real.log ‖z.1 - z.2‖ * f1 z.1 * f1 z.2)
        ((lebesgue 1).prod (lebesgue 1)) := by
      apply hraw1.congr
      exact Eventually.of_forall (fun z => by
        dsimp only [AlphaZero.pairIntegrand]
        ring)
    have hpushLiteral : Integrable (fun z : Space 1 × Space 1 =>
        -Real.log ‖T z.1 - T z.2‖ * f1 z.1 * f1 z.2)
        ((lebesgue 1).prod (lebesgue 1)) := hpush.2.1
    have hDiff : Integrable (fun z : Space 1 × Space 1 =>
        -Real.log ‖z.1 - z.2‖ * f1 z.1 * f1 z.2 -
          (-Real.log ‖T z.1 - T z.2‖ * f1 z.1 * f1 z.2))
        ((lebesgue 1).prod (lebesgue 1)) := by
      exact hrawLiteral.sub' hpushLiteral
    have hi := integral_mono_ae hTangent hDiff (Eventually.of_forall hpoint)
    have hDiffValue :
        (∫ z : Space 1 × Space 1, -Real.log ‖z.1 - z.2‖ * f1 z.1 * f1 z.2 -
          (-Real.log ‖T z.1 - T z.2‖ * f1 z.1 * f1 z.2)
          ∂((lebesgue 1).prod (lebesgue 1))) =
          logPairEnergy f1 - logPairEnergy f2 := by
      have hrawValue : (∫ z : Space 1 × Space 1,
          -Real.log ‖z.1 - z.2‖ * f1 z.1 * f1 z.2
          ∂((lebesgue 1).prod (lebesgue 1))) = logPairEnergy f1 := by
        unfold logPairEnergy AlphaZero.pairEnergy
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => by
          dsimp only [AlphaZero.pairIntegrand]
          ring)
      calc
        _ = (∫ z : Space 1 × Space 1, -Real.log ‖z.1 - z.2‖ * f1 z.1 * f1 z.2
              ∂((lebesgue 1).prod (lebesgue 1))) -
            (∫ z : Space 1 × Space 1, -Real.log ‖T z.1 - T z.2‖ * f1 z.1 * f1 z.2
              ∂((lebesgue 1).prod (lebesgue 1))) := by
          simpa only [Pi.sub_apply] using integral_sub hrawLiteral hpushLiteral
        _ = _ := by rw [hrawValue, ← hpush.2.2]
    rw [hDiffValue] at hi
    exact hi
  · have hN2' : 2 ≤ N := hN2
    let e : Space N := EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩ 1
    have he : ‖e‖ = 1 := by simp only [e, EuclideanSpace.single, PiLp.norm_single, norm_one]
    let nu1 : Measure ℝ := logRadialWeight N R1 U1
    let nu2 : Measure ℝ := logRadialWeight N R2 U2
    have hn1 := log_radial_weighted_polar_map hN hR1 hU1 hp1 hz1 hm1
    have hn2 := log_radial_weighted_polar_map hN hR2 hU2 hp2 hz2 hm2
    letI : IsProbabilityMeasure nu1 := hn1.1
    letI : IsProbabilityMeasure nu2 := hn2.1
    letI : NullSingletonClass nu1 := hn1.2.1
    have hmem : ∀ᵐ r ∂nu1, r ∈ Ioc (0 : ℝ) R1 :=
      (MeasureTheory.withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem measurableSet_Ioc)
    have hne : ∀ᵐ rs ∂nu1.prod nu1, rs.1 ≠ rs.2 := by
      apply (Measure.ae_prod_iff_ae_ae
        (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).mpr
      exact Eventually.of_forall (fun r => by
        filter_upwards [nu1.ae_ne r] with s hs
        exact fun h => hs h.symm)
    let S : ℝ := AlphaZero.sphereCoefficient N
    let sigma : Measure (UnitSphere N) := ENNReal.ofReal S⁻¹ • angularMeasure N
    have hS : 0 < S := AlphaZero.sphereCoefficient_pos hN
    have hangular : angularMeasure N univ = ENNReal.ofReal S := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (angularMeasure N) univ)]
      exact congrArg ENNReal.ofReal (AlphaZero.angularMeasure_mass_allN hN)
    have hsigma : IsProbabilityMeasure sigma := by
      refine ⟨?_⟩
      dsimp only [sigma]
      rw [ Measure.smul_apply, smul_eq_mul, hangular,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hS.le), inv_mul_cancel₀ hS.ne',
        ENNReal.ofReal_one]
    letI : IsProbabilityMeasure sigma := hsigma
    have hsigmaReal : sigma.real univ = 1 := by
      change (sigma univ).toReal = 1
      rw [measure_univ, ENNReal.toReal_one]
    let k1 : Measure (Space N) := (lebesgue N).withDensity
      (fun x => ENNReal.ofReal (f1 x))
    let P : UnitSphere N × ℝ → Space N := fun p => p.2 • p.1.1
    have hP : MeasurePreserving P (sigma.prod nu1) k1 := by
      dsimp only [sigma]
      rw [ Measure.prod_smul_left]
      exact hn1.2.2
    letI : IsFiniteMeasure k1 := by
      rw [← hP.map_eq]
      infer_instance
    have hfm : Measurable (fun x => ENNReal.ofReal (f1 x)) :=
      hf1.2.2.2.2.2.1.measurable.ennreal_ofReal
    have hweight : Measurable (fun z : Space N × Space N =>
        ENNReal.ofReal (f1 z.1) * ENNReal.ofReal (f1 z.2)) :=
      (hfm.comp measurable_fst).mul (hfm.comp measurable_snd)
    have hweightFinite : ∀ᵐ z ∂((lebesgue N).prod (lebesgue N)),
        ENNReal.ofReal (f1 z.1) * ENNReal.ofReal (f1 z.2) < (⊤ : ENNReal) :=
      Eventually.of_forall (fun z => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    have hTk : Integrable (logPairedTangent X) (k1.prod k1) := by
      rw [show k1.prod k1 = ((lebesgue N).prod (lebesgue N)).withDensity
        (fun z => ENNReal.ofReal (f1 z.1) * ENNReal.ofReal (f1 z.2)) from
          MeasureTheory.prod_withDensity hfm hfm]
      apply (integrable_withDensity_iff_integrable_smul₀'
        hweight.aemeasurable hweightFinite).mpr
      apply hTangent.congr
      exact Eventually.of_forall (fun z => by
        dsimp only
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hnn z.1),
          ENNReal.toReal_ofReal (hnn z.2), smul_eq_mul]
        ring)
    have hPpair := hP.prod hP
    have hPull : Integrable
        (fun p : (UnitSphere N × ℝ) × (UnitSphere N × ℝ) =>
          logPairedTangent X (P p.1, P p.2))
        ((sigma.prod nu1).prod (sigma.prod nu1)) :=
      hPpair.integrable_comp_of_integrable hTk
    have hperm : MeasurePreserving
        (fun p : (UnitSphere N × ℝ) × (UnitSphere N × ℝ) =>
          ((p.1.2, p.2.2), (p.1.1, p.2.1)))
        ((sigma.prod nu1).prod (sigma.prod nu1))
        ((nu1.prod nu1).prod (sigma.prod sigma)) := by
      have h1 := (Measure.measurePreserving_swap (μ := sigma) (ν := nu1)).prod
        (Measure.measurePreserving_swap (μ := sigma) (ν := nu1))
      have h2 := measurePreserving_prodAssoc nu1 sigma (nu1.prod sigma)
      have h3 := (MeasurePreserving.id nu1).prod
        (MeasurePreserving.symm (MeasurableEquiv.prodAssoc)
          (measurePreserving_prodAssoc sigma nu1 sigma))
      have h4 := (MeasurePreserving.id nu1).prod
        ((Measure.measurePreserving_swap (μ := sigma) (ν := nu1)).prod (MeasurePreserving.id sigma))
      have h5 := (MeasurePreserving.id nu1).prod (measurePreserving_prodAssoc nu1 sigma sigma)
      have h6 := MeasurePreserving.symm (MeasurableEquiv.prodAssoc)
        (measurePreserving_prodAssoc nu1 nu1 (sigma.prod sigma))
      exact h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))
    let G : (ℝ × ℝ) × (UnitSphere N × UnitSphere N) → ℝ :=
      fun p => logPairedTangent X (p.1.1 • p.2.1.1, p.1.2 • p.2.2.1)
    have hXMeas : Measurable X := hX.continuous.measurable
    have hGm : Measurable G := by
      dsimp only [G, logPairedTangent]
      fun_prop
    have hG : Integrable G ((nu1.prod nu1).prod (sigma.prod sigma)) :=
      (hperm.integrable_comp hGm.aestronglyMeasurable).mp hPull
    let tg : ℝ → ℝ := fun r => tau (max 0 (min r R1))
    have hclip : ∀ r : ℝ, max 0 (min r R1) ∈ Icc (0 : ℝ) R1 := fun r =>
      ⟨le_max_left _ _, max_le hR1.le (min_le_right _ _)⟩
    have htgC : Continuous tg := ht.comp_continuous
      (continuous_const.max (continuous_id.min continuous_const)) hclip
    have htgAE : tg =ᵐ[nu1] tau := by
      filter_upwards [hmem] with r hr
      simp only [tg, min_eq_left hr.2, max_eq_right hr.1.le]
    have htgMap : Measure.map tg nu1 = nu2 := (Measure.map_congr htgAE).trans hpush.1
    have htg : MeasurePreserving tg nu1 nu2 := ⟨htgC.measurable, htgMap⟩
    have htgPair := htg.prod htg
    have hpolar1 := log_radial_pair_polar hN hb hR1 hU1 hp1 hz1 hm1 he
    have hpolar2 := log_radial_pair_polar hN hb hR2 hU2 hp2 hz2 hm2 he
    have hnewAE : (fun rs : ℝ × ℝ => angularLogShell N e (tg rs.1) (tg rs.2)) =ᵐ[nu1.prod nu1]
        (fun rs => angularLogShell N e (tau rs.1) (tau rs.2)) := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := nu1) (ν := nu1)).ae htgAE,
        (Measure.quasiMeasurePreserving_snd (μ := nu1) (ν := nu1)).ae htgAE] with rs h1 h2
      rw [h1, h2]
    have hnew : Integrable (fun rs : ℝ × ℝ => angularLogShell N e (tau rs.1) (tau rs.2))
        (nu1.prod nu1) :=
      (htgPair.integrable_comp_of_integrable hpolar2.1).congr hnewAE
    have hJ2 : logPairEnergy f2 =
        -(∫ rs : ℝ × ℝ, angularLogShell N e (tau rs.1) (tau rs.2) ∂nu1.prod nu1) := by
      rw [hpolar2.2, ← htgPair.map_eq]
      congr 1
      calc
        _ = ∫ rs, angularLogShell N e (tg rs.1) (tg rs.2) ∂nu1.prod nu1 :=
          integral_map htgPair.measurable.aemeasurable
            (htgPair.map_eq.symm ▸ hpolar2.1.aestronglyMeasurable)
        _ = _ := integral_congr_ae hnewAE
    let B : ℝ × ℝ → ℝ := fun rs =>
      angularLogShell N e (tau rs.1) (tau rs.2) - angularLogShell N e rs.1 rs.2
    have hB : Integrable B (nu1.prod nu1) := hnew.sub hpolar1.1
    have hrowBound : ∀ᵐ rs ∂nu1.prod nu1,
        (∫ ab : UnitSphere N × UnitSphere N, G (rs, ab) ∂sigma.prod sigma) ≤ B rs := by
      filter_upwards [hG.prod_right_ae, hne,
        (Measure.quasiMeasurePreserving_fst (μ := nu1) (ν := nu1)).ae hmem,
        (Measure.quasiMeasurePreserving_snd (μ := nu1) (ν := nu1)).ae hmem] with rs hGi hneq hr hs
      have htheta : ∀ theta : UnitSphere N,
          (∫ psi : UnitSphere N, logPairedTangent X (rs.1 • theta.1, rs.2 • psi.1) ∂sigma)
            ≤ B rs := by
        intro theta
        have hthetaNorm : ‖theta.1‖ = 1 := by
          simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
        have hA := (log_angular_radial_tangent hN2' hd0 hX hfield hthetaNorm hr hs hneq).2
        have hnormEq : ‖theta.1‖ = ‖e‖ := hthetaNorm.trans he.symm
        change _ ≤ angularLogShell N e (tau rs.1) (tau rs.2) -
          angularLogShell N e rs.1 rs.2
        rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hS.le),
          smul_eq_mul]
        exact hA.trans_eq (congrArg₂ (· - ·)
          (angularLogShell_eq_of_norm_eq hnormEq _ _)
          (angularLogShell_eq_of_norm_eq hnormEq _ _))
      calc
        _ = ∫ theta : UnitSphere N,
            (∫ psi : UnitSphere N, logPairedTangent X (rs.1 • theta.1, rs.2 • psi.1) ∂sigma)
            ∂sigma := integral_prod (fun ab => G (rs, ab)) hGi
        _ ≤ ∫ _theta : UnitSphere N, B rs ∂sigma :=
          integral_mono_ae hGi.integral_prod_left (integrable_const (B rs))
            (Eventually.of_forall htheta)
        _ = B rs := by rw [integral_const, smul_eq_mul, hsigmaReal, one_mul]
    have hscalar : (∫ rs, (∫ ab, G (rs, ab) ∂sigma.prod sigma) ∂nu1.prod nu1) ≤
        ∫ rs, B rs ∂nu1.prod nu1 :=
      integral_mono_ae hG.integral_prod_left hB hrowBound
    have hTvalue : (∫ z, logPairedTangent X z * f1 z.1 * f1 z.2
        ∂((lebesgue N).prod (lebesgue N))) =
        ∫ rs, (∫ ab, G (rs, ab) ∂sigma.prod sigma) ∂nu1.prod nu1 := by
      calc
        _ = ∫ z, logPairedTangent X z ∂k1.prod k1 := by
          rw [show k1.prod k1 = ((lebesgue N).prod (lebesgue N)).withDensity
            (fun z => ENNReal.ofReal (f1 z.1) * ENNReal.ofReal (f1 z.2)) from
              MeasureTheory.prod_withDensity hfm hfm,
            integral_withDensity_eq_integral_toReal_smul₀ hweight.aemeasurable hweightFinite]
          apply integral_congr_ae
          exact Eventually.of_forall (fun z => by
            dsimp only
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hnn z.1),
              ENNReal.toReal_ofReal (hnn z.2), smul_eq_mul]
            ring)
        _ = ∫ p, logPairedTangent X (P p.1, P p.2)
            ∂(sigma.prod nu1).prod (sigma.prod nu1) := by
          rw [← hPpair.map_eq]
          exact integral_map hPpair.measurable.aemeasurable
            (hPpair.map_eq.symm ▸ hTk.aestronglyMeasurable)
        _ = ∫ p, G p ∂(nu1.prod nu1).prod (sigma.prod sigma) := by
          rw [← hperm.map_eq]
          exact (integral_map hperm.measurable.aemeasurable
            (hperm.map_eq.symm ▸ hG.aestronglyMeasurable)).symm
        _ = _ := integral_prod G hG
    calc
      _ = ∫ rs, (∫ ab, G (rs, ab) ∂sigma.prod sigma) ∂nu1.prod nu1 := hTvalue
      _ ≤ ∫ rs, B rs ∂nu1.prod nu1 := hscalar
      _ = logPairEnergy f1 - logPairEnergy f2 := by
        change (∫ rs, angularLogShell N e (tau rs.1) (tau rs.2) -
          angularLogShell N e rs.1 rs.2 ∂nu1.prod nu1) = _
        rw [integral_sub hnew hpolar1.1, hpolar1.2, hJ2]
        ring

private theorem log_transport_remainder_nonnegative
    {beta a : ℝ} (hb : 1 < beta) (ha : 0 < a) :
    0 ≤ a ^ (1 - beta) - 1 + (beta - 1) * Real.log a ∧
    (a ^ (1 - beta) - 1 + (beta - 1) * Real.log a = 0 ↔ a = 1) := by
  let v : ℝ := -(beta - 1) * Real.log a
  have hpower : a ^ (1 - beta) = Real.exp v := by
    rw [Real.rpow_def_of_pos ha]
    congr 1
    dsimp only [v]
    ring
  have hnonneg : 0 ≤ a ^ (1 - beta) - 1 + (beta - 1) * Real.log a := by
    have he := Real.add_one_le_exp v
    rw [← hpower] at he
    dsimp only [v] at he
    linarith
  refine ⟨hnonneg, ?_⟩
  constructor
  · intro hzero
    by_contra haone
    have hv : v ≠ 0 := by
      intro hv0
      have hloga : Real.log a = 0 := by
        dsimp only [v] at hv0
        exact (mul_eq_zero.mp hv0).resolve_left (neg_ne_zero.mpr (sub_pos.mpr hb).ne')
      apply haone
      calc
        a = Real.exp (Real.log a) := (Real.exp_log ha).symm
        _ = 1 := by rw [hloga, Real.exp_zero]
    have he := Real.add_one_lt_exp hv
    rw [← hpower] at he
    dsimp only [v] at he
    linarith
  · rintro rfl
    simp only [Real.one_rpow, Real.log_one, mul_zero]
    ring

private theorem log_transport_weighted_zero
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta)
    {R : ℝ} (hR : 0 < R) {U phi : ℝ → ℝ}
    (hU : ContinuousOn U (Icc (0 : ℝ) R))
    (hp : ∀ r ∈ Ico (0 : ℝ) R, 0 < U r)
    (hz : ∀ r : ℝ, R ≤ r → U r = 0)
    (hphi : ContinuousOn phi (Icc (0 : ℝ) R))
    (hphiPos : ∀ r ∈ Icc (0 : ℝ) R, 0 < phi r)
    (hzero : (∫ x : Space N, |logRadialDensity N U x| ^ beta *
      logTransportRemainder beta phi ‖x‖ ∂lebesgue N) = 0) :
    ∀ r ∈ Icc (0 : ℝ) R, phi r = 1 := by
  letI : Fact (0 < N) := ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  letI : (lebesgue N).IsOpenPosMeasure := by
    change (volume : Measure (Space N)).IsOpenPosMeasure
    infer_instance
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by
    change IsFiniteMeasureOnCompacts (volume : Measure (Space N))
    infer_instance
  let clip : ℝ → ℝ := fun r => max 0 (min r R)
  have hclip : ∀ r : ℝ, clip r ∈ Icc (0 : ℝ) R := by
    intro r
    exact ⟨le_max_left _ _, max_le hR.le (min_le_right _ _)⟩
  have hclipId : ∀ r ∈ Icc (0 : ℝ) R, clip r = r := by
    intro r hr
    simp only [clip, min_eq_left hr.2, max_eq_right hr.1]
  let v : ℝ → ℝ := fun r => U (clip r)
  let g : ℝ → ℝ := fun r => phi (clip r)
  have hv : Continuous v :=
    hU.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclip
  have hg : Continuous g :=
    hphi.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclip
  have hgPos : ∀ r : ℝ, 0 < g r := fun r => hphiPos (clip r) (hclip r)
  have hb0 : 0 < beta := lt_trans zero_lt_one hb
  let F : Space N → ℝ := fun x => |v ‖x‖| ^ beta *
    (g ‖x‖ ^ (1 - beta) - 1 + (beta - 1) * Real.log (g ‖x‖))
  have hFc : Continuous F :=
    (((hv.comp continuous_norm).abs.rpow_const (fun _ => Or.inr hb0.le)).mul
      ((((hg.comp continuous_norm).rpow_const
          (fun x => Or.inl (hgPos ‖x‖).ne')).sub continuous_const).add
        (continuous_const.mul ((hg.comp continuous_norm).log
          (fun x => (hgPos ‖x‖).ne')))))
  have hFeq : F = fun x : Space N => |logRadialDensity N U x| ^ beta *
      logTransportRemainder beta phi ‖x‖ := by
    funext x
    by_cases hx : ‖x‖ ≤ R
    · simp only [F, v, g, logRadialDensity, logTransportRemainder,
        hclipId ‖x‖ ⟨norm_nonneg x, hx⟩]
    · have hxr : R ≤ ‖x‖ := (lt_of_not_ge hx).le
      have hcR : clip ‖x‖ = R := by
        simp only [clip, min_eq_right hxr, max_eq_right hR.le]
      simp only [F, v, g, hcR, logRadialDensity, logTransportRemainder,
        hz ‖x‖ hxr, hz R le_rfl, abs_zero, Real.zero_rpow hb0.ne', zero_mul]
  have hFs : HasCompactSupport F := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space N) R) ?_
    intro x hx
    have hxr : R ≤ ‖x‖ :=
      (lt_of_not_ge (fun h => hx (by simpa only [Metric.mem_closedBall, dist_zero_right] using h))).le
    rw [hFeq]
    simp only [logRadialDensity, hz ‖x‖ hxr, abs_zero,
      Real.zero_rpow hb0.ne', zero_mul]
  have hFi : Integrable F (lebesgue N) := hFc.integrable_of_hasCompactSupport hFs
  have hFnn : ∀ x : Space N, 0 ≤ F x := by
    intro x
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (log_transport_remainder_nonnegative hb (hgPos ‖x‖)).1
  have hFzero : F = fun _ : Space N => (0 : ℝ) := by
    apply (hFc.ae_eq_iff_eq (lebesgue N) continuous_const).mp
    apply (integral_eq_zero_iff_of_nonneg hFnn hFi).mp
    rw [hFeq]
    exact hzero
  let i : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  let e : Space N := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp only [e, EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hinner : ∀ r ∈ Ico (0 : ℝ) R, phi r = 1 := by
    intro r hr
    have hnr : ‖r • e‖ = r := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hr.1]
    have hF := congrFun hFzero (r • e)
    have hUr : 0 < |U r| ^ beta :=
      Real.rpow_pos_of_pos (abs_pos.mpr (hp r hr).ne') _
    have hFr : |U r| ^ beta *
        (phi r ^ (1 - beta) - 1 + (beta - 1) * Real.log (phi r)) = 0 := by
      simpa only [F, v, g, hnr, hclipId r ⟨hr.1, hr.2.le⟩] using hF
    exact (log_transport_remainder_nonnegative hb (hphiPos r ⟨hr.1, hr.2.le⟩)).2.mp
      ((mul_eq_zero.mp hFr).resolve_left hUr.ne')
  have hEq : EqOn g (fun _ => (1 : ℝ)) (Ico (0 : ℝ) R) := by
    intro r hr
    exact (congrArg phi (hclipId r ⟨hr.1, hr.2.le⟩)).trans (hinner r hr)
  have hEqClosed := hEq.closure hg continuous_const
  intro r hr
  have hrcl : r ∈ closure (Ico (0 : ℝ) R) := by
    rw [closure_Ico (ne_of_lt hR)]
    exact hr
  have h := hEqClosed hrcl
  simpa only [g, hclipId r hr] using h

private theorem log_transport_jacobian_one_identity
    {N : ℕ} (hN : 1 ≤ N)
    {R1 R2 a0 aR : ℝ} {U1 U2 : ℝ → ℝ}
    (hd : logClosedTransportData N R1 R2 a0 aR U1 U2)
    (hone : ∀ r ∈ Icc (0 : ℝ) R1,
      radialTransportJacobian N R1 a0 aR
        (radialMassTransport N R2 U1 U2) r = 1) :
    R1 = R2 ∧
    (∀ r ∈ Icc (0 : ℝ) R1, radialMassTransport N R2 U1 U2 r = r) ∧
    logRadialDensity N U1 = logRadialDensity N U2 := by
  let tau : ℝ → ℝ := radialMassTransport N R2 U1 U2
  rcases hd with ⟨hR1, hR2, ha0, haR, hU1, hU2, hp1, hp2, hz1, hz2,
    hm1, hm2, ht0, htR, ht, htm, htb, hQ, hD, hphi, hjet, hpos,
    hbound, hrel, hmass, hxi0, hxi, hjensen⟩
  have hN0 : N ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNm : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN0
  have htidentity : ∀ r ∈ Icc (0 : ℝ) R1, tau r = r := by
    intro r hr
    have htr : 0 ≤ tau r := (htb.mapsTo hr).1
    have hpower : (tau r) ^ N = r ^ N := by
      calc
        (tau r) ^ N = (N : ℝ) *
            ∫ s : ℝ in (0 : ℝ)..r,
              radialTransportJacobian N R1 a0 aR tau s * s ^ (N - 1) := hmass r hr
        _ = (N : ℝ) * ∫ s : ℝ in (0 : ℝ)..r, s ^ (N - 1) := by
          congr 1
          apply intervalIntegral.integral_congr
          intro s hs
          have hsr : s ∈ Icc (0 : ℝ) R1 := by
            have hs' : s ∈ Icc (0 : ℝ) r := by simpa only [uIcc_of_le hr.1] using hs
            exact ⟨hs'.1, hs'.2.trans hr.2⟩
          change radialTransportJacobian N R1 a0 aR
            (radialMassTransport N R2 U1 U2) s * s ^ (N - 1) = s ^ (N - 1)
          rw [hone s hsr, one_mul]
        _ = r ^ N := by
          have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
            exact_mod_cast hNm
          rw [integral_pow, hNm, zero_pow hN0, sub_zero, hcast]
          field_simp
    exact (pow_left_inj₀ htr hr.1 hN0).mp hpower
  have hR : R1 = R2 := by
    have h := htidentity R1 ⟨hR1.le, le_rfl⟩
    exact h.symm.trans htR
  refine ⟨hR, htidentity, ?_⟩
  funext x
  by_cases hx : ‖x‖ ≤ R1
  · have hxx : ‖x‖ ∈ Icc (0 : ℝ) R1 := ⟨norm_nonneg x, hx⟩
    have h := hrel ‖x‖ hxx
    have hti : radialMassTransport N R2 U1 U2 ‖x‖ = ‖x‖ := htidentity ‖x‖ hxx
    rw [hti, hone ‖x‖ hxx, mul_one] at h
    exact h.symm
  · change U1 ‖x‖ = U2 ‖x‖
    have hxr : R1 ≤ ‖x‖ := (lt_of_not_ge hx).le
    rw [hz1 ‖x‖ hxr, hz2 ‖x‖ (hR ▸ hxr)]

private theorem log_closed_transport_freeEnergy_deficit
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta)
    {R1 R2 a0 aR : ℝ} {U1 U2 : ℝ → ℝ}
    (hd : logClosedTransportData N R1 R2 a0 aR U1 U2)
    (hmax : IsGlobalMaximizer N beta (logRadialDensity N U1)) :
    let tau := radialMassTransport N R2 U1 U2
    let phi := radialTransportJacobian N R1 a0 aR tau
    let f1 := logRadialDensity N U1
    let f2 := logRadialDensity N U2
    Integrable (fun x : Space N => |f1 x| ^ beta *
      logTransportRemainder beta phi ‖x‖) (lebesgue N) ∧
    0 ≤ (∫ x, |f1 x| ^ beta *
      logTransportRemainder beta phi ‖x‖ ∂lebesgue N) ∧
    logMu N beta *
      (∫ x, |f1 x| ^ beta * logTransportRemainder beta phi ‖x‖ ∂lebesgue N) ≤
      (logMu N beta * localLq beta f2 - logPairEnergy f2) -
      (logMu N beta * localLq beta f1 - logPairEnergy f1) := by
  letI : Fact (0 < N) := ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by
    change IsFiniteMeasureOnCompacts (volume : Measure (Space N))
    infer_instance
  let tau := radialMassTransport N R2 U1 U2
  let phi := radialTransportJacobian N R1 a0 aR tau
  let f1 := logRadialDensity N U1
  let f2 := logRadialDensity N U2
  let L : Profile N := fun x => |f1 x| ^ beta * Real.log (phi ‖x‖)
  let B : Profile N := fun x => |f1 x| ^ beta * (phi ‖x‖ ^ (1 - beta) - 1)
  let W : Profile N := fun x => |f1 x| ^ beta *
    logTransportRemainder beta phi ‖x‖
  change Integrable W (lebesgue N) ∧ 0 ≤ (∫ x, W x ∂lebesgue N) ∧
    logMu N beta * (∫ x, W x ∂lebesgue N) ≤
      (logMu N beta * localLq beta f2 - logPairEnergy f2) -
      (logMu N beta * localLq beta f1 - logPairEnergy f1)
  have hdata := hd
  rcases hdata with ⟨hR1, hR2, ha0, haR, hU1, hU2, hp1, hp2, hz1, hz2,
    hm1, hm2, ht0, htR, ht, htm, htb, hQ, hD, hphi, hjet,
    hpos, hbound, hrel, hmass, hxi0, hxi, hjensen⟩
  have hb0 : 0 < beta := zero_lt_one.trans hb
  have hpPhi : ∀ r ∈ Icc (0 : ℝ) R1, 0 < phi r :=
    fun r hr => (hpos r hr).2.2
  have hprofile := log_radial_profile_data hN hb hR1 hU1 hp1 hz1 hm1
  rcases hprofile with ⟨hfNN, hf1, hfBeta, hfmass, hfFar, hfc, hfCompact⟩
  let phiClip : Space N → ℝ := fun x => phi (min ‖x‖ R1)
  have hclipMem : ∀ x : Space N, min ‖x‖ R1 ∈ Icc (0 : ℝ) R1 :=
    fun x => ⟨le_min (norm_nonneg _) hR1.le, min_le_right _ _⟩
  have hphiClipC : Continuous phiClip :=
    hphi.comp_continuous (continuous_norm.min continuous_const) hclipMem
  have hphiClipPos : ∀ x : Space N, 0 < phiClip x :=
    fun x => hpPhi _ (hclipMem x)
  have hLc : Continuous (fun x : Space N => |f1 x| ^ beta * Real.log (phiClip x)) :=
    (hfc.abs.rpow_const (fun _ => Or.inr hb0.le)).mul
      (hphiClipC.log (fun x => (hphiClipPos x).ne'))
  have hfOutside : ∀ x : Space N, R1 ≤ ‖x‖ → f1 x = 0 :=
    fun x hx => hz1 ‖x‖ hx
  have hLcompact : HasCompactSupport
      (fun x : Space N => |f1 x| ^ beta * Real.log (phiClip x)) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Space N) R1)
    intro x hx
    have hxr : R1 ≤ ‖x‖ := by
      have hlt : R1 < ‖x‖ := lt_of_not_ge (fun h => hx (by simpa using h))
      exact hlt.le
    rw [hfOutside x hxr]
    simp only [abs_zero, Real.zero_rpow hb0.ne', zero_mul]
  have hLfun : L = (fun x : Space N => |f1 x| ^ beta * Real.log (phiClip x)) := by
    funext x
    by_cases hx : ‖x‖ ≤ R1
    · simp only [L, phiClip, min_eq_left hx]
    · change |f1 x| ^ beta * Real.log (phi ‖x‖) =
        |f1 x| ^ beta * Real.log (phiClip x)
      rw [show f1 x = 0 from hfOutside x (le_of_not_ge hx)]
      simp only [abs_zero, Real.zero_rpow hb0.ne', zero_mul]
  have hLint : Integrable L (lebesgue N) := by
    rw [hLfun]
    exact hLc.integrable_of_hasCompactSupport hLcompact
  have hdelta := log_closed_transport_local_delta hN hb hd
  have hBint : Integrable B (lebesgue N) := hdelta.1
  have hBvalue : (∫ x, B x ∂lebesgue N) = localLq beta f2 - localLq beta f1 :=
    hdelta.2.symm
  have hWL : W = B + (fun x : Space N => (beta - 1) * L x) := by
    funext x
    dsimp [W, B, L, logTransportRemainder]
    ring
  have hLscale : Integrable (fun x : Space N => (beta - 1) * L x) (lebesgue N) :=
    hLint.const_mul (beta - 1)
  have hWint : Integrable W (lebesgue N) := by
    rw [hWL]
    exact hBint.add hLscale
  have hWvalue : (∫ x, W x ∂lebesgue N) =
      (localLq beta f2 - localLq beta f1) +
        (beta - 1) * (∫ x, L x ∂lebesgue N) := by
    calc
      _ = ∫ x, B x + (beta - 1) * L x ∂lebesgue N :=
        congrArg (fun g : Profile N => ∫ x, g x ∂lebesgue N) hWL
      _ = (∫ x, B x ∂lebesgue N) +
          ∫ x, (beta - 1) * L x ∂lebesgue N := by
        simpa only [Pi.add_apply] using integral_add hBint hLscale
      _ = _ := by rw [hBvalue, integral_const_mul]
  have hWnn : ∀ x : Space N, 0 ≤ W x := by
    intro x
    by_cases hx : ‖x‖ ≤ R1
    · have hh := (log_transport_remainder_nonnegative hb
        (hpPhi ‖x‖ ⟨norm_nonneg _, hx⟩)).1
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hh
    · have hfx : f1 x = 0 := hfOutside x (le_of_not_ge hx)
      simp only [W, hfx, abs_zero, Real.zero_rpow hb0.ne', zero_mul, le_refl]
  have hWnonneg : 0 ≤ ∫ x, W x ∂lebesgue N :=
    MeasureTheory.integral_nonneg hWnn
  rcases radialLogDivergence_compactField hN hR1 hphi hpPhi with
    ⟨X, hX, hXcompact, hXfield, hXdiv⟩
  have hpair := log_closed_transport_pair_tangent hN hb hd hmax.1 hX hXcompact hXfield
  have hstationary := hmax.logSpatial_stationarity hN hb hX hXcompact
  have hdivFun : (fun x : Space N => |f1 x| ^ beta * logSpatialDivergence X x) = L := by
    funext x
    by_cases hx : ‖x‖ ≤ R1
    · rw [hXdiv x hx]
    · have hfx : f1 x = 0 := hfOutside x (le_of_not_ge hx)
      simp only [hfx, L, abs_zero, Real.zero_rpow hb0.ne', zero_mul]
  have hdivIntegral :
      (∫ x, |f1 x| ^ beta * logSpatialDivergence X x ∂lebesgue N) =
        ∫ x, L x ∂lebesgue N := congrArg
          (fun g : Profile N => ∫ x, g x ∂lebesgue N) hdivFun
  rw [hdivIntegral] at hstationary
  have hmu : 0 < logMu N beta := by
    change 0 < 1 / ((N : ℝ) * (beta - 1))
    exact one_div_pos.mpr (mul_pos
      (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)) (sub_pos.mpr hb))
  refine ⟨hWint, hWnonneg, ?_⟩
  rw [hWvalue]
  have hcomp : logMu N beta * (beta - 1) * (∫ x, L x ∂lebesgue N) ≤
      logPairEnergy f1 - logPairEnergy f2 := by
    rw [← hstationary]
    exact hpair.2
  nlinarith

theorem IsGlobalMaximizer.centered_log_eq_ae
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta)
    {rho1 rho2 : Profile N}
    (hmax1 : IsGlobalMaximizer N beta rho1) (hrad1 : CenteredRadial rho1)
    (hmax2 : IsGlobalMaximizer N beta rho2) (hrad2 : CenteredRadial rho2) :
    rho1 =ᵐ[lebesgue N] rho2 := by
  let eta1 : Profile N := logContinuousRepresentative N beta rho1
  let eta2 : Profile N := logContinuousRepresentative N beta rho2
  have hc1 := hmax1.logContinuousRepresentative_data hN hb
  have hc2 := hmax2.logContinuousRepresentative_data hN hb
  rcases log_original_pair_closed_data hN hb hmax1 hrad1 hmax2 hrad2 with
    ⟨R1, R2, a0, aR, U1, U2, hrep1, hrep2, hmaxEta1, hmaxEta2, hd⟩
  let f1 : Profile N := logRadialDensity N U1
  let f2 : Profile N := logRadialDensity N U2
  have hmaxf1 : IsGlobalMaximizer N beta f1 := by
    change IsGlobalMaximizer N beta (logRadialDensity N U1)
    rw [← hrep1]
    exact hmaxEta1
  have hmaxf2 : IsGlobalMaximizer N beta f2 := by
    change IsGlobalMaximizer N beta (logRadialDensity N U2)
    rw [← hrep2]
    exact hmaxEta2
  have hp1 := log_pair_data hN hb hmaxf1.1.nonnegative hmaxf1.1.memLp_one
    hmaxf1.1.memLp_beta hmaxf1.1.mass hmaxf1.2.1
  have hp2 := log_pair_data hN hb hmaxf2.1.nonnegative hmaxf2.1.memLp_one
    hmaxf2.1.memLp_beta hmaxf2.1.mass hmaxf2.2.1
  have hE21 : logPairEnergy f2 ≤ logPairEnergy f1 := by
    have h := hmaxf1.2.2 f2 hmaxf2.1
    rw [extendedEnergy_eq_coe hmaxf2.2.1, extendedEnergy_eq_coe hmaxf1.2.1,
      ← hp2.2, ← hp1.2] at h
    exact WithBot.coe_le_coe.mp h
  have hE12 : logPairEnergy f1 ≤ logPairEnergy f2 := by
    have h := hmaxf2.2.2 f1 hmaxf1.1
    rw [extendedEnergy_eq_coe hmaxf1.2.1, extendedEnergy_eq_coe hmaxf2.2.1,
      ← hp1.2, ← hp2.2] at h
    exact WithBot.coe_le_coe.mp h
  have hE : logPairEnergy f1 = logPairEnergy f2 := le_antisymm hE12 hE21
  have hdef := log_closed_transport_freeEnergy_deficit hN hb hd hmaxf1
  let phi : ℝ → ℝ := radialTransportJacobian N R1 a0 aR
    (radialMassTransport N R2 U1 U2)
  let I : ℝ := ∫ x : Space N, |f1 x| ^ beta *
    logTransportRemainder beta phi ‖x‖ ∂lebesgue N
  have hI : I = 0 := by
    have hi : 0 ≤ I := hdef.2.1
    have hineq : logMu N beta * I ≤
        (logMu N beta * localLq beta f2 - logPairEnergy f2) -
        (logMu N beta * localLq beta f1 - logPairEnergy f1) := hdef.2.2
    rw [hmaxf1.1.beta_moment, hmaxf2.1.beta_moment, hE] at hineq
    have hmu := logMu_pos hN hb
    nlinarith
  rcases hd with ⟨hR1, hR2, ha0, haR, hU1, hU2, hpos1, hpos2,
    hz1, hz2, hm1, hm2, ht0, htR, ht, htm, htb, hQ, hD,
    hphi, hjet, hphiPos, hbounds, hrel, hmass, hxi0, hxi, hjensen⟩
  have hone : ∀ r ∈ Icc (0 : ℝ) R1, phi r = 1 :=
    log_transport_weighted_zero hN hb hR1 hU1 hpos1 hz1 hphi
      (fun r hr => (hphiPos r hr).2.2) hI
  have hd' : logClosedTransportData N R1 R2 a0 aR U1 U2 :=
    ⟨hR1, hR2, ha0, haR, hU1, hU2, hpos1, hpos2,
      hz1, hz2, hm1, hm2, ht0, htR, ht, htm, htb, hQ, hD,
      hphi, hjet, hphiPos, hbounds, hrel, hmass, hxi0, hxi, hjensen⟩
  have hf : f1 = f2 := (log_transport_jacobian_one_identity hN hd' hone).2.2
  have heta : eta1 = eta2 := hrep1.trans (hf.trans hrep2.symm)
  have hetaAE : eta1 =ᵐ[lebesgue N] eta2 := Eventually.of_forall (congrFun heta)
  exact hc1.1.trans (hetaAE.trans hc2.1.symm)

end TfcTf000.CriticalLog
