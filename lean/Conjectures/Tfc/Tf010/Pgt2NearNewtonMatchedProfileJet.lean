import Conjectures.Tfc.Tf010.NewtonCenterSecond
import Conjectures.Tfc.Tf010.Pgt2NearNewtonMovingSphere
import Conjectures.Tfc.Tf010.Pgt2NearNewtonPhysicalTrial
import Conjectures.Tfc.Tf010.Pgt2NearNewtonTrialKernel
import Conjectures.Tfc.Tf010.Pgt2NearNewtonTrialTestJet
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar
open TfcTf000.Endpoint (unitBall)
private theorem bareProduct_row_integrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : ContinuousOn rho (Metric.closedBall (0 : Space N) 1)) (x : Space N) :
    IntegrableOn (fun y => ‖x - y‖ ^ (alpha - (N : ℝ)) * rho y)
      (unitBall N) (lebesgue N) := by
  let mu : Measure (Space N) := (lebesgue N).restrict (unitBall N)
  have hK : Integrable (fun y : Space N => ‖x - y‖ ^ (alpha - (N : ℝ))) mu :=
    bareKernelWeight_integrableOn hN ha haN x
  have hmem : ∀ᵐ y ∂mu, y ∈ unitBall N :=
    self_mem_ae_restrict (show MeasurableSet (unitBall N) from measurableSet_ball)
  have hm : AEStronglyMeasurable rho mu :=
    (hrho.mono Metric.ball_subset_closedBall).aestronglyMeasurable
      (μ := lebesgue N) measurableSet_ball
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space N) 1).bddAbove_image hrho.norm
  apply hK.mul_bdd hm
  filter_upwards [hmem] with y hy
  exact hC ⟨y, Metric.ball_subset_closedBall hy, rfl⟩

private theorem positivePowerDerivative_lipschitz {p M a b : ℝ} (hp : 2 < p)
    (hM : 1 ≤ M) (ha : a ∈ Icc (1 / 2 : ℝ) (M + 1 / 2))
    (hb : b ∈ Icc (1 / 2 : ℝ) (M + 1 / 2)) :
    ‖p * b ^ (p - 1) - p * a ^ (p - 1)‖ ≤
      (p * TfcTf000.CriticalProfile.positivePowerBound (p - 1) 1 M) * ‖b - a‖ := by
  let g : ℝ → ℝ := fun s => p * s ^ (p - 1)
  let B : ℝ := p * TfcTf000.CriticalProfile.positivePowerBound (p - 1) 1 M
  have hd : ∀ s ∈ Icc (1 / 2 : ℝ) (M + 1 / 2),
      HasDerivWithinAt g (p * ((p - 1) * s ^ (p - 2)))
        (Icc (1 / 2 : ℝ) (M + 1 / 2)) s := by
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have h := ((hasDerivAt_id s).rpow_const (p := p - 1) (Or.inl hs0.ne')).const_mul p
    simpa only [g, id_eq, one_mul, show p - 1 - 1 = p - 2 by ring] using
      h.hasDerivWithinAt
  have hbound : ∀ s ∈ Icc (1 / 2 : ℝ) (M + 1 / 2),
      ‖p * ((p - 1) * s ^ (p - 2))‖ ≤ B := by
    intro s hs
    have hpow := TfcTf000.CriticalProfile.positive_power_derivative_bound
      (r := p - 1) (delta := 1) (M := M) (s := s)
      (by linarith : 0 < p - 1) zero_lt_one hM hs.1 hs.2
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ p by linarith)]
    change p * ‖(p - 1) * s ^ (p - 2)‖ ≤ B
    exact mul_le_mul_of_nonneg_left
      (by simpa only [show p - 1 - 1 = p - 2 by ring] using hpow)
      (show 0 ≤ p by linarith)
  exact (convex_Icc (1 / 2 : ℝ) (M + 1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hbound ha hb

private theorem positivePower_remainder {p M a b : ℝ} (hp : 2 < p)
    (hM : 1 ≤ M) (ha : a ∈ Icc (1 / 2 : ℝ) (M + 1 / 2))
    (hb : b ∈ Icc (1 / 2 : ℝ) (M + 1 / 2)) :
    ‖b ^ p - a ^ p - (p * a ^ (p - 1)) * (b - a)‖ ≤
      (p * TfcTf000.CriticalProfile.positivePowerBound (p - 1) 1 M) * ‖b - a‖ ^ 2 := by
  let B : ℝ := p * TfcTf000.CriticalProfile.positivePowerBound (p - 1) 1 M
  let f : ℝ → ℝ := fun s => s ^ p - a ^ p - (p * a ^ (p - 1)) * (s - a)
  have hp0 : 0 < p := by linarith
  have hB0 : 0 ≤ B := by
    dsimp [B, TfcTf000.CriticalProfile.positivePowerBound]
    apply mul_nonneg hp0.le
    apply mul_nonneg (by linarith : 0 ≤ p - 1)
    apply add_nonneg
    · exact Real.rpow_nonneg (by norm_num : 0 ≤ (1 : ℝ) / 2) _
    · exact Real.rpow_nonneg (by linarith : 0 ≤ M + (1 : ℝ) / 2) _
  have hinterval : ∀ s ∈ uIcc a b, s ∈ Icc (1 / 2 : ℝ) (M + 1 / 2) :=
    fun _ hs => uIcc_subset_Icc ha hb hs
  have hdist : ∀ s ∈ uIcc a b, ‖s - a‖ ≤ ‖b - a‖ := by
    intro s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases mem_uIcc.mp hs with hs | hs
    · rw [abs_of_nonneg (sub_nonneg.mpr hs.1),
        abs_of_nonneg (sub_nonneg.mpr (hs.1.trans hs.2))]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hs.2),
        abs_of_nonpos (sub_nonpos.mpr (hs.1.trans hs.2))]
      linarith
  have hd : ∀ s ∈ uIcc a b, HasDerivWithinAt f
      (p * s ^ (p - 1) - p * a ^ (p - 1)) (uIcc a b) s := by
    intro s hs
    have hs0 : 0 < s := by linarith [(hinterval s hs).1]
    have hpow := (hasDerivAt_id s).rpow_const (p := p) (Or.inl hs0.ne')
    have h := (hpow.sub_const (a ^ p)).sub
      (((hasDerivAt_id s).sub_const a).const_mul (p * a ^ (p - 1)))
    have hcoef : (1 * p * s ^ (p - 1) - (p * a ^ (p - 1)) * 1) =
        p * s ^ (p - 1) - p * a ^ (p - 1) := by ring
    have hderiv : HasDerivAt f
        (p * s ^ (p - 1) - p * a ^ (p - 1)) s := by
      rw [hasDerivAt_iff_hasFDerivAt]
      apply HasFDerivAt.of_isLittleOTVS
      exact (h.congr_deriv hcoef).hasFDerivAt.isLittleOTVS.congr_left fun z => by
        simp only [f, Pi.sub_apply, id_eq,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact hderiv.hasDerivWithinAt
  have hbound : ∀ s ∈ uIcc a b,
      ‖p * s ^ (p - 1) - p * a ^ (p - 1)‖ ≤ B * ‖b - a‖ := by
    intro s hs
    exact (positivePowerDerivative_lipschitz hp hM ha (hinterval s hs)).trans
      (mul_le_mul_of_nonneg_left (hdist s hs) hB0)
  have h := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hbound left_mem_uIcc right_mem_uIcc
  simpa only [B, f, sub_self, mul_zero, sub_zero, pow_two, mul_assoc] using h

theorem bareProfileKernel_continuous {N : ℕ} (hN : 1 ≤ N) {alpha p : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 0 ≤ p) {W : Profile N}
    (hW : ContinuousOn W (Metric.closedBall (0 : Space N) 1)) :
    Continuous (bareProfileKernel N alpha p W) := by
  have hc : Continuous (TfcTf000.LargeQ.profileKernel N alpha p W) :=
    (TfcTf000.LargeQ.profileKernel_row_and_continuous hN ha haN hp hW).2
  have hn : rieszConstant N alpha ≠ 0 := (rieszConstant_pos ha haN).ne'
  have heq : bareProfileKernel N alpha p W =
      fun x => TfcTf000.LargeQ.profileKernel N alpha p W x / rieszConstant N alpha := by
    funext x
    rw [profileKernel_Gamma hN alpha p W x]
    field_simp [hn]
  rw [heq]
  exact hc.div_const (rieszConstant N alpha)

theorem bareDirectionKernel_continuous {N : ℕ} (hN : 1 ≤ N) {alpha p : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 2 < p) {W eta : Profile N}
    (hW : ContinuousOn W (Metric.closedBall (0 : Space N) 1))
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space N) 1)) :
    Continuous (bareDirectionKernel N alpha p W eta) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance
  let rho0 : Profile N := fun y => W y ^ (p - 1) * eta y
  let rho : Profile N := (unitBall N).indicator rho0
  have hC : ContinuousOn rho0 (Metric.closedBall (0 : Space N) 1) :=
    (hW.rpow_const (fun _ _ => Or.inr (by linarith : 0 ≤ p - 1))).mul hEta
  have hI : Integrable rho (lebesgue N) :=
    ((hC.integrableOn_compact (μ := lebesgue N) (isCompact_closedBall (0 : Space N) 1)).mono_set
      Metric.ball_subset_closedBall).integrable_indicator measurableSet_ball
  obtain ⟨C, hCbound⟩ := (isCompact_closedBall (0 : Space N) 1).bddAbove_image hC.norm
  have hbound (y : Space N) : ‖rho y‖ ≤ max C 0 := by
    by_cases hy : y ∈ unitBall N
    · simp only [rho, indicator_of_mem hy]
      exact (hCbound ⟨y, Metric.ball_subset_closedBall hy, rfl⟩).trans (le_max_left _ _)
    · simp only [rho, indicator_of_notMem hy, norm_zero]
      exact le_max_right _ _
  have hpotential : Continuous (TfcTf000.SmallSetInteraction.densityPotential N alpha rho) :=
    continuous_iff_continuousAt.mpr (fun x =>
      TfcTf000.PotentialRegularity.densityPotential_continuousAt hN ha haN hI
        ⟨1, zero_lt_one, max C 0, le_max_right _ _, Eventually.of_forall (fun y _ => hbound y)⟩)
  have hGamma (x : Space N) : TfcTf000.SmallSetInteraction.densityPotential N alpha rho x =
      rieszConstant N alpha * bareDirectionKernel N alpha p W eta x := by
    have heq : (fun y : Space N => rieszKernel N alpha (x - y) * rho y) =
        fun y => rieszConstant N alpha *
          (unitBall N).indicator (fun z => ‖x - z‖ ^ (alpha - (N : ℝ)) * rho0 z) y := by
      funext y
      have hk := congrFun (rieszKernel_eq_norm_rpow (N := N) haN) (x - y)
      rw [hk]
      by_cases hy : y ∈ unitBall N
      · simp only [rho, indicator_of_mem hy]
        ring
      · simp only [rho, indicator_of_notMem hy, mul_zero]
    unfold TfcTf000.SmallSetInteraction.densityPotential
    rw [heq, integral_const_mul, unitBall, integral_indicator measurableSet_ball]
    unfold bareDirectionKernel rho0
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by ring)
  have hn : rieszConstant N alpha ≠ 0 := (rieszConstant_pos ha haN).ne'
  have heq : bareDirectionKernel N alpha p W eta =
      fun x => TfcTf000.SmallSetInteraction.densityPotential N alpha rho x / rieszConstant N alpha := by
    funext x
    rw [hGamma]
    field_simp [hn]
  rw [heq]
  exact hpotential.div_const (rieszConstant N alpha)

theorem bareProfileKernel_trial_compact_remainder {N : ℕ} (hN : 1 ≤ N)
    {alpha p : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 2 < p)
    {W eta : Profile N}
    (hW : ContinuousOn W (Metric.closedBall (0 : Space N) 1))
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space N) 1))
    (hFloor : ∀ y ∈ Metric.closedBall (0 : Space N) 1, 1 ≤ W y)
    {S : Set (Space N)} (hS : IsCompact S) :
    ∃ C ≥ 0, ∃ delta > 0, ∀ t : ℝ, |t| < delta → ∀ x ∈ S,
      ‖bareProfileKernel N alpha p (trialProfile W eta t) x -
        bareProfileKernel N alpha p W x - t * (p * bareDirectionKernel N alpha p W eta x)‖ ≤
        C * ‖t‖ ^ 2 := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space N) 1).bddAbove_image hW.norm
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Space N) 1).bddAbove_image hEta.norm
  let M : ℝ := max C 1
  let E : ℝ := max D 0
  have hM1 : 1 ≤ M := le_max_right _ _
  have hE0 : 0 ≤ E := le_max_right _ _
  have hWM (y : Space N) (hy : y ∈ Metric.closedBall (0 : Space N) 1) : ‖W y‖ ≤ M :=
    (hC ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hEtaE (y : Space N) (hy : y ∈ Metric.closedBall (0 : Space N) 1) : ‖eta y‖ ≤ E :=
    (hD ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  let delta : ℝ := 1 / (2 * (E + 1))
  have hd : 0 < delta := by dsimp [delta]; positivity
  let B : ℝ := p * TfcTf000.CriticalProfile.positivePowerBound (p - 1) 1 M
  have hB0 : 0 ≤ B := by
    dsimp [B, TfcTf000.CriticalProfile.positivePowerBound]
    apply mul_nonneg hp0.le
    apply mul_nonneg (by linarith : 0 ≤ p - 1)
    apply add_nonneg
    · exact Real.rpow_nonneg (by norm_num : 0 ≤ (1 : ℝ) / 2) _
    · exact Real.rpow_nonneg (by linarith : 0 ≤ M + (1 : ℝ) / 2) _
  have hpath (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) delta) (y : Space N)
      (hy : y ∈ unitBall N) : 1 / 2 ≤ W y + t * eta y ∧ W y + t * eta y ≤ M + 1 / 2 := by
    have htabs : |t| < 1 / (2 * (E + 1)) := by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, delta] using ht
    have htprod : |t| * (2 * (E + 1)) < 1 :=
      (lt_div_iff₀ (by positivity : 0 < 2 * (E + 1))).mp htabs
    have hsmall : |t * eta y| < 1 / 2 := by
      have hEta' : |eta y| ≤ E := by
        simpa only [Real.norm_eq_abs] using hEtaE y (Metric.ball_subset_closedBall hy)
      rw [abs_mul]
      have hmul := mul_le_mul_of_nonneg_left hEta' (abs_nonneg t)
      nlinarith [abs_nonneg t]
    have hWlower := hFloor y (Metric.ball_subset_closedBall hy)
    have hWupper := (le_abs_self (W y)).trans
      (show |W y| ≤ M by simpa only [Real.norm_eq_abs] using hWM y (Metric.ball_subset_closedBall hy))
    constructor <;> linarith [neg_abs_le (t * eta y), le_abs_self (t * eta y)]
  have hmassC : Continuous (fun x : Space N =>
      ∫ y in unitBall N, ‖x - y‖ ^ (alpha - (N : ℝ)) ∂lebesgue N) := by
    have hc := bareProfileKernel_continuous hN ha haN (p := (0 : ℝ)) le_rfl
      (W := fun _ => (1 : ℝ)) continuous_const.continuousOn
    have heq : bareProfileKernel N alpha 0 (fun _ => (1 : ℝ)) =
        fun x => ∫ y in unitBall N, ‖x - y‖ ^ (alpha - (N : ℝ)) ∂lebesgue N := by
      funext x
      rw [bareProfileKernel_setIntegral]
      simp only [absPow, abs_one, Real.one_rpow, mul_one]
    rw [heq] at hc
    exact hc
  obtain ⟨H, hH⟩ := hS.bddAbove_image hmassC.norm.continuousOn
  let A : ℝ := max H 0
  have hA0 : 0 ≤ A := le_max_right _ _
  have hmassBound (x : Space N) (hx : x ∈ S) :
      (∫ y in unitBall N, ‖x - y‖ ^ (alpha - (N : ℝ)) ∂lebesgue N) ≤ A :=
    (Real.le_norm_self _).trans ((hH ⟨x, hx, rfl⟩).trans (le_max_left _ _))
  refine ⟨(B * E ^ 2) * A, mul_nonneg (mul_nonneg hB0 (sq_nonneg E)) hA0,
    delta, hd, fun t ht x hx => ?_⟩
  let mu : Measure (Space N) := (lebesgue N).restrict (unitBall N)
  let K : Profile N := fun y => ‖x - y‖ ^ (alpha - (N : ℝ))
  let Ft : Profile N := fun y => K y * absPow p (trialProfile W eta t) y
  let F0 : Profile N := fun y => K y * absPow p W y
  let D0 : Profile N := fun y => K y * W y ^ (p - 1) * eta y
  have hK : Integrable K mu := bareKernelWeight_integrableOn hN ha haN x
  have hKn (y : Space N) : 0 ≤ K y := Real.rpow_nonneg (norm_nonneg _) _
  have htrialC : ContinuousOn (trialProfile W eta t) (Metric.closedBall (0 : Space N) 1) :=
    hW.add (continuous_const.continuousOn.mul hEta)
  have htPowC : ContinuousOn (absPow p (trialProfile W eta t))
      (Metric.closedBall (0 : Space N) 1) :=
    htrialC.abs.rpow_const (fun _ _ => Or.inr hp0.le)
  have h0PowC : ContinuousOn (absPow p W) (Metric.closedBall (0 : Space N) 1) :=
    hW.abs.rpow_const (fun _ _ => Or.inr hp0.le)
  have htI : Integrable Ft mu := bareProduct_row_integrable hN ha haN htPowC x
  have h0I : Integrable F0 mu := bareProduct_row_integrable hN ha haN h0PowC x
  have hdI : Integrable D0 mu :=
    (bareProfileKernel_trial_jet hN ha haN hp hW hEta hFloor x).1
  have hscaledI : Integrable (fun y => (t * p) * D0 y) mu := hdI.const_mul (t * p)
  have herror : bareProfileKernel N alpha p (trialProfile W eta t) x -
      bareProfileKernel N alpha p W x - t * (p * bareDirectionKernel N alpha p W eta x) =
      ∫ y, (Ft y - F0 y) - (t * p) * D0 y ∂mu := by
    have hdiffI : Integrable (fun y : Space N => Ft y - F0 y) mu := by
      convert htI.sub h0I using 1 <;> rfl
    have hsplit : (∫ y, (Ft y - F0 y) - (t * p) * D0 y ∂mu) =
        (∫ y, Ft y - F0 y ∂mu) - ∫ y, (t * p) * D0 y ∂mu :=
      integral_sub hdiffI hscaledI
    rw [integral_sub htI h0I, integral_const_mul] at hsplit
    rw [hsplit, bareProfileKernel_setIntegral, bareProfileKernel_setIntegral]
    change (∫ y, Ft y ∂mu) - (∫ y, F0 y ∂mu) -
      t * (p * ∫ y, D0 y ∂mu) =
      (∫ y, Ft y ∂mu) - (∫ y, F0 y ∂mu) - (t * p) * ∫ y, D0 y ∂mu
    ring
  have htBall : t ∈ Metric.ball (0 : ℝ) delta := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
  have hmem : ∀ᵐ y ∂mu, y ∈ unitBall N :=
    self_mem_ae_restrict (show MeasurableSet (unitBall N) from measurableSet_ball)
  have hbound : ∀ᵐ y ∂mu,
      ‖(Ft y - F0 y) - (t * p) * D0 y‖ ≤ (B * E ^ 2 * ‖t‖ ^ 2) * K y := by
    filter_upwards [hmem] with y hy
    have hyC := Metric.ball_subset_closedBall hy
    obtain ⟨hlo, hhi⟩ := hpath t htBall y hy
    have hWa : W y ∈ Icc (1 / 2 : ℝ) (M + 1 / 2) := by
      constructor
      · linarith [hFloor y hyC]
      · have hWupper := (le_abs_self (W y)).trans
          (show |W y| ≤ M by simpa only [Real.norm_eq_abs] using hWM y hyC)
        linarith
    have hWb : W y + t * eta y ∈ Icc (1 / 2 : ℝ) (M + 1 / 2) := ⟨hlo, hhi⟩
    have hr := positivePower_remainder hp hM1 hWa hWb
    have hWa0 : 0 < W y := lt_of_lt_of_le zero_lt_one (hFloor y hyC)
    have hWb0 : 0 < W y + t * eta y := by linarith
    have hscalar : ‖(W y + t * eta y) ^ p - W y ^ p -
        (p * W y ^ (p - 1)) * (t * eta y)‖ ≤ B * (‖t‖ ^ 2 * E ^ 2) := by
      have heq : (W y + t * eta y) - W y = t * eta y := by ring
      rw [heq, norm_mul, mul_pow] at hr
      have hη : ‖eta y‖ ^ 2 ≤ E ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hEtaE y hyC) 2
      exact hr.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hη (sq_nonneg ‖t‖)) hB0)
    have heq : (Ft y - F0 y) - (t * p) * D0 y =
        K y * ((W y + t * eta y) ^ p - W y ^ p -
          (p * W y ^ (p - 1)) * (t * eta y)) := by
      simp only [Ft, F0, D0, absPow, trialProfile, abs_of_pos hWa0, abs_of_pos hWb0]
      ring
    rw [heq, norm_mul, Real.norm_of_nonneg (hKn y)]
    exact (mul_le_mul_of_nonneg_left hscalar (hKn y)).trans_eq (by ring)
  rw [herror]
  calc
    ‖∫ y, (Ft y - F0 y) - (t * p) * D0 y ∂mu‖ ≤
        ∫ y, (B * E ^ 2 * ‖t‖ ^ 2) * K y ∂mu :=
      norm_integral_le_of_norm_le (hK.const_mul _) hbound
    _ = (B * E ^ 2 * ‖t‖ ^ 2) * ∫ y, K y ∂mu := integral_const_mul _ _
    _ ≤ (B * E ^ 2 * ‖t‖ ^ 2) * A :=
      mul_le_mul_of_nonneg_left (hmassBound x hx)
        (mul_nonneg (mul_nonneg hB0 (sq_nonneg E)) (sq_nonneg ‖t‖))
    _ = ((B * E ^ 2) * A) * ‖t‖ ^ 2 := by ring

theorem bareProfileKernel_trial_compact_differenceQuotient {N : ℕ} (hN : 1 ≤ N)
    {alpha p : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 2 < p)
    {W eta : Profile N}
    (hW : ContinuousOn W (Metric.closedBall (0 : Space N) 1))
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space N) 1))
    (hFloor : ∀ y ∈ Metric.closedBall (0 : Space N) 1, 1 ≤ W y)
    {S : Set (Space N)} (hS : IsCompact S) :
    TendstoUniformlyOn (fun t : ℝ => fun x : Space N => t⁻¹ *
        (bareProfileKernel N alpha p (trialProfile W eta t) x - bareProfileKernel N alpha p W x))
      (fun x => p * bareDirectionKernel N alpha p W eta x) (𝓝[≠] (0 : ℝ)) S := by
  obtain ⟨C, hC, delta, hd, hrem⟩ :=
    bareProfileKernel_trial_compact_remainder hN ha haN hp hW hEta hFloor hS
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon he
  let d : ℝ := min delta (epsilon / (C + 1))
  have hd0 : 0 < d := lt_min hd (div_pos he (by positivity : 0 < C + 1))
  have hsmall0 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ∈ Metric.ball (0 : ℝ) d :=
    Metric.ball_mem_nhds (0 : ℝ) hd0
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ Metric.ball (0 : ℝ) d :=
    hsmall0.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with t hne ht
  have htne : t ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hne
  have htabs : |t| < d := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
  have htδ : |t| < delta := htabs.trans_le (min_le_left _ _)
  have htε : ‖t‖ < epsilon / (C + 1) := by
    simpa only [Real.norm_eq_abs] using htabs.trans_le (min_le_right _ _)
  intro x hx
  let a : ℝ := bareProfileKernel N alpha p (trialProfile W eta t) x
  let b : ℝ := bareProfileKernel N alpha p W x
  let v : ℝ := p * bareDirectionKernel N alpha p W eta x
  have heq : t⁻¹ * (a - b) - v = (a - b - t * v) / t := by
    field_simp [htne] <;> ring
  have hpos : 0 < ‖t‖ := norm_pos_iff.mpr htne
  have hbound : ‖t⁻¹ * (a - b) - v‖ ≤ C * ‖t‖ := by
    rw [heq, norm_div]
    calc
      ‖a - b - t * v‖ / ‖t‖ ≤ C * ‖t‖ ^ 2 / ‖t‖ :=
        div_le_div_of_nonneg_right (hrem t htδ x hx) (norm_nonneg _)
      _ = C * ‖t‖ := by field_simp [hpos.ne'] <;> ring
  have hlast : C * ‖t‖ < epsilon := by
    have h := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp htε
    nlinarith [norm_nonneg t]
  rw [dist_eq_norm, norm_sub_rev]
  exact hbound.trans_lt hlast

theorem original_profile_kernel_trial_compact_differenceQuotient
    {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    {S : Set (Space params.N)} (hS : IsCompact S) :
    TendstoUniformlyOn (fun t : ℝ => fun x : Space params.N => t⁻¹ *
        (bareProfileKernel params.N params.alpha params.p
          (trialProfile (interiorProfile (params := params) w) eta t) x -
         bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) x))
      (fun x => params.p * bareDirectionKernel params.N params.alpha params.p
        (interiorProfile (params := params) w) eta x) (𝓝[≠] (0 : ℝ)) S := by
  apply bareProfileKernel_trial_compact_differenceQuotient hu.isAdmissible.1
    hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N hp
    (interiorProfile_continuousOn w hu hp) hEta
  · intro y hy
    apply interiorProfile_ge_one w hu hp
    simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  · exact hS

end TfcTf000.Pgt2NearNewton
end
end


section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.NewtonRepresentation
private theorem uniform_profile_variation_along_curve_hasDerivAt {N : ℕ}
    {F : ℝ → Space N → ℝ} {v : Profile N} {X : ℝ → Space N}
    (hX : ContinuousAt X 0) (hv : ContinuousAt v (X 0))
    (hUniform : ∀ S : Set (Space N), IsCompact S →
      TendstoUniformlyOn (fun t : ℝ => fun x : Space N => t⁻¹ * (F t x - F 0 x))
        v (𝓝[≠] (0 : ℝ)) S) :
    HasDerivAt (fun t : ℝ => F t (X t) - F 0 (X t)) (v (X 0)) 0 := by
  let S : Set (Space N) := Metric.closedBall (X 0) 1
  have hS : IsCompact S := isCompact_closedBall (X 0) 1
  have hSneigh : S ∈ 𝓝 (X 0) := Metric.closedBall_mem_nhds (X 0) zero_lt_one
  have hXlimit : Tendsto X (𝓝[≠] (0 : ℝ)) (𝓝 (X 0)) :=
    hX.tendsto.mono_left nhdsWithin_le_nhds
  have hXin : ∀ᶠ t : ℝ in 𝓝[≠] 0, X t ∈ S :=
    (hX.tendsto.eventually hSneigh).filter_mono nhdsWithin_le_nhds
  have hXwithin : Tendsto X (𝓝[≠] (0 : ℝ)) (𝓝[S] (X 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within X hXlimit hXin
  have hq : Tendsto (fun t : ℝ => t⁻¹ * (F t (X t) - F 0 (X t)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (v (X 0))) :=
    (hUniform S hS).tendsto_comp hv.continuousWithinAt hXwithin
  have hraw := (hasDerivAt_iff_tendsto_slope_zero
    (f := fun t : ℝ => F t (X t) - F 0 (X t)) (f' := v (X 0)) (x := 0)).mpr
      (by simpa only [zero_add, smul_eq_mul, sub_self, sub_zero] using hq)
  rw [hasDerivAt_iff_hasFDerivAt]
  exact HasFDerivAt.of_isLittleOTVS hraw.hasFDerivAt.isLittleOTVS

private theorem ground_dilation_hasDerivAt_coefficient {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (theta : UnitSphere params.N) (x : Space params.N) :
    HasDerivAt (fun s : ℝ => potential params u (s • x))
      (‖x‖ * deriv (fun r : ℝ => potential params u (r • theta.1)) ‖x‖) 1 := by
  by_cases hx : x = 0
  · subst x
    simpa only [smul_zero, norm_zero, zero_mul] using
      (hasDerivAt_const (1 : ℝ) (potential params u (0 : Space params.N)))
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hRay0 := TfcTf000.NewtonDifferentiation.ground_potential_hasDerivAt
    hu hN ha w theta hnorm
  have hRay := hRay0.congr_deriv hRay0.deriv.symm
  have hscale : HasDerivAt (fun s : ℝ => s * ‖x‖) ‖x‖ 1 := by
    have hraw := (hasDerivAt_id (1 : ℝ)).mul_const ‖x‖
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hraw.congr_deriv (one_mul ‖x‖)).hasFDerivAt.isLittleOTVS.congr_left
      fun s => by simp only [id_eq]
  have hRayAt : HasDerivAt (fun r : ℝ => potential params u (r • theta.1))
      (deriv (fun r : ℝ => potential params u (r • theta.1)) ‖x‖)
      ((1 : ℝ) * ‖x‖) := by
    simpa only [one_mul] using hRay
  have hjet := hRayAt.comp (1 : ℝ) hscale
  have hcoef : deriv (fun r : ℝ => potential params u (r • theta.1)) ‖x‖ * ‖x‖ =
      ‖x‖ * deriv (fun r : ℝ => potential params u (r • theta.1)) ‖x‖ := mul_comm _ _
  have hfunction : ∀ s : ℝ, potential params u (s • x) =
      potential params u ((s * ‖x‖) • theta.1) := by
    intro s
    apply TfcTf000.NearNewtonAnchor.solution_potential_radial
      hu.isSolution hu.isAdmissible w
    simp only [norm_smul, Real.norm_eq_abs, htheta, mul_one, abs_mul, abs_norm]
  have heq : (fun s : ℝ => potential params u (s • x)) =ᶠ[𝓝 (1 : ℝ)]
      (fun r : ℝ => potential params u (r • theta.1)) ∘ (fun s : ℝ => s * ‖x‖) :=
    Eventually.of_forall hfunction
  have htransfer := (hjet.congr_deriv hcoef).congr_of_eventuallyEq heq
  rw [hasDerivAt_iff_hasFDerivAt]
  exact HasFDerivAt.of_isLittleOTVS htransfer.hasFDerivAt.isLittleOTVS

theorem original_potential_dilation_hasDerivAt {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (theta : UnitSphere params.N) (x : Space params.N) :
    HasDerivAt (fun s : ℝ => potential params u (s • x))
      (deriv (fun s : ℝ => potential params u (s • x)) 1) 1 := by
  have hjet := ground_dilation_hasDerivAt_coefficient w hu hN ha theta x
  exact hjet.congr_deriv hjet.deriv.symm

theorem original_potential_dilation_deriv_eq {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (theta : UnitSphere params.N) (x : Space params.N) :
    deriv (fun s : ℝ => potential params u (s • x)) 1 =
      ‖x‖ * deriv (fun r : ℝ => potential params u (r • theta.1)) ‖x‖ := by
  exact (ground_dilation_hasDerivAt_coefficient w hu hN ha theta x).deriv

theorem original_potential_dilation_deriv_continuous {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (theta : UnitSphere params.N) :
    Continuous (fun x : Space params.N =>
      deriv (fun s : ℝ => potential params u (s • x)) 1) := by
  have hcont : Continuous (fun x : Space params.N =>
      ‖x‖ * deriv (fun r : ℝ => potential params u (r • theta.1)) ‖x‖) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hRay : ContinuousAt (deriv (fun r : ℝ => potential params u (r • theta.1))) ‖x‖ := by
      by_cases hx : ‖x‖ = 0
      · rw [hx]
        obtain ⟨L, hL, hlim, hd⟩ :=
          TfcTf000.NewtonCenterSecond.ground_potential_hasDerivAt_deriv_zero hu hN ha w theta
        exact hd.continuousAt
      · exact TfcTf000.NewtonDifferentiation.solution_potential_deriv_continuousAt
          hu.isSolution hu.isAdmissible hN ha w theta
          (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx))
    have hNorm : ContinuousAt (fun y : Space params.N => ‖y‖) x :=
      continuous_norm.continuousAt
    exact hNorm.mul (hRay.comp (f := fun y : Space params.N => ‖y‖) hNorm)
  exact hcont.congr fun x => (original_potential_dilation_deriv_eq w hu hN ha theta x).symm

def originalEulerianPotentialJet {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N) (e : Space params.N)
    (x : Space params.N) : ℝ :=
  2 * profileRadiusLogJet params.N params.alpha params.p
      (interiorProfile (params := params) w) eta e * potential params u x +
    rieszConstant params.N 2 * (jumpValue params.p params.q) ^ params.p *
      w.supportRadius ^ 2 * params.p *
      bareDirectionKernel params.N 2 params.p (interiorProfile (params := params) w) eta
        (w.supportRadius⁻¹ • x) -
    profileRadiusLogJet params.N params.alpha params.p
      (interiorProfile (params := params) w) eta e *
      deriv (fun s : ℝ => potential params u (s • x)) 1

theorem originalEulerianPotentialJet_continuous {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp : 2 < params.p) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    {e : Space params.N} (he : ‖e‖ = 1) :
    Continuous (originalEulerianPotentialJet (params := params) w eta e) := by
  let theta : UnitSphere params.N := ⟨e, by
    simpa only [Metric.mem_sphere, dist_zero_right] using he⟩
  have ha0 : 0 < (2 : ℝ) := by rw [← ha]; exact hu.isAdmissible.alpha_pos
  have haN : (2 : ℝ) < (params.N : ℝ) := by rw [← ha]; exact hu.isAdmissible.alpha_lt_N
  have hDir : Continuous (bareDirectionKernel params.N 2 params.p
      (interiorProfile (params := params) w) eta) :=
    bareDirectionKernel_continuous hu.isAdmissible.1 ha0 haN hp
      (interiorProfile_continuousOn w hu hp) hEta
  have hDirScaled : Continuous (fun x : Space params.N =>
      bareDirectionKernel params.N 2 params.p (interiorProfile (params := params) w) eta
        (w.supportRadius⁻¹ • x)) :=
    hDir.comp (continuous_const_smul (T := Space params.N) w.supportRadius⁻¹)
  have hDilation := original_potential_dilation_deriv_continuous w hu hN ha theta
  have hV := hu.isSolution.potential_continuous hu.isAdmissible
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p
    (interiorProfile (params := params) w) eta e
  let C : ℝ := rieszConstant params.N 2 * (jumpValue params.p params.q) ^ params.p *
    w.supportRadius ^ 2 * params.p
  have hcont : Continuous (fun x : Space params.N =>
      2 * d * potential params u x +
        C * bareDirectionKernel params.N 2 params.p (interiorProfile (params := params) w) eta
          (w.supportRadius⁻¹ • x) -
        d * deriv (fun s : ℝ => potential params u (s • x)) 1) :=
    ((hV.const_mul (2 * d)).add (hDirScaled.const_mul C)).sub (hDilation.const_mul d)
  change Continuous (fun x : Space params.N =>
    2 * d * potential params u x +
      C * bareDirectionKernel params.N 2 params.p (interiorProfile (params := params) w) eta
        (w.supportRadius⁻¹ • x) -
      d * deriv (fun s : ℝ => potential params u (s • x)) 1)
  exact hcont

theorem original_trial_potential_hasDerivAt_eulerian {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp : 2 < params.p) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    {e : Space params.N} (he : ‖e‖ = 1) (x : Space params.N) :
    HasDerivAt (fun t : ℝ => potential params (trialPhysicalProfile w eta e t) x)
      (originalEulerianPotentialJet (params := params) w eta e x) 0 := by
  let W : Profile params.N := interiorProfile (params := params) w
  let L : ℝ := jumpValue params.p params.q
  let R0 : ℝ := w.supportRadius
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p W eta e
  let R : ℝ → ℝ := fun t => profileRadius params.N params.alpha params.p params.q
    (trialProfile W eta t) e
  let K : Profile params.N := bareProfileKernel params.N 2 params.p W
  let F : ℝ → Space params.N → ℝ := fun t =>
    bareProfileKernel params.N 2 params.p (trialProfile W eta t)
  let A : Profile params.N := bareDirectionKernel params.N 2 params.p W eta
  let C : ℝ := rieszConstant params.N 2 * L ^ params.p * R0 ^ 2
  let Ct : ℝ → ℝ := fun t => rieszConstant params.N 2 * L ^ params.p * (R t) ^ 2
  let X : ℝ → Space params.N := fun t => (R t)⁻¹ • x
  let s : ℝ → ℝ := fun t => R0 * (R t)⁻¹
  let B : ℝ := deriv (fun z : ℝ => potential params u (z • x)) 1
  let theta : UnitSphere params.N := ⟨e, by
    simpa only [Metric.mem_sphere, dist_zero_right] using he⟩
  have hRpos : 0 < R0 := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hLpos : 0 < L := TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have ha0 : 0 < (2 : ℝ) := by rw [← ha]; exact hu.isAdmissible.alpha_pos
  have haN : (2 : ℝ) < (params.N : ℝ) := by rw [← ha]; exact hu.isAdmissible.alpha_lt_N
  have hCpos : 0 < C :=
    mul_pos (mul_pos (rieszConstant_pos ha0 haN) (Real.rpow_pos_of_pos hLpos params.p))
      (sq_pos_of_pos hRpos)
  have hzero : trialProfile W eta 0 = W := by
    funext y
    simp only [trialProfile, zero_mul, add_zero]
  have hFzero : F 0 = K := by
    dsimp only [F, K]
    rw [hzero]
  have hRzero : R 0 = R0 := by
    dsimp only [R]
    rw [hzero]
    exact original_profileRadius_eq w hu hp he
  have hRadius : HasDerivAt R (R0 * d) 0 := by
    have hjet := original_profile_radius_trial_jet w hu hp hEta he
    have hcoef : -(w.supportRadius / params.alpha) *
        (params.p * bareDirectionKernel params.N params.alpha params.p W eta e /
          bareProfileKernel params.N params.alpha params.p W e) = R0 * d := by
      dsimp only [d, profileRadiusLogJet, R0]
      ring
    exact hjet.congr_deriv hcoef
  have hRne : R 0 ≠ 0 := by rw [hRzero]; exact hRpos.ne'
  have hXzero : X 0 = R0⁻¹ • x := by
    dsimp only [X]
    rw [hRzero]
  have hs0 : s 0 = 1 := by
    dsimp only [s]
    rw [hRzero, mul_inv_cancel₀ hRpos.ne']
  have hInv : ContinuousAt (fun t : ℝ => (R t)⁻¹) 0 :=
    hRadius.continuousAt.inv₀ hRne
  have hX : ContinuousAt X 0 :=
    hInv.smul (continuousAt_const : ContinuousAt (fun _ : ℝ => x) 0)
  have hDir : Continuous A :=
    bareDirectionKernel_continuous hu.isAdmissible.1 ha0 haN hp
      (interiorProfile_continuousOn w hu hp) hEta
  have hv : ContinuousAt (fun z : Space params.N => params.p * A z) (X 0) :=
    hDir.continuousAt.const_mul params.p
  have hUniform : ∀ S : Set (Space params.N), IsCompact S →
      TendstoUniformlyOn (fun t : ℝ => fun z : Space params.N => t⁻¹ * (F t z - F 0 z))
        (fun z => params.p * A z) (𝓝[≠] (0 : ℝ)) S := by
    intro S hS
    have h := original_profile_kernel_trial_compact_differenceQuotient w hu hp hEta hS
    rw [ha] at h
    simpa only [F, A, W, hzero] using h
  have hVar0 := uniform_profile_variation_along_curve_hasDerivAt hX hv hUniform
  rw [hFzero, hXzero] at hVar0
  have hScale : ∀ y : Space params.N, potential params u (R0 • y) = C * K y := by
    intro y
    have h := original_profile_potential_scale w hu hp y
    rw [ha, Real.rpow_two] at h
    exact h
  have hs : HasDerivAt s (-d) 0 := by
    have hraw := (hRadius.inv hRne).const_mul R0
    have hcoef : R0 * (-(R0 * d) / (R 0) ^ 2) = -d := by
      rw [hRzero]
      field_simp [hRpos.ne'] <;> ring
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hraw.congr_deriv hcoef).hasFDerivAt.isLittleOTVS
  have hDilation0 : HasDerivAt (fun z : ℝ => potential params u (z • x)) B (s 0) := by
    rw [hs0]
    exact original_potential_dilation_hasDerivAt w hu hN ha theta x
  have hBaseValue : ∀ t : ℝ, K (X t) = potential params u (s t • x) / C := by
    intro t
    apply (eq_div_iff hCpos.ne').mpr
    have h := hScale (X t)
    dsimp only [X] at h
    rw [smul_smul] at h
    calc
      K (X t) * C = C * K (X t) := mul_comm _ _
      _ = potential params u (s t • x) := h.symm
  have hBase : HasDerivAt (fun t : ℝ => K (X t)) ((-d * B) / C) 0 := by
    have hraw := (hDilation0.comp 0 hs).div_const C
    have hcoef : B * (-d) / C = (-d * B) / C := by ring
    have heq : (fun t : ℝ => K (X t)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => potential params u (s t • x) / C) :=
      Eventually.of_forall hBaseValue
    have htransfer := (hraw.congr_deriv hcoef).congr_of_eventuallyEq heq
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS htransfer.hasFDerivAt.isLittleOTVS
  have hMoving : HasDerivAt (fun t : ℝ => F t (X t))
      (params.p * A (R0⁻¹ • x) + (-d * B) / C) 0 := by
    have hraw := hVar0.add hBase
    have heq : (fun t : ℝ => F t (X t)) =ᶠ[𝓝 (0 : ℝ)]
        ((fun t : ℝ => F t (X t) - K (X t)) + (fun t : ℝ => K (X t))) :=
      Eventually.of_forall fun t => by
        simp only [Pi.add_apply, sub_add_cancel]
    have htransfer := hraw.congr_of_eventuallyEq heq
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS htransfer.hasFDerivAt.isLittleOTVS
  have hCtzero : Ct 0 = C := by
    dsimp only [Ct, C]
    rw [hRzero]
  have hCt : HasDerivAt Ct (2 * d * C) 0 := by
    have hraw := (hRadius.pow 2).const_mul (rieszConstant params.N 2 * L ^ params.p)
    have hcoef : (rieszConstant params.N 2 * L ^ params.p) *
        ((2 : ℝ) * (R 0) ^ (2 - 1) * (R0 * d)) = 2 * d * C := by
      rw [hRzero]
      norm_num [C]
      ring
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hraw.congr_deriv hcoef).hasFDerivAt.isLittleOTVS
  have hVx : potential params u x = C * K (R0⁻¹ • x) := by
    have h := hScale (R0⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul] at h
    exact h
  have hFbase : F 0 (X 0) = K (R0⁻¹ • x) := by rw [hFzero, hXzero]
  have hcoef : (2 * d * C) * F 0 (X 0) +
      Ct 0 * (params.p * A (R0⁻¹ • x) + (-d * B) / C) =
      originalEulerianPotentialJet (params := params) w eta e x := by
    rw [hFbase, hCtzero]
    change (2 * d * C) * K (R0⁻¹ • x) +
      C * (params.p * A (R0⁻¹ • x) + (-d * B) / C) =
      2 * d * potential params u x + C * params.p * A (R0⁻¹ • x) - d * B
    rw [hVx]
    field_simp [hCpos.ne'] <;> ring
  have hPotentialEq : (fun t : ℝ => potential params (trialPhysicalProfile w eta e t) x) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => Ct t * F t (X t)) := by
    filter_upwards [original_trial_potential_near_zero w hu hp hEta he] with t ht
    have h := (ht.2 x).2
    rw [ha, Real.rpow_two] at h
    dsimp only [Ct, F, X, R, W, L]
    rw [ha]
    exact h
  have hraw := hCt.mul hMoving
  have htransfer := (hraw.congr_deriv hcoef).congr_of_eventuallyEq hPotentialEq
  rw [hasDerivAt_iff_hasFDerivAt]
  exact HasFDerivAt.of_isLittleOTVS htransfer.hasFDerivAt.isLittleOTVS

end TfcTf000.Pgt2NearNewton
end
end


section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.NewtonRepresentation
def matchedTrialProfile {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N) (e : Space params.N)
    (t : ℝ) (x : Space params.N) : ℝ :=
  trialInverse params.p params.q
    (jumpLevel params.p params.q *
      bareProfileKernel params.N params.alpha params.p
        (trialProfile (interiorProfile (params := params) w) eta t) x /
      bareProfileKernel params.N params.alpha params.p
        (trialProfile (interiorProfile (params := params) w) eta t) e) /
    jumpValue params.p params.q

def matchedProfileDerivative {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N) (e x : Space params.N) : ℝ :=
  jumpLevel params.p params.q * params.p /
      (jumpValue params.p params.q *
        deriv (boundaryNonlinearity params.p params.q)
          (jumpValue params.p params.q * interiorProfile (params := params) w x)) *
    (bareDirectionKernel params.N params.alpha params.p (interiorProfile (params := params) w) eta x /
        bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) e -
      bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) x *
        bareDirectionKernel params.N params.alpha params.p (interiorProfile (params := params) w) eta e /
        (bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) e) ^ 2)

theorem original_trialInverse_inner_eq {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {x : Space params.N} (hx : ‖x‖ ≤ 1) :
    trialInverse params.p params.q (potential params u (w.supportRadius • x)) =
      jumpValue params.p params.q * interiorProfile (params := params) w x := by
  have hL : 0 < jumpValue params.p params.q :=
    TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hW := interiorProfile_ge_one w hu hp hx
  have hLower : trialLower params.p params.q ≤
      jumpValue params.p params.q * interiorProfile (params := params) w x := by
    have hLow := (trialLower_bounds hp hu.isAdmissible.q_gt_p).2.2.le
    have hProduct := mul_le_mul_of_nonneg_left hW hL.le
    rw [mul_one] at hProduct
    exact hLow.trans hProduct
  rw [← interiorProfile_equation w hu hp hx]
  exact trialInverse_left hp hu.isAdmissible.q_gt_p hLower

theorem original_inner_forward_derivative_pos {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {x : Space params.N} (hx : ‖x‖ ≤ 1) :
    0 < deriv (boundaryNonlinearity params.p params.q)
      (jumpValue params.p params.q * interiorProfile (params := params) w x) := by
  have hL : 0 < jumpValue params.p params.q :=
    TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hW := interiorProfile_ge_one w hu hp hx
  apply TfcTf000.Endpoint.boundary_derivative_pos_on_jump_branch hp hu.isAdmissible.q_gt_p
  have hProduct := mul_le_mul_of_nonneg_left hW hL.le
  simpa only [mul_one] using hProduct

theorem original_matchedTrialProfile_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {eta : Profile params.N} {e x : Space params.N} (he : ‖e‖ = 1) (hx : ‖x‖ ≤ 1) :
    matchedTrialProfile (params := params) w eta e 0 x = interiorProfile (params := params) w x := by
  have hL : 0 < jumpValue params.p params.q :=
    TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hzero : trialProfile (interiorProfile (params := params) w) eta 0 =
      interiorProfile (params := params) w := by
    funext y
    simp only [trialProfile, zero_mul, add_zero]
  dsimp only [matchedTrialProfile]
  rw [hzero, ← original_profile_normalized_potential w hu hp he x,
    original_trialInverse_inner_eq w hu hp hx]
  field_simp [hL.ne']

theorem original_matchedTrialProfile_hasDerivAt {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp : 2 < params.p) {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    {e x : Space params.N} (he : ‖e‖ = 1) (hx : ‖x‖ ≤ 1) :
    HasDerivAt (fun t : ℝ => matchedTrialProfile (params := params) w eta e t x)
      (matchedProfileDerivative (params := params) w eta e x) 0 := by
  let W : Profile params.N := interiorProfile (params := params) w
  let L : ℝ := jumpValue params.p params.q
  let beta : ℝ := jumpLevel params.p params.q
  let K : Profile params.N := bareProfileKernel params.N params.alpha params.p W
  let A : Profile params.N := bareDirectionKernel params.N params.alpha params.p W eta
  let F : ℝ → Space params.N → ℝ := fun t =>
    bareProfileKernel params.N params.alpha params.p (trialProfile W eta t)
  let H : ℝ → ℝ := fun t => beta * F t x / F t e
  let fp : ℝ := deriv (boundaryNonlinearity params.p params.q) (L * W x)
  have hL : 0 < L := TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hQ : 0 < K e := original_profile_boundary_kernel_pos w hu hp he
  have hfp : 0 < fp := original_inner_forward_derivative_pos w hu hp hx
  have hzero : trialProfile W eta 0 = W := by
    funext y
    simp only [trialProfile, zero_mul, add_zero]
  have hFzero : F 0 = K := by dsimp only [F, K]; rw [hzero]
  have hFne : F 0 e ≠ 0 := by rw [hFzero]; exact hQ.ne'
  have hFx : HasDerivAt (fun t : ℝ => F t x) (params.p * A x) 0 :=
    (original_profile_kernel_trial_jet w hu hp hEta x).2
  have hFe : HasDerivAt (fun t : ℝ => F t e) (params.p * A e) 0 :=
    (original_profile_kernel_trial_jet w hu hp hEta e).2
  have hH : HasDerivAt H
      ((beta * (params.p * A x) * K e - (beta * K x) * (params.p * A e)) /
        (K e) ^ 2) 0 := by
    have hraw := (hFx.const_mul beta).div hFe hFne
    have hcoef : (beta * (params.p * A x) * F 0 e -
        (beta * F 0 x) * (params.p * A e)) / (F 0 e) ^ 2 =
        (beta * (params.p * A x) * K e - (beta * K x) * (params.p * A e)) /
          (K e) ^ 2 := by rw [hFzero]
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS (hraw.congr_deriv hcoef).hasFDerivAt.isLittleOTVS
  have hHzero : H 0 = potential params u (w.supportRadius • x) := by
    dsimp only [H]
    rw [hFzero]
    exact (original_profile_normalized_potential w hu hp he x).symm
  have hR : 0 < w.supportRadius := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hNorm : ‖w.supportRadius • x‖ ≤ w.supportRadius := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx hR.le
  have hLevel := ground_potential_ge_level_closed w hu hp hNorm
  have hCut : boundaryNonlinearity params.p params.q (trialLower params.p params.q) <
      potential params u (w.supportRadius • x) :=
    (trialCutoff_lt_beta hp hu.isAdmissible.q_gt_p).trans_le hLevel
  have hInv : HasDerivAt (trialInverse params.p params.q) fp⁻¹ (H 0) := by
    rw [hHzero]
    have hraw := trialInverse_hasDerivAt hp hu.isAdmissible.q_gt_p hCut
    rw [original_trialInverse_inner_eq w hu hp hx] at hraw
    exact hraw
  have hraw := (hInv.comp 0 hH).div_const L
  have hcoef : (fp⁻¹ *
      ((beta * (params.p * A x) * K e - (beta * K x) * (params.p * A e)) /
        (K e) ^ 2)) / L = matchedProfileDerivative (params := params) w eta e x := by
    dsimp only [matchedProfileDerivative, fp, L, W, beta, K, A]
    field_simp [hL.ne', hQ.ne', hfp.ne'] <;> ring
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact (hraw.congr_deriv hcoef).hasFDerivAt.isLittleOTVS.congr_left fun t => by
    rfl

theorem original_matched_kernel_eulerian_bulk {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp : 2 < params.p) (ha : params.alpha = 2)
    {eta : Profile params.N} {e x : Space params.N} (he : ‖e‖ = 1) (hx : ‖x‖ ≤ 1)
    (hKernel : eta x = matchedProfileDerivative (params := params) w eta e x) :
    originalEulerianPotentialJet (params := params) w eta e (w.supportRadius • x) +
      profileRadiusLogJet params.N params.alpha params.p (interiorProfile (params := params) w) eta e *
        deriv (fun s : ℝ => potential params u (s • (w.supportRadius • x))) 1 =
      jumpValue params.p params.q *
        deriv (boundaryNonlinearity params.p params.q)
          (jumpValue params.p params.q * interiorProfile (params := params) w x) * eta x := by
  have hR : 0 < w.supportRadius := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hL : 0 < jumpValue params.p params.q :=
    TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hfp := original_inner_forward_derivative_pos w hu hp hx
  have hQ := original_profile_boundary_kernel_pos w hu hp he
  rw [ha] at hQ
  have hScale := original_profile_potential_scale w hu hp x
  rw [ha, Real.rpow_two] at hScale
  have hBoundary := original_profile_boundary_scale w hu hp he
  rw [ha, Real.rpow_two] at hBoundary
  have hKernel' : eta x =
      jumpLevel params.p params.q * params.p /
        (jumpValue params.p params.q * deriv (boundaryNonlinearity params.p params.q)
          (jumpValue params.p params.q * interiorProfile (params := params) w x)) *
      (bareDirectionKernel params.N 2 params.p (interiorProfile (params := params) w) eta x /
        bareProfileKernel params.N 2 params.p (interiorProfile (params := params) w) e -
        bareProfileKernel params.N 2 params.p (interiorProfile (params := params) w) x *
          bareDirectionKernel params.N 2 params.p (interiorProfile (params := params) w) eta e /
          (bareProfileKernel params.N 2 params.p (interiorProfile (params := params) w) e) ^ 2) := by
    simpa only [matchedProfileDerivative, ha] using hKernel
  dsimp only [originalEulerianPotentialJet, profileRadiusLogJet]
  rw [ha, smul_smul, inv_mul_cancel₀ hR.ne', one_smul, hScale, hKernel', hBoundary]
  field_simp [hQ.ne', hL.ne', hfp.ne'] <;> ring

theorem original_matched_kernel_eulerian_boundary {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp : 2 < params.p) (ha : params.alpha = 2)
    {eta : Profile params.N} {e : Space params.N} (he : ‖e‖ = 1)
    (hBoundary : eta e = 0)
    (hKernel : eta e = matchedProfileDerivative (params := params) w eta e e) :
    originalEulerianPotentialJet (params := params) w eta e (w.supportRadius • e) =
      -profileRadiusLogJet params.N params.alpha params.p
        (interiorProfile (params := params) w) eta e *
        deriv (fun s : ℝ => potential params u (s • (w.supportRadius • e))) 1 := by
  have hbulk := original_matched_kernel_eulerian_bulk w hu hp ha he he.le hKernel
  rw [hBoundary, mul_zero] at hbulk
  linarith

private theorem positive_scale_power_derivative {L W p : ℝ}
    (hL : 0 < L) (hW : 0 < W) :
    L * (L * W) ^ (p - 1) = L ^ p * W ^ (p - 1) := by
  rw [Real.mul_rpow hL.le hW.le]
  have hPower : L ^ p = L ^ (p - 1) * L := by
    calc
      L ^ p = L ^ ((p - 1) + 1) := by congr 1; ring
      _ = L ^ (p - 1) * L := by rw [Real.rpow_add hL, Real.rpow_one]
  rw [hPower]
  ring

theorem original_matched_kernel_density_source {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp : 2 < params.p) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (theta : UnitSphere params.N) {eta : Profile params.N}
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    {x : Space params.N} (hx : ‖x‖ ≤ 1) :
    deriv (trialDensity params.p params.q) (potential params u (w.supportRadius • x)) *
        originalEulerianPotentialJet (params := params) w eta theta.1 (w.supportRadius • x) =
      (jumpValue params.p params.q) ^ params.p *
        (params.p * (interiorProfile (params := params) w x) ^ (params.p - 1) * eta x -
          profileRadiusLogJet params.N params.alpha params.p
            (interiorProfile (params := params) w) eta theta.1 * ‖x‖ *
            newtonInnerDensityDerivative (params := params) w theta ‖x‖) := by
  let L : ℝ := jumpValue params.p params.q
  let R : ℝ := w.supportRadius
  let W : ℝ := interiorProfile (params := params) w x
  let V : ℝ := potential params u (R • x)
  let fp : ℝ := deriv (boundaryNonlinearity params.p params.q) (L * W)
  let b : ℝ := deriv (trialDensity params.p params.q) V
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p
    (interiorProfile (params := params) w) eta theta.1
  let D : ℝ := deriv (fun s : ℝ => potential params u (s • (R • x))) 1
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hL : 0 < L := TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (interiorProfile_ge_one w hu hp hx)
  have hfp : 0 < fp := original_inner_forward_derivative_pos w hu hp hx
  have hLp : 0 < L ^ params.p := Real.rpow_pos_of_pos hL _
  have hTheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hxClosed : x ∈ Metric.closedBall (0 : Space params.N) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hbulk := original_matched_kernel_eulerian_bulk w hu hp ha hTheta hx (hKernel hxClosed)
  have hZ : originalEulerianPotentialJet (params := params) w eta theta.1 (R • x) =
      L * fp * eta x - d * D := by
    change originalEulerianPotentialJet (params := params) w eta theta.1 (R • x) + d * D =
      L * fp * eta x at hbulk
    linarith
  have hNorm : ‖R • x‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx hR.le
  have hLevel := ground_potential_ge_level_closed w hu hp hNorm
  have hCut : boundaryNonlinearity params.p params.q (trialLower params.p params.q) < V :=
    (trialCutoff_lt_beta hp hu.isAdmissible.q_gt_p).trans_le hLevel
  have hb : b = params.p * (L * W) ^ (params.p - 1) / fp := by
    have hDensity := trialDensity_hasDerivAt hp hu.isAdmissible.q_gt_p hCut
    rw [original_trialInverse_inner_eq w hu hp hx] at hDensity
    exact hDensity.deriv
  have hFirst : b * (L * fp * eta x) =
      L ^ params.p * (params.p * W ^ (params.p - 1) * eta x) := by
    rw [hb]
    calc
      (params.p * (L * W) ^ (params.p - 1) / fp) * (L * fp * eta x) =
          params.p * (L * (L * W) ^ (params.p - 1)) * eta x := by
        field_simp [hfp.ne'] <;> ring
      _ = L ^ params.p * (params.p * W ^ (params.p - 1) * eta x) := by
        rw [positive_scale_power_derivative hL hW]
        ring
  have hDilation : D = R * ‖x‖ *
      deriv (fun r : ℝ => potential params u (r • theta.1)) (R * ‖x‖) := by
    have hD0 := original_potential_dilation_deriv_eq w hu hN ha theta (R • x)
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hR] using hD0
  have hRayValue : potential params u ((R * ‖x‖) • theta.1) = V := by
    apply TfcTf000.NearNewtonAnchor.solution_potential_radial hu.isSolution hu.isAdmissible w
    simp only [norm_smul, Real.norm_eq_abs, hTheta, abs_mul, abs_of_pos hR, abs_norm, mul_one]
  have hCoordinate : L ^ params.p * ‖x‖ *
      newtonInnerDensityDerivative (params := params) w theta ‖x‖ = b * D := by
    dsimp only [newtonInnerDensityDerivative]
    change L ^ params.p * ‖x‖ *
      (R * deriv (trialDensity params.p params.q)
        (potential params u ((R * ‖x‖) • theta.1)) *
        deriv (fun r : ℝ => potential params u (r • theta.1)) (R * ‖x‖) / L ^ params.p) = b * D
    rw [hRayValue, hDilation]
    change L ^ params.p * ‖x‖ *
      (R * b * deriv (fun r : ℝ => potential params u (r • theta.1)) (R * ‖x‖) /
        L ^ params.p) = b * (R * ‖x‖ *
          deriv (fun r : ℝ => potential params u (r • theta.1)) (R * ‖x‖))
    field_simp [hLp.ne'] <;> ring
  change b * originalEulerianPotentialJet (params := params) w eta theta.1 (R • x) =
    L ^ params.p * (params.p * W ^ (params.p - 1) * eta x -
      d * ‖x‖ * newtonInnerDensityDerivative (params := params) w theta ‖x‖)
  calc
    b * originalEulerianPotentialJet (params := params) w eta theta.1 (R • x) =
        b * (L * fp * eta x) - d * (b * D) := by rw [hZ]; ring
    _ = L ^ params.p * (params.p * W ^ (params.p - 1) * eta x) -
        d * (L ^ params.p * ‖x‖ * newtonInnerDensityDerivative (params := params) w theta ‖x‖) := by
      rw [hFirst, ← hCoordinate]
    _ = L ^ params.p * (params.p * W ^ (params.p - 1) * eta x -
        d * ‖x‖ * newtonInnerDensityDerivative (params := params) w theta ‖x‖) := by ring

end TfcTf000.Pgt2NearNewton
end
end
