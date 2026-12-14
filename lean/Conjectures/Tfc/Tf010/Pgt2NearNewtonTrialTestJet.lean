import Conjectures.Tfc.Tf010.Pgt2NearNewtonPhysicalTrial
import Conjectures.Tfc.Tf010.Pgt2NearNewtonTrialKernel
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar
open TfcTf000.Endpoint (unitBall)


def testProfileIntegrand (N : ℕ) (p : ℝ) (W eta phi : Profile N)
    (z : ℝ × ℝ) (y : Space N) : ℝ :=
  absPow p (trialProfile W eta z.1) y * phi (z.2 • y)

def testProfileDifferential (N : ℕ) (p : ℝ) (W eta phi : Profile N)
    (z : ℝ × ℝ) (y : Space N) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (p * (W y + z.1 * eta y) ^ (p - 1) * eta y * phi (z.2 • y)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      ((W y + z.1 * eta y) ^ p * (fderiv ℝ phi (z.2 • y)) y)

def trialTestMoment (N : ℕ) (p : ℝ) (W eta phi : Profile N)
    (z : ℝ × ℝ) : ℝ :=
  ∫ y in unitBall N, testProfileIntegrand N p W eta phi z y ∂lebesgue N

theorem trialTestMoment_hasFDerivAt {N : ℕ} {p : ℝ} (hp : 2 < p)
    {W eta phi : Profile N}
    (hW : ContinuousOn W (Metric.closedBall (0 : Space N) 1))
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space N) 1))
    (hFloor : ∀ y ∈ Metric.closedBall (0 : Space N) 1, 1 ≤ W y)
    (hPhi : ContDiff ℝ 1 phi) (R : ℝ) :
    IntegrableOn (testProfileDifferential N p W eta phi (0, R))
        (unitBall N) (lebesgue N) ∧
      HasFDerivAt (trialTestMoment N p W eta phi)
        (∫ y in unitBall N, testProfileDifferential N p W eta phi (0, R) y
          ∂lebesgue N) (0, R) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 <= p - 1 := by linarith
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by
    unfold lebesgue
    infer_instance
  let mu : Measure (Space N) := (lebesgue N).restrict (unitBall N)
  let F : (ℝ × ℝ) → Space N → ℝ := testProfileIntegrand N p W eta phi
  let F' : (ℝ × ℝ) → Space N → (ℝ × ℝ) →L[ℝ] ℝ :=
    testProfileDifferential N p W eta phi
  have hBaseCont (z : ℝ × ℝ) :
      ContinuousOn (fun y => W y + z.1 * eta y) (Metric.closedBall (0 : Space N) 1) :=
    hW.add (continuousOn_const.mul hEta)
  have hRayCont (r : ℝ) : Continuous (fun y : Space N => r • y) :=
    continuous_const_smul r
  have hPhiDerivCont : Continuous (fderiv ℝ phi) :=
    (contDiff_one_iff_fderiv.mp hPhi).2
  have hFcont (z : ℝ × ℝ) :
      ContinuousOn (F z) (Metric.closedBall (0 : Space N) 1) := by
    convert ((hBaseCont z).abs.rpow_const (fun _ _ => Or.inr hp0.le)).mul
      (hPhi.continuous.comp (hRayCont z.2)).continuousOn using 1 <;> rfl
  have hF'cont (z : ℝ × ℝ) :
      ContinuousOn (F' z) (Metric.closedBall (0 : Space N) 1) := by
    have hCoeff1 : ContinuousOn (fun y =>
        p * (W y + z.1 * eta y) ^ (p - 1) * eta y * phi (z.2 • y))
        (Metric.closedBall (0 : Space N) 1) :=
      ((continuousOn_const.mul ((hBaseCont z).rpow_const (fun _ _ => Or.inr hp1))).mul
        hEta).mul (hPhi.continuous.comp (hRayCont z.2)).continuousOn
    have hGrad : Continuous (fun y : Space N => (fderiv ℝ phi (z.2 • y)) y) :=
      (hPhiDerivCont.comp (hRayCont z.2)).clm_apply continuous_id
    have hCoeff2 : ContinuousOn (fun y =>
        (W y + z.1 * eta y) ^ p * (fderiv ℝ phi (z.2 • y)) y)
        (Metric.closedBall (0 : Space N) 1) :=
      ((hBaseCont z).rpow_const (fun _ _ => Or.inr hp0.le)).mul hGrad.continuousOn
    have hFst : Continuous (fun a : ℝ =>
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a) :=
      (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous
    have hSnd : Continuous (fun a : ℝ =>
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight a) :=
      (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ
        (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous
    convert (hFst.comp_continuousOn hCoeff1).add
      (hSnd.comp_continuousOn hCoeff2) using 1 <;> rfl
  have hFI : Integrable (F (0, R)) mu :=
    ((hFcont (0, R)).integrableOn_compact (μ := lebesgue N)
      (isCompact_closedBall (0 : Space N) 1)).mono_set Metric.ball_subset_closedBall
  have hF'0I : Integrable (F' (0, R)) mu :=
    ((hF'cont (0, R)).integrableOn_compact (μ := lebesgue N)
      (isCompact_closedBall (0 : Space N) 1)).mono_set Metric.ball_subset_closedBall
  have hFmeas : ∀ᶠ z in 𝓝 (0, R), AEStronglyMeasurable (F z) mu :=
    Eventually.of_forall (fun z =>
      ((hFcont z).mono Metric.ball_subset_closedBall).aestronglyMeasurable
        (μ := lebesgue N) measurableSet_ball)
  -- Exact access adaptation of Kernel4's common positive-profile interval.
  -- Only the new test and differential bounds below are added here.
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
  obtain ⟨Cphi, hCphi⟩ :=
    (isCompact_closedBall (0 : Space N) (|R| + 1)).bddAbove_image hPhi.continuous.norm.continuousOn
  obtain ⟨Cgrad, hCgrad⟩ :=
    (isCompact_closedBall (0 : Space N) (|R| + 1)).bddAbove_image hPhiDerivCont.norm.continuousOn
  let P : ℝ := max Cphi 0
  let G : ℝ := max Cgrad 0
  have hP0 : 0 ≤ P := le_max_right _ _
  have hG0 : 0 ≤ G := le_max_right _ _
  have hPhiP (x : Space N) (hx : x ∈ Metric.closedBall (0 : Space N) (|R| + 1)) :
      ‖phi x‖ ≤ P := (hCphi ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hGradG (x : Space N) (hx : x ∈ Metric.closedBall (0 : Space N) (|R| + 1)) :
      ‖fderiv ℝ phi x‖ ≤ G := (hCgrad ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hRayMem (r : ℝ) (hr : r ∈ Metric.ball R 1) (y : Space N) (hy : y ∈ unitBall N) :
      r • y ∈ Metric.closedBall (0 : Space N) (|R| + 1) := by
    have hrsub : |r - R| < 1 := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hr
    have hrabs : |r| ≤ |R| + 1 := by
      calc
        |r| = |r - R + R| := by congr 1; ring
        _ ≤ |r - R| + |R| := by
          simpa only [Real.norm_eq_abs] using norm_add_le (r - R) R
        _ ≤ |R| + 1 := by linarith
    have hyn : ‖y‖ ≤ 1 := by
      have : ‖y‖ < 1 := by simpa only [unitBall, Metric.mem_ball, dist_zero_right] using hy
      exact this.le
    have hh : ‖r • y‖ ≤ |R| + 1 := by
      calc
        ‖r • y‖ = |r| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (|R| + 1) * 1 := mul_le_mul hrabs hyn (norm_nonneg _) (by positivity)
        _ = |R| + 1 := mul_one _
    simpa only [Metric.mem_closedBall, dist_zero_right] using hh
  let B : ℝ := TfcTf000.CriticalProfile.positivePowerBound p 1 M
  let H : ℝ := (M + 1 / 2) ^ p
  have hB0 : 0 ≤ B := by dsimp [B, TfcTf000.CriticalProfile.positivePowerBound]; positivity
  have hH0 : 0 ≤ H := Real.rpow_nonneg (by linarith) _
  let s : Set (ℝ × ℝ) := Metric.ball (0 : ℝ) delta ×ˢ Metric.ball R 1
  have hs : s ∈ 𝓝 ((0 : ℝ), R) :=
    prod_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hd) (Metric.ball_mem_nhds R zero_lt_one)
  let bound : Profile N := fun _ => B * E * P + H * G
  have hboundI : Integrable bound mu :=
    ((continuousOn_const : ContinuousOn bound (Metric.closedBall (0 : Space N) 1)).integrableOn_compact
      (μ := lebesgue N) (isCompact_closedBall (0 : Space N) 1)).mono_set Metric.ball_subset_closedBall
  have hmem : ∀ᵐ y ∂mu, y ∈ unitBall N :=
    self_mem_ae_restrict (show MeasurableSet (unitBall N) from measurableSet_ball)
  have hbound : ∀ᵐ y ∂mu, ∀ z ∈ s, ‖F' z y‖ ≤ bound y := by
    filter_upwards [hmem] with y hy
    intro z hz
    have ht : z.1 ∈ Metric.ball (0 : ℝ) delta := hz.1
    have hr : z.2 ∈ Metric.ball R 1 := hz.2
    obtain ⟨hlo, hhi⟩ := hpath z.1 ht y hy
    have hnonneg : 0 ≤ W y + z.1 * eta y := by linarith
    have hb : ‖p * (W y + z.1 * eta y) ^ (p - 1)‖ ≤ B :=
      TfcTf000.CriticalProfile.positive_power_derivative_bound hp0 zero_lt_one hM1 hlo hhi
    have hpow : ‖(W y + z.1 * eta y) ^ p‖ ≤ H := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnonneg p)]
      exact Real.rpow_le_rpow hnonneg hhi hp0.le
    have hphi := hPhiP (z.2 • y) (hRayMem z.2 hr y hy)
    have hgrad := hGradG (z.2 • y) (hRayMem z.2 hr y hy)
    have hyn : ‖y‖ ≤ 1 := by
      have : ‖y‖ < 1 := by simpa only [unitBall, Metric.mem_ball, dist_zero_right] using hy
      exact this.le
    have hgradEval : ‖(fderiv ℝ phi (z.2 • y)) y‖ ≤ G := by
      calc
        ‖(fderiv ℝ phi (z.2 • y)) y‖ ≤ ‖fderiv ℝ phi (z.2 • y)‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ G * 1 := mul_le_mul hgrad hyn (norm_nonneg _) hG0
        _ = G := mul_one _
    have hcoeff1 : ‖p * (W y + z.1 * eta y) ^ (p - 1) * eta y * phi (z.2 • y)‖ ≤ B * E * P := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul
        (mul_le_mul hb (hEtaE y (Metric.ball_subset_closedBall hy)) (norm_nonneg _) hB0)
        hphi (norm_nonneg _) (mul_nonneg hB0 hE0)
    have hcoeff2 : ‖(W y + z.1 * eta y) ^ p * (fderiv ℝ phi (z.2 • y)) y‖ ≤ H * G := by
      rw [norm_mul]
      exact mul_le_mul hpow hgradEval (norm_nonneg _) hH0
    have hfst (a : ℝ) : ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a‖ ≤ ‖a‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.norm_fst_le (𝕜 := ℝ) (E := ℝ) (F := ℝ)) (norm_nonneg a)
    have hsnd (a : ℝ) : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight a‖ ≤ ‖a‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.norm_snd_le (𝕜 := ℝ) (E := ℝ) (F := ℝ)) (norm_nonneg a)
    change ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (p * (W y + z.1 * eta y) ^ (p - 1) * eta y * phi (z.2 • y)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        ((W y + z.1 * eta y) ^ p * (fderiv ℝ phi (z.2 • y)) y)‖ ≤ B * E * P + H * G
    exact (norm_add_le _ _).trans (add_le_add
      ((hfst _).trans hcoeff1) ((hsnd _).trans hcoeff2))
  have hdiff : ∀ᵐ y ∂mu, ∀ z ∈ s, HasFDerivAt (fun v => F v y) (F' z y) z := by
    filter_upwards [hmem] with y hy
    intro z hz
    have hpos : 0 < W y + z.1 * eta y := by
      have hlo := (hpath z.1 hz.1 y hy).1
      linarith
    have hbase : HasFDerivAt (fun v : ℝ × ℝ => W y + v.1 * eta y)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (eta y)) z := by
      simpa only [smul_eq_mul] using
        (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).smul_const (eta y) |>.const_add (W y)
    have habs : HasFDerivAt (fun v : ℝ × ℝ => |W y + v.1 * eta y|)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (eta y)) z := by
      simpa only [Function.comp_def, one_smul] using
        (hasDerivAt_abs_pos hpos).comp_hasFDerivAt z hbase
    have hpow := habs.rpow_const (p := p) (Or.inl (abs_ne_zero.mpr hpos.ne'))
    have hinner : HasFDerivAt (fun v : ℝ × ℝ => v.2 • y)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y) z :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).smul_const y
    have hphi : HasFDerivAt (fun v : ℝ × ℝ => phi (v.2 • y))
        ((fderiv ℝ phi (z.2 • y)).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y)) z := by
      simpa only [Function.comp_def] using
        (hPhi.differentiable_one (z.2 • y)).hasFDerivAt.comp z hinner
    have hcoef : |W y + z.1 * eta y| ^ p •
          ((fderiv ℝ phi (z.2 • y)).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y)) +
        phi (z.2 • y) •
          ((p * |W y + z.1 * eta y| ^ (p - 1)) •
            (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (eta y)) = F' z y := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [F', testProfileDifferential, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', map_smul, smul_eq_mul, abs_of_pos hpos]
      ring
    apply HasFDerivAt.of_isLittleOTVS
    have hraw := (hpow.mul hphi).congr_fderiv hcoef
    exact hraw.isLittleOTVS.congr_left fun v => by
      rfl
  have hjet := hasFDerivAt_integral_of_dominated_of_fderiv_le
    hs hFmeas hFI hF'0I.1 hbound hboundI hdiff
  refine ⟨hF'0I, ?_⟩
  apply HasFDerivAt.of_isLittleOTVS
  exact hjet.isLittleOTVS.congr_left fun z => by
    rfl

theorem trialTestMoment_hasDerivAt_radius {N : ℕ} {p : ℝ} (hp : 2 < p)
    {W eta phi : Profile N}
    (hW : ContinuousOn W (Metric.closedBall (0 : Space N) 1))
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space N) 1))
    (hFloor : ∀ y ∈ Metric.closedBall (0 : Space N) 1, 1 ≤ W y)
    (hPhi : ContDiff ℝ 1 phi) {R : ℝ → ℝ} {rdot : ℝ}
    (hR : HasDerivAt R rdot 0) :
    HasDerivAt (fun t => trialTestMoment N p W eta phi (t, R t))
      (p * ∫ y in unitBall N, W y ^ (p - 1) * eta y * phi (R 0 • y)
          ∂lebesgue N +
        rdot * ∫ y in unitBall N, W y ^ p * (fderiv ℝ phi (R 0 • y)) y
          ∂lebesgue N) 0 := by
  let mu : Measure (Space N) := (lebesgue N).restrict (unitBall N)
  let D : Space N → (ℝ × ℝ) →L[ℝ] ℝ := testProfileDifferential N p W eta phi (0, R 0)
  obtain ⟨hDI, hDF⟩ := trialTestMoment_hasFDerivAt hp hW hEta hFloor hPhi (R 0)
  have hDI' : Integrable D mu := hDI
  let A : Profile N := fun y => W y ^ (p - 1) * eta y * phi (R 0 • y)
  let B : Profile N := fun y => W y ^ p * (fderiv ℝ phi (R 0 • y)) y
  have hAeval : (fun y => D y ((1 : ℝ), (0 : ℝ))) = fun y => p * A y := by
    funext y
    simp only [D, A, testProfileDifferential, zero_mul, add_zero,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      one_mul]
    ring
  have hBeval : (fun y => D y ((0 : ℝ), (1 : ℝ))) = B := by
    funext y
    simp only [D, B, testProfileDifferential, zero_mul, add_zero,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      one_mul]
    exact zero_add _
  have hAI : Integrable (fun y => p * A y) mu := by
    have hi := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).integrable_comp hDI'
    change Integrable (fun y => D y ((1 : ℝ), (0 : ℝ))) mu at hi
    rw [hAeval] at hi
    exact hi
  have hBI : Integrable B mu := by
    have hi := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).integrable_comp hDI'
    change Integrable (fun y => D y ((0 : ℝ), (1 : ℝ))) mu at hi
    rw [hBeval] at hi
    exact hi
  have hvalue : (∫ y, D y ∂mu) ((1 : ℝ), rdot) = p * ∫ y, A y ∂mu + rdot * ∫ y, B y ∂mu := by
    rw [ContinuousLinearMap.integral_apply hDI']
    have heq : (fun y => D y ((1 : ℝ), rdot)) = fun y => p * A y + rdot * B y := by
      funext y
      simp only [D, A, B, testProfileDifferential, zero_mul, add_zero,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        one_mul]
      ring
    rw [heq, integral_add hAI (hBI.const_mul rdot), integral_const_mul, integral_const_mul]
  have hcurve : HasDerivAt (fun t : ℝ => (t, R t)) ((1 : ℝ), rdot) 0 := by
    simpa only [id_def] using (hasDerivAt_id (0 : ℝ)).prodMk hR
  have hjet := hDF.comp_hasDerivAt (0 : ℝ) hcurve
  have hcoef : (∫ y in unitBall N, testProfileDifferential N p W eta phi (0, R 0) y
      ∂lebesgue N) ((1 : ℝ), rdot) =
      p * ∫ y in unitBall N, W y ^ (p - 1) * eta y * phi (R 0 • y) ∂lebesgue N +
        rdot * ∫ y in unitBall N, W y ^ p * (fderiv ℝ phi (R 0 • y)) y ∂lebesgue N := hvalue
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact (hjet.congr_deriv hcoef).hasFDerivAt.isLittleOTVS.congr_left fun t => by
    simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

end TfcTf000.Pgt2NearNewton
end
end


section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar
open TfcTf000.Endpoint (unitBall)


def profileRadiusLogJet (N : ℕ) (alpha p : ℝ) (W eta : Profile N)
    (e : Space N) : ℝ :=
  -(p / alpha) * (bareDirectionKernel N alpha p W eta e /
    bareProfileKernel N alpha p W e)

theorem original_trial_density_test_jet {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp : 2 < params.p)
    {eta phi : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hPhi : ContDiff ℝ 1 phi) {e : Space params.N} (he : ‖e‖ = 1) :
    HasDerivAt (fun t => ∫ x,
        absPow params.p (trialPhysicalProfile (params := params) w eta e t) x * phi x
          ∂lebesgue params.N)
      ((jumpValue params.p params.q) ^ params.p * w.supportRadius ^ params.N *
        (params.p * ∫ y in unitBall params.N,
            (interiorProfile (params := params) w y) ^ (params.p - 1) * eta y *
              phi (w.supportRadius • y) ∂lebesgue params.N +
          profileRadiusLogJet params.N params.alpha params.p
            (interiorProfile (params := params) w) eta e *
            ∫ y in unitBall params.N, (interiorProfile (params := params) w y) ^ params.p *
              ((params.N : ℝ) * phi (w.supportRadius • y) +
                (fderiv ℝ phi (w.supportRadius • y)) (w.supportRadius • y))
              ∂lebesgue params.N)) 0 := by
  have hp0 : 0 < params.p := by linarith
  have hL := TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  let W : Profile params.N := interiorProfile (params := params) w
  let L : ℝ := jumpValue params.p params.q
  let R0 : ℝ := w.supportRadius
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p W eta e
  let R : ℝ → ℝ := fun t => profileRadius params.N params.alpha params.p params.q
    (trialProfile W eta t) e
  let mu : Measure (Space params.N) := (lebesgue params.N).restrict (unitBall params.N)
  have hW : ContinuousOn W (Metric.closedBall (0 : Space params.N) 1) :=
    interiorProfile_continuousOn w hu hp
  have hFloor : ∀ y ∈ Metric.closedBall (0 : Space params.N) 1, 1 ≤ W y := by
    intro y hy
    apply interiorProfile_ge_one w hu hp
    simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have hzero : trialProfile W eta 0 = W := by
    funext y
    simp only [trialProfile, zero_mul, add_zero]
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
  let A : ℝ := ∫ y in unitBall params.N,
    W y ^ (params.p - 1) * eta y * phi (R0 • y) ∂lebesgue params.N
  let B : ℝ := ∫ y in unitBall params.N,
    W y ^ params.p * (fderiv ℝ phi (R0 • y)) y ∂lebesgue params.N
  let J0 : ℝ := ∫ y in unitBall params.N,
    W y ^ params.p * phi (R0 • y) ∂lebesgue params.N
  let S : ℝ := ∫ y in unitBall params.N, W y ^ params.p *
    ((params.N : ℝ) * phi (R0 • y) + (fderiv ℝ phi (R0 • y)) (R0 • y)) ∂lebesgue params.N
  have hJzero : trialTestMoment params.N params.p W eta phi (0, R0) = J0 := by
    change (∫ y, |W y + (0 : ℝ) * eta y| ^ params.p * phi (R0 • y) ∂mu) = J0
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict
      (show MeasurableSet (unitBall params.N) from measurableSet_ball)] with y hy
    have hpos : 0 < W y := by
      have hlo := hFloor y (Metric.ball_subset_closedBall hy)
      linarith
    simp only [zero_mul, add_zero, abs_of_pos hpos]
  letI : IsFiniteMeasureOnCompacts (lebesgue params.N) := by
    unfold lebesgue
    infer_instance
  have hJcont : ContinuousOn (fun y => W y ^ params.p * phi (R0 • y))
      (Metric.closedBall (0 : Space params.N) 1) :=
    (hW.rpow_const (fun _ _ => Or.inr hp0.le)).mul
      (hPhi.continuous.comp (continuous_const_smul R0)).continuousOn
  have hJI : Integrable (fun y => W y ^ params.p * phi (R0 • y)) mu :=
    (hJcont.integrableOn_compact (μ := lebesgue params.N)
      (isCompact_closedBall (0 : Space params.N) 1)).mono_set Metric.ball_subset_closedBall
  have hDI := (trialTestMoment_hasFDerivAt hp hW hEta hFloor hPhi R0).1
  have hBI : Integrable (fun y => W y ^ params.p * (fderiv ℝ phi (R0 • y)) y) mu := by
    have hi := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).integrable_comp hDI
    change Integrable (fun y => testProfileDifferential params.N params.p W eta phi (0, R0) y
      ((0 : ℝ), (1 : ℝ))) mu at hi
    have heval : (fun y => testProfileDifferential params.N params.p W eta phi (0, R0) y
        ((0 : ℝ), (1 : ℝ))) =
        fun y => W y ^ params.p * (fderiv ℝ phi (R0 • y)) y := by
      funext y
      simp only [testProfileDifferential, zero_mul, add_zero,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        one_mul, zero_add]
    rw [heval] at hi
    exact hi
  have hS : S = (params.N : ℝ) * J0 + R0 * B := by
    have heq : (fun y : Space params.N => W y ^ params.p *
        ((params.N : ℝ) * phi (R0 • y) + (fderiv ℝ phi (R0 • y)) (R0 • y))) =
        fun y => (params.N : ℝ) * (W y ^ params.p * phi (R0 • y)) +
          R0 * (W y ^ params.p * (fderiv ℝ phi (R0 • y)) y) := by
      funext y
      rw [map_smul, smul_eq_mul]
      ring
    dsimp only [S, J0, B]
    rw [heq, integral_add (hJI.const_mul (params.N : ℝ)) (hBI.const_mul R0),
      integral_const_mul, integral_const_mul]
  have htest := trialTestMoment_hasDerivAt_radius hp hW hEta hFloor hPhi hRadius
  have htest' : HasDerivAt (fun t => trialTestMoment params.N params.p W eta phi (t, R t))
      (params.p * A + R0 * d * B) 0 := by
    simpa only [hRzero, A, B] using htest
  have hpow : R0 ^ (params.N - 1) * R0 = R0 ^ params.N := by
    rw [← pow_succ, Nat.sub_add_cancel hu.isAdmissible.1]
  have hpowerCoefficient : (params.N : ℝ) * R0 ^ (params.N - 1) * (R0 * d) =
      (params.N : ℝ) * R0 ^ params.N * d := by
    calc
      _ = (params.N : ℝ) * (R0 ^ (params.N - 1) * R0) * d := by ring
      _ = _ := by rw [hpow]
  have hcoef : L ^ params.p *
      ((params.N : ℝ) * (R 0) ^ (params.N - 1) * (R0 * d) *
          trialTestMoment params.N params.p W eta phi (0, R 0) +
        (R 0) ^ params.N * (params.p * A + R0 * d * B)) =
      L ^ params.p * R0 ^ params.N * (params.p * A + d * S) := by
    rw [hRzero, hJzero, hpowerCoefficient, hS]
    ring
  have hjet : HasDerivAt (fun t => L ^ params.p * (R t) ^ params.N *
      trialTestMoment params.N params.p W eta phi (t, R t))
      (L ^ params.p * R0 ^ params.N * (params.p * A + d * S)) 0 := by
    simpa only [Pi.pow_apply, Pi.mul_apply, mul_assoc] using
      (((hRadius.pow params.N).mul htest').const_mul (L ^ params.p)).congr_deriv hcoef
  have hRnear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < R t :=
    original_trial_radius_pos_near_zero w hu hp hEta he
  have hphysical : ∀ᶠ t in 𝓝 (0 : ℝ),
      Integrable (fun x => absPow params.p (trialPhysicalProfile w eta e t) x * phi x)
        (lebesgue params.N) ∧
      (∫ x, absPow params.p (trialPhysicalProfile w eta e t) x * phi x ∂lebesgue params.N) =
        L ^ params.p * (R t) ^ params.N * trialTestMoment params.N params.p W eta phi (t, R t) := by
    filter_upwards [hRnear] with t ht
    have hWt : ContinuousOn (trialProfile W eta t) (Metric.closedBall (0 : Space params.N) 1) :=
      hW.add (continuousOn_const.mul hEta)
    refine ⟨physicalFromProfile_testIntegrable hp0 hL ht hWt hPhi.continuous, ?_⟩
    exact physicalFromProfile_testIntegral hp0 hL ht (trialProfile W eta t) phi
  have hfinal := hjet.congr_of_eventuallyEq (hphysical.mono fun _ h => h.2)
  exact hfinal

end TfcTf000.Pgt2NearNewton
end
end
