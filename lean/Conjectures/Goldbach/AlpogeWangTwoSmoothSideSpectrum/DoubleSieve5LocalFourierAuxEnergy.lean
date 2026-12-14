import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSFourierDefs
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5LocalFourierAuxPhase
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5LocalFourierAuxContinuous

/- DoubleSieve5LocalFourierAuxEnergy -/
section SourceDoubleSieve5LocalFourierAuxEnergy

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5LocalFourierAuxEnergy to compiler version 4.36.0 in namespace WangDS. -/

/-! Fourier inversion and the Plancherel estimate after returning from logarithmic coordinates. -/

namespace WangDS.DoubleSieve5LocalFourier

open MeasureTheory Set Filter
open scoped ContDiff FourierTransform SchwartzMap Topology

noncomputable section

private def ratioBump : ContDiffBump (65 / 32 : ℝ) where
  rIn := 2
  rOut := 129 / 64
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem ratioBump_range {y : ℝ} (hy : ratioBump y ≠ 0) : 1 / 64 ≤ y ∧ y ≤ 5 := by
  have h : y ∈ Metric.ball (65 / 32 : ℝ) ratioBump.rOut :=
    ratioBump.support_eq ▸ (show y ∈ Function.support ratioBump from hy)
  have ha : |y - 65 / 32| < 129 / 64 := by
    simpa only [Metric.mem_ball, Real.dist_eq, ratioBump] using h
  constructor <;> linarith [(abs_lt.mp ha).1, (abs_lt.mp ha).2]

/-- Logarithmic test cutoff, equal to one throughout the physical support. -/
def logCutoff (z : ℝ) : ℂ := ratioBump (Real.exp z)

theorem logCutoff_one {z : ℝ} (hz : Real.exp z ∈ Icc (1 / 16 : ℝ) 4) : logCutoff z = 1 := by
  unfold logCutoff
  rw [ratioBump.one_of_mem_closedBall, Complex.ofReal_one]
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |Real.exp z - (65 / 32 : ℝ)| ≤ 2
  exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem logCutoff_smooth : ContDiff ℝ ∞ logCutoff :=
  Complex.ofRealCLM.contDiff.comp (ratioBump.contDiff.comp Real.contDiff_exp)

theorem logCutoff_support : HasCompactSupport logCutoff := by
  refine HasCompactSupport.intro (isCompact_Icc (a := Real.log (1 / 64)) (b := Real.log 5)) ?_
  intro z hz
  by_contra! h
  have hr := ratioBump_range (by simpa [logCutoff] using h)
  have hlo := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 64) hr.1
  have hhi := Real.log_le_log (Real.exp_pos _) hr.2
  rw [Real.log_exp] at hlo hhi
  exact hz ⟨hlo, hhi⟩

/-- The test for an additive frequency in logarithmic coordinates. -/
def logTest (w : ℝ) : 𝓢(ℝ, ℂ) := by
  let f : ℝ → ℂ := fun z => logCutoff z * e (w * Real.exp z)
  have h : ContDiff ℝ ∞ f :=
    logCutoff_smooth.mul (contDiff_e.comp (by fun_prop : ContDiff ℝ ∞ (fun z => w * Real.exp z)))
  exact (show HasCompactSupport f from logCutoff_support.mul_right).toSchwartzMap h

@[simp] theorem logTest_apply (w z : ℝ) : logTest w z = logCutoff z * e (w * Real.exp z) := rfl

private def frequencyBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- A frequency cutoff supported on `[-2H,2H]` and equal to one on `[-H,H]`. -/
def frequencyCutoff (H t : ℝ) : ℝ := frequencyBump (t / H)

theorem frequencyCutoff_nonneg (H t : ℝ) : 0 ≤ frequencyCutoff H t := frequencyBump.nonneg

theorem frequencyCutoff_le_one (H t : ℝ) : frequencyCutoff H t ≤ 1 := frequencyBump.le_one

theorem frequencyCutoff_one {H t : ℝ} (hH : 0 < H) (ht : |t| ≤ H) : frequencyCutoff H t = 1 := by
  apply frequencyBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hH]
  exact (div_le_one hH).2 ht

theorem frequencyCutoff_zero {H t : ℝ} (hH : 0 < H) (ht : 2 * H ≤ |t|) : frequencyCutoff H t = 0 := by
  apply frequencyBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hH]
  exact (le_div_iff₀ hH).2 ht

def lowFrequency {M : ℝ → ℂ} (hM : ContDiff ℝ ∞ M) {H : ℝ} (hH : 0 < H) : 𝓢(ℝ, ℂ) := by
  let f := fun t => (frequencyCutoff H t : ℂ) * M t
  have hs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * H)) (b := 2 * H)) ?_
    intro t ht
    have ht' : 2 * H ≤ |t| := by
      by_contra! h
      exact ht (abs_le.mp h.le)
    simp [f, frequencyCutoff_zero hH ht']
  have hc : ContDiff ℝ ∞ (fun t => (frequencyCutoff H t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (frequencyBump.contDiff.comp (by fun_prop))
  exact hs.toSchwartzMap (hc.mul hM)

@[simp] theorem lowFrequency_apply {M : ℝ → ℂ} (hM : ContDiff ℝ ∞ M) {H : ℝ} (hH : 0 < H)
    (t : ℝ) : lowFrequency hM hH t = (frequencyCutoff H t : ℂ) * M t := rfl

theorem square_integrable (R : 𝓢(ℝ, ℂ)) : Integrable (fun z => ‖R z‖ ^ 2) :=
  (R.memLp (2 : ℕ) volume).integrable_norm_pow (by decide)

private theorem exp_substitution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ y in Ioi (0 : ℝ), f y) = ∫ z, Real.exp z • f (Real.exp z) := by
  have h := integral_image_eq_integral_abs_deriv_smul (f := Real.exp) (f' := Real.exp)
    (s := univ) MeasurableSet.univ (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
    Real.exp_injective.injOn f
  simpa only [image_univ, Real.range_exp, setIntegral_univ, abs_of_pos (Real.exp_pos _)] using h

private def ratioDensity (R : 𝓢(ℝ, ℂ)) (y : ℝ) : ℂ := (ratioBump y : ℂ) * R (Real.log y) / y

private theorem ratioDensity_eq_zero (R : 𝓢(ℝ, ℂ)) (y : ℝ) (hy : y < 1 / 64) :
    ratioDensity R y = 0 := by
  have hb : ratioBump y = 0 := by by_contra! hb; exact hy.not_ge (ratioBump_range hb).1
  simp [ratioDensity, hb]

private theorem ratioDensity_smooth (R : 𝓢(ℝ, ℂ)) : ContDiff ℝ ∞ (ratioDensity R) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst y
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64)] with y hy
    exact ratioDensity_eq_zero R y hy
  · have hb : ContDiffAt ℝ ∞ (fun t : ℝ => ratioBump t / t) y :=
      ratioBump.contDiff.contDiffAt.div contDiffAt_id hy
    have hl : ContDiffAt ℝ ∞ Real.log y := Real.contDiffAt_log.mpr hy
    have hr : ContDiffAt ℝ ∞ (fun t : ℝ => R (Real.log t)) y := (R.smooth ⊤).contDiffAt.comp y hl
    have hEq : ratioDensity R = fun t => (ratioBump t / t) • R (Real.log t) := by
      funext t
      rw [ratioDensity, Complex.real_smul, Complex.ofReal_div]
      ring
    rw [hEq]
    exact hb.smul hr

private def ratioSchwartz (R : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := by
  have h : HasCompactSupport (ratioDensity R) := by
    refine HasCompactSupport.intro ratioBump.hasCompactSupport.isCompact fun y hy => ?_
    simp [ratioDensity, image_eq_zero_of_notMem_tsupport hy]
  exact h.toSchwartzMap (ratioDensity_smooth R)

private theorem ratio_fourier (R : 𝓢(ℝ, ℂ)) (w : ℝ) :
    (∫ z, R z * logTest w z) = 𝓕⁻ (ratioSchwartz R) w := by
  rw [SchwartzMap.fourierInv_coe, fourierInv_e]
  change _ = ∫ y, ratioDensity R y * e (w * y)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
    (f := fun y => ratioDensity R y * e (w * y))
    (fun y hy => by
      have hy' : y ≤ 0 := le_of_not_gt fun h => hy (mem_Ioi.mpr h)
      rw [ratioDensity_eq_zero R y (by linarith), zero_mul]),
    exp_substitution]
  congr 1
  funext z
  simp only [logTest_apply, logCutoff, ratioDensity, Real.log_exp, Complex.real_smul]
  have hn := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero z)
  field_simp [hn]

private theorem ratio_square (R : 𝓢(ℝ, ℂ)) :
    (∫ y, ‖ratioSchwartz R y‖ ^ 2) ≤ 64 * ∫ z, ‖R z‖ ^ 2 := by
  change (∫ y, ‖ratioDensity R y‖ ^ 2) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
    (f := fun y => ‖ratioDensity R y‖ ^ 2)
    (fun y hy => by
      have hy' : y ≤ 0 := le_of_not_gt fun h => hy (mem_Ioi.mpr h)
      simp [ratioDensity_eq_zero R y (by linarith)]),
    exp_substitution, ← integral_const_mul]
  have hEq (z : ℝ) : Real.exp z • ‖ratioDensity R (Real.exp z)‖ ^ 2 =
      (ratioBump (Real.exp z)) ^ 2 / Real.exp z * ‖R z‖ ^ 2 := by
    simp only [ratioDensity, Real.log_exp, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ratioBump.nonneg, abs_of_pos (Real.exp_pos _), smul_eq_mul]
    field_simp [Real.exp_ne_zero]
  simp_rw [hEq]
  have hBound (z : ℝ) : (ratioBump (Real.exp z)) ^ 2 / Real.exp z ≤ 64 := by
    by_cases hb : ratioBump (Real.exp z) = 0
    · simp [hb]
    · apply (div_le_iff₀ (Real.exp_pos _)).mpr
      have h := (ratioBump_range hb).1
      nlinarith [ratioBump.nonneg (x := Real.exp z), ratioBump.le_one (x := Real.exp z)]
  refine integral_mono ?_ ((square_integrable R).const_mul 64) fun z =>
    mul_le_mul_of_nonneg_right (hBound z) (sq_nonneg _)
  have hc : Continuous (fun z => (ratioBump (Real.exp z)) ^ 2 / Real.exp z * ‖R z‖ ^ 2) :=
    (((ratioBump.continuous.comp Real.continuous_exp).pow 2).div Real.continuous_exp Real.exp_ne_zero).mul
      (R.continuous.norm.pow 2)
  refine ((square_integrable R).const_mul 64).mono' hc.aestronglyMeasurable (.of_forall ?_)
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (hBound z) (sq_nonneg _)

/-- Global additive energy of the smoothed logarithmic density. -/
theorem log_test_energy (R : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) :
    Integrable (fun β : ℝ => ‖∫ z, R z * logTest (X * β) z‖ ^ 2) ∧
    (∫ β : ℝ, ‖∫ z, R z * logTest (X * β) z‖ ^ 2) ≤ (64 / X) * ∫ z, ‖R z‖ ^ 2 := by
  simp_rw [ratio_fourier]
  refine ⟨(square_integrable (𝓕⁻ (ratioSchwartz R))).comp_mul_left' hX.ne', ?_⟩
  have h := SchwartzMap.integral_norm_sq_fourier (𝓕⁻ (ratioSchwartz R))
  rw [FourierTransform.fourier_fourierInv_eq] at h
  change (∫ β, (fun t => ‖𝓕⁻ (ratioSchwartz R) t‖ ^ 2) (X * β)) ≤ _
  rw [Measure.integral_comp_mul_left (fun t => ‖𝓕⁻ (ratioSchwartz R) t‖ ^ 2) X,
    smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr hX.le), ← h]
  calc
    _ ≤ X⁻¹ * (64 * ∫ z, ‖R z‖ ^ 2) := mul_le_mul_of_nonneg_left (ratio_square R) (by positivity)
    _ = _ := by ring

end

end WangDS.DoubleSieve5LocalFourier

end SourceDoubleSieve5LocalFourierAuxEnergy

/- DoubleSieve5LocalFourierAuxMeasure -/
section SourceDoubleSieve5LocalFourierAuxMeasure

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5LocalFourierAuxMeasure to compiler version 4.36.0 in namespace WangDS. -/

/-! A finite positive carrier for an integrable signed or complex density in logarithmic coordinates. -/

namespace WangDS.DoubleSieve5LocalFourier

open MeasureTheory Set Filter
open scoped ContDiff FourierTransform NNReal ENNReal RealInnerProductSpace

noncomputable section

/-- Absorb the absolute density into the measure before taking logarithmic coordinates. -/
theorem finite_log_measure {X : ℝ} (hX : 0 < X) {μ : Measure ℝ} {g : ℝ → ℂ}
    (hg : Integrable g μ) (hs : μ (Icc (X / 16) (4 * X))ᶜ = 0) :
    ∃ (ν : Measure ℝ) (G : ℝ → ℂ), IsFiniteMeasure ν ∧ Measurable G ∧
      Integrable G ν ∧ (∀ᵐ z ∂ν, Real.exp z ∈ Icc (1 / 16 : ℝ) 4) ∧
      (∫ z, ‖G z‖ ∂ν) ≤ (∫ y, ‖g y‖ ∂μ) ∧
      ∀ f : ℝ → ℂ, Measurable f →
        (∫ z, G z * f z ∂ν) = ∫ y, g y * f (Real.log (y / X)) ∂μ := by
  let g₁ := hg.aestronglyMeasurable.mk g
  have hgm : Measurable g₁ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgg : g =ᵐ[μ] g₁ := hg.aestronglyMeasurable.ae_eq_mk
  have hg₁ : Integrable g₁ μ := hg.congr hgg
  let v : ℝ → ℝ≥0 := fun y => ‖g₁ y‖₊
  have hv : Measurable v := hgm.nnNorm
  let ν₁ := μ.withDensity (fun y => (v y : ℝ≥0∞))
  let : IsFiniteMeasure ν₁ := by
    constructor
    change (μ.withDensity (fun y => (v y : ℝ≥0∞))) univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hg₁.hasFiniteIntegral
  let logScale (y : ℝ) := Real.log (y / X)
  let expScale (z : ℝ) := X * Real.exp z
  let ν := ν₁.map logScale
  have hl : Measurable logScale := Real.measurable_log.comp (measurable_id.div_const _)
  have he : Measurable expScale := Real.measurable_exp.const_mul X
  let : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (ν₁.map logScale))
  let N (y : ℝ) := g₁ y / (‖g₁ y‖ : ℂ)
  have hNm : Measurable N := hgm.div (Complex.continuous_ofReal.measurable.comp hgm.norm)
  let G := N ∘ expScale
  have hGm : Measurable G := hNm.comp he
  have hpos : ∀ᵐ y ∂ν₁, y ∈ Icc (X / 16) (4 * X) := by
    apply (withDensity_absolutelyContinuous μ _).ae_le
    exact ae_iff.mpr hs
  have hratio (y : ℝ) (hy : y ∈ Icc (X / 16) (4 * X)) : y / X ∈ Icc (1 / 16 : ℝ) 4 := by
    exact ⟨(le_div_iff₀ hX).mpr (by linarith [hy.1]), (div_le_iff₀ hX).mpr hy.2⟩
  have hrep (y : ℝ) (hy : y ∈ Icc (X / 16) (4 * X)) : expScale (logScale y) = y := by
    dsimp [expScale, logScale]
    rw [Real.exp_log (div_pos (lt_of_lt_of_le (by positivity) hy.1) hX)]
    field_simp
  have hGbound (z : ℝ) : ‖G z‖ ≤ 1 := by
    change ‖g₁ (expScale z) / (‖g₁ (expScale z)‖ : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  have hGint : Integrable G ν := (integrable_const (1 : ℝ)).mono' hGm.aestronglyMeasurable
    (.of_forall hGbound)
  refine ⟨ν, G, inferInstance, hGm, hGint, ?_, ?_, fun f hf => ?_⟩
  · rw [ae_map_iff hl.aemeasurable (Real.measurable_exp measurableSet_Icc)]
    filter_upwards [hpos] with y hy
    change Real.exp (Real.log (y / X)) ∈ _
    rw [Real.exp_log (div_pos (lt_of_lt_of_le (by positivity) hy.1) hX)]
    exact hratio y hy
  · calc
      (∫ z, ‖G z‖ ∂ν) ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν :=
        integral_mono hGint.norm (integrable_const _) hGbound
      _ = ∫ _ : ℝ, (1 : ℝ) ∂ν₁ := integral_map hl.aemeasurable aestronglyMeasurable_const
      _ = ∫ y, ‖g y‖ ∂μ := by
        change (∫ _ : ℝ, (1 : ℝ) ∂μ.withDensity (fun y => (v y : ℝ≥0∞))) = _
        rw [integral_withDensity_eq_integral_smul hv]
        apply integral_congr_ae
        filter_upwards [hgg] with y hy
        change ‖g₁ y‖ * 1 = ‖g y‖
        rw [mul_one, hy]
  · change (∫ z, G z * f z ∂ν₁.map logScale) = _
    rw [integral_map (f := fun z => G z * f z) hl.aemeasurable (hGm.mul hf).aestronglyMeasurable]
    have hrewrite : (∫ y, G (logScale y) * f (logScale y) ∂ν₁) =
        ∫ y, N y * f (logScale y) ∂ν₁ := by
      apply integral_congr_ae
      filter_upwards [hpos] with y hy
      simp [G, hrep y hy]
    rw [hrewrite]
    change (∫ y, N y * f (logScale y) ∂μ.withDensity (fun y => (v y : ℝ≥0∞))) = _
    rw [integral_withDensity_eq_integral_smul hv]
    apply integral_congr_ae
    filter_upwards [hgg] with y hy
    rw [hy]
    change (‖g₁ y‖ : ℝ) • (g₁ y / (‖g₁ y‖ : ℂ) * f (logScale y)) = _
    rw [Complex.real_smul]
    by_cases hy₀ : g₁ y = 0
    · simp [hy₀]
    · have hn : (‖g₁ y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy₀)
      field_simp [hn]
      rfl

/-- The positive-sign Fourier transform of a compactly carried complex density is smooth. -/
theorem measure_fourier_smooth {ν : Measure ℝ} {G : ℝ → ℂ} (hG : Integrable G ν)
    (hs : ∀ᵐ z ∂ν, Real.exp z ∈ Icc (1 / 16 : ℝ) 4) :
    ContDiff ℝ ∞ (fun t : ℝ => ∫ z, G z * e (t * z) ∂ν) := by
  let R := max |Real.log (1 / 16)| |Real.log 4|
  have hR : ∀ᵐ z ∂ν, ‖z‖ ≤ R := by
    filter_upwards [hs] with z hz
    have hlo := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 16) hz.1
    have hhi := Real.log_le_log (Real.exp_pos _) hz.2
    rw [Real.log_exp] at hlo hhi
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le _).trans hlo), hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  let L := innerSL ℝ (E := ℝ)
  have hdiff := VectorFourier.contDiff_fourierIntegral (L := L) (μ := ν) (f := G) (N := ⊤)
  have hsmooth : ContDiff ℝ ∞ (VectorFourier.fourierIntegral Real.fourierChar ν L.toLinearMap₁₂ G) := by
    apply hdiff
    intro n _
    refine hG.norm.bdd_mul (f := fun z : ℝ => ‖z‖ ^ n) (c := R ^ n) (by fun_prop) ?_
    filter_upwards [hR] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  convert hsmooth.comp (contDiff_id.neg : ContDiff ℝ ∞ (fun t : ℝ => -t)) using 1
  funext t
  simp only [Function.comp_apply, id_eq, Real.vector_fourierIntegral_eq_integral_exp_smul]
  congr 1
  funext z
  have hz : L.toLinearMap₁₂ z (-t) = z * (-t) := by
    change inner ℝ z (-t) = _
    rw [Real.inner_apply, mul_comm]
  simp only [hz, smul_eq_mul, e]
  rw [mul_comm (G z)]
  congr 2
  push_cast
  ring

end

end WangDS.DoubleSieve5LocalFourier

end SourceDoubleSieve5LocalFourierAuxMeasure

/- DoubleSieve5LocalFourierAuxMellin -/
section SourceDoubleSieve5LocalFourierAuxMellin

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5LocalFourierAuxMellin to compiler version 4.36.0 in namespace WangDS. -/

/-! Multiplicativity of the uncut Mellin transform of the centered principal product. -/

namespace WangDS.DoubleSieve5LocalFourier

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

theorem mellin_mul_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (t : ℝ) :
    DS5Plan.mellin (u * v) t = DS5Plan.mellin u t * DS5Plan.mellin v t := by
  unfold DS5Plan.mellin
  rw [Real.log_mul hu.ne' hv.ne', mul_add, add_div, ModelMajor.e_add]

theorem smoothError_congr_pos (X d v : ℕ) {D : ℝ} (hD : 0 < D) (cut : Set ℝ)
    (hcut : MeasurableSet cut) (useLog : Bool) {f g : ℝ → ℂ} (hfg : ∀ y > 0, f y = g y) :
    DS5Plan.smoothError X D cut useLog d v f = DS5Plan.smoothError X D cut useLog d v g := by
  unfold DS5Plan.smoothError
  have ha : (∑ n ∈ DS5Plan.dyad X D, if (n : ℝ) ∈ cut ∧ d ∣ n ∧ (n / d).Coprime v then
      DS5Plan.smooth useLog n * f n else 0) =
      ∑ n ∈ DS5Plan.dyad X D, if (n : ℝ) ∈ cut ∧ d ∣ n ∧ (n / d).Coprime v then
        DS5Plan.smooth useLog n * g n else 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    rw [hfg n (by exact_mod_cast hn')]
  have hI : (∫ u in Ico D (min (2 * D) (x (Y X))) ∩ cut, DS5Plan.smooth useLog u * f u) =
      ∫ u in Ico D (min (2 * D) (x (Y X))) ∩ cut, DS5Plan.smooth useLog u * g u := by
    apply setIntegral_congr_fun (measurableSet_Ico.inter hcut)
    intro u hu
    change DS5Plan.smooth useLog u * f u = DS5Plan.smooth useLog u * g u
    rw [hfg u (hD.trans_le hu.1.1)]
  rw [ha, hI]

theorem smoothError_mul_left (X d v : ℕ) (D : ℝ) (cut : Set ℝ)
    (useLog : Bool) (c : ℂ) (f : ℝ → ℂ) :
    DS5Plan.smoothError X D cut useLog d v (fun y => c * f y) =
      c * DS5Plan.smoothError X D cut useLog d v f := by
  unfold DS5Plan.smoothError
  rw [mul_sub, mul_sum]
  have hsum : (∑ n ∈ DS5Plan.dyad X D, if (n : ℝ) ∈ cut ∧ d ∣ n ∧ (n / d).Coprime v then
      DS5Plan.smooth useLog n * (c * f n) else 0) =
      ∑ n ∈ DS5Plan.dyad X D, c * (if (n : ℝ) ∈ cut ∧ d ∣ n ∧ (n / d).Coprime v then
        DS5Plan.smooth useLog n * f n else 0) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  rw [hsum]
  simp_rw [mul_left_comm (DS5Plan.smooth useLog _) c, integral_const_mul]
  ring

/-- Removing the joint cutoff makes the centered Mellin transform a product of the residual
sum and the two smooth discrepancies. The coefficient normalizing `y / X` has norm one. -/
theorem centeredPrincipal_mellin_uncut (X q : ℕ) (b : DS5Plan.TwoSmoothBox) (d : ℕ × ℕ × ℕ)
    (t : ℝ) (hX : 0 < x X) (hleft : 0 < b.left) (hright : 0 < b.right)
    (hv : MeasurableSet b.vCut) (hw : MeasurableSet b.wCut) :
    centeredPrincipal X q { b with productCut := Set.univ } d (fun y => DS5Plan.mellin (y / x X) t) =
      DS5Plan.mellin (x X)⁻¹ t *
        (∑ n ∈ DS5Plan.dyad X b.short,
          if (n : ℝ) ∈ b.nCut ∧ d.1 ∣ n ∧ (n / d.1).Coprime (q / d.1) then
            b.c n * DS5Plan.mellin (n : ℝ) t else 0) *
        DS5Plan.smoothError X b.left b.vCut b.leftLog d.2.1 (q / d.2.1) (fun u => DS5Plan.mellin u t) *
        DS5Plan.smoothError X b.right b.wCut b.rightLog d.2.2 (q / d.2.2) (fun v => DS5Plan.mellin v t) := by
  let E₁ := DS5Plan.smoothError X b.left b.vCut b.leftLog d.2.1 (q / d.2.1)
  let E₂ := DS5Plan.smoothError X b.right b.wCut b.rightLog d.2.2 (q / d.2.2)
  let g : ℝ → ℂ := fun y => DS5Plan.mellin y t
  let c := g (x X)⁻¹
  have hpoint {n u v : ℝ} (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) :
      g (n * u * v / x X) = (c * g n * g u) * g v := by
    rw [show n * u * v / x X = (x X)⁻¹ * n * u * v by rw [div_eq_mul_inv]; ring]
    simp only [g, c, mellin_mul_pos (mul_pos (mul_pos (inv_pos.mpr hX) hn) hu) hv,
      mellin_mul_pos (mul_pos (inv_pos.mpr hX) hn) hu, mellin_mul_pos (inv_pos.mpr hX) hn]
  have houter (n : ℕ) (hn : n ∈ DS5Plan.dyad X b.short) :
      E₁ (fun u => E₂ (fun v => g ((n : ℝ) * u * v / x X))) = c * g n * E₁ g * E₂ g := by
    have hn' : 0 < (n : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    calc
      _ = E₁ (fun u => (c * g n * E₂ g) * g u) := by
        apply smoothError_congr_pos X _ _ hleft _ hv
        intro u hu
        calc
          _ = E₂ (fun v => (c * g n * g u) * g v) :=
            smoothError_congr_pos X _ _ hright _ hw _ (fun v hv => hpoint hn' hu hv)
          _ = (c * g n * g u) * E₂ g := smoothError_mul_left X _ _ _ _ _ _ _
          _ = _ := by ring
      _ = (c * g n * E₂ g) * E₁ g := smoothError_mul_left X _ _ _ _ _ _ _
      _ = _ := by ring
  simp only [centeredPrincipal, mem_univ, ite_true]
  change (∑ n ∈ DS5Plan.dyad X b.short, if (n : ℝ) ∈ b.nCut ∧ d.1 ∣ n ∧ (n / d.1).Coprime (q / d.1) then b.c n *
    E₁ (fun u => E₂ (fun v => g ((n : ℝ) * u * v / x X))) else 0) = _
  simp only [mul_sum, sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  split_ifs
  · rw [houter n hn]
    change b.c n * (c * g n * E₁ g * E₂ g) = c * (b.c n * g n) * E₁ g * E₂ g
    ring
  · simp

end

end WangDS.DoubleSieve5LocalFourier

end SourceDoubleSieve5LocalFourierAuxMellin
