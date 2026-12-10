import Mathlib
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceFourierDiscrepancy

/-!
# Gaussian Smoothing and Interval Reduction for `KcDeviationFirstPrimeShort`

Provides:
1. The Gaussian kernel `gaussKernel σ z`, its normalization, tail bound, and exact Fourier inversion.
2. The Gaussian-smoothed box `smoothBox σ a b t = ∫ s in a..b, gaussKernel σ (t - s)` and its
   Fourier representation `smoothBoxHat σ a b y`, with sharp L1 and Gaussian tail bounds.
3. The lower bound `1 ≤ singularSeriesS n` (via `1 / 2 ≤ twinConst`).
4. Reduction of any interval `(lo, hi, lc, rc) ⊆ [0, n]` deviation to a Gaussian-smoothed box
   deviation (given the upper bound `goldbachR n ≤ 2 * n * singularSeriesS n`).
-/

namespace KcFirstPrimePlace

open Real Complex MeasureTheory Set Finset Filter
open KcDeviation
open scoped Topology Interval

noncomputable section

/-! ### Part 1: Gaussian kernel -/

/-- Normalized Gaussian kernel of standard deviation `σ > 0`. -/
def gaussKernel (σ z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(z ^ 2) / (2 * σ ^ 2))

lemma gaussKernel_nonneg {σ : ℝ} (hσ : 0 < σ) (z : ℝ) : 0 ≤ gaussKernel σ z := by
  unfold gaussKernel
  positivity

lemma gaussKernel_continuous {σ : ℝ} : Continuous (gaussKernel σ) := by
  unfold gaussKernel
  fun_prop

lemma gaussKernel_integrable {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussKernel σ) := by
  have h1 : Integrable (fun z : ℝ => Real.exp (-(1 / (2 * σ ^ 2)) * z ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have h2 : gaussKernel σ = fun z : ℝ =>
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(1 / (2 * σ ^ 2)) * z ^ 2) := by
    ext z; unfold gaussKernel; congr 2; ring
  rw [h2]
  exact h1.const_mul _

lemma integral_gaussKernel {σ : ℝ} (hσ : 0 < σ) : ∫ z : ℝ, gaussKernel σ z = 1 := by
  unfold gaussKernel
  rw [integral_const_mul]
  have h2 : (fun z : ℝ => Real.exp (-(z ^ 2) / (2 * σ ^ 2))) =
      (fun z : ℝ => Real.exp (-(1 / (2 * σ ^ 2)) * z ^ 2)) := by
    ext z; congr 1; ring
  rw [h2, integral_gaussian]
  have hsq : Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) = Real.sqrt (2 * Real.pi) * σ := by
    have hdiv : Real.pi / (1 / (2 * σ ^ 2)) = (2 * Real.pi) * σ ^ 2 := by field_simp
    rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hsq]
  have hne : Real.sqrt (2 * Real.pi) * σ ≠ 0 := by positivity
  exact inv_mul_cancel₀ hne

/-- Exact Fourier inversion of the Gaussian kernel:
`∫ y, exp(-2π²σ²y² + 2πiuy) dy = gaussKernel σ u`. -/
lemma gaussKernel_fourier_inversion {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    ∫ y : ℝ, Complex.exp ((-(2 * Real.pi ^ 2 * σ ^ 2 : ℝ) : ℂ) * (y : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (y : ℂ)) = (gaussKernel σ u : ℂ) := by
  have hb : ((-(2 * Real.pi ^ 2 * σ ^ 2 : ℝ) : ℂ)).re < 0 := by
    rw [Complex.neg_re, Complex.ofReal_re]
    exact neg_lt_zero.mpr (by positivity)
  have hquad := integral_cexp_quadratic hb (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) 0
  simp only [add_zero] at hquad
  rw [hquad]
  have hneg : -((-(2 * Real.pi ^ 2 * σ ^ 2 : ℝ) : ℂ)) = ((2 * Real.pi ^ 2 * σ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hcoeff : ((Real.pi : ℂ) / -((-(2 * Real.pi ^ 2 * σ ^ 2 : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
      (((Real.sqrt (2 * Real.pi) * σ)⁻¹ : ℝ) : ℂ) := by
    rw [hneg]
    have hdiv : (Real.pi : ℂ) / ((2 * Real.pi ^ 2 * σ ^ 2 : ℝ) : ℂ) =
        (((2 * Real.pi * σ ^ 2)⁻¹ : ℝ) : ℂ) := by
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
      field_simp [hpi, hσc]
    rw [hdiv]
    have hpos : (0 : ℝ) ≤ (2 * Real.pi * σ ^ 2)⁻¹ := by positivity
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hpos]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hexp : Complex.exp (0 - (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ 2 /
      (4 * (-(2 * Real.pi ^ 2 * σ ^ 2 : ℝ) : ℂ))) =
      ((Real.exp (-(u ^ 2) / (2 * σ ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    have hnum : (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ 2 =
        -(4 * (Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 2) := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination 4 * (Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 2 * hI2
    rw [hnum]
    push_cast
    field_simp [hpi, hσc]
    ring
  rw [hcoeff, hexp]
  unfold gaussKernel
  push_cast
  rfl

/-- Right-tail bound for the Gaussian kernel: for `R ≥ 1`,
`∫_{Rσ}^∞ gaussKernel σ z dz ≤ (1/2) * exp(-R²/2)`. -/
lemma gaussKernel_tail_Ioi {σ R : ℝ} (hσ : 0 < σ) (hR : 1 ≤ R) :
    ∫ z in Set.Ioi (R * σ), gaussKernel σ z ≤ (1 / 2 : ℝ) * Real.exp (-(R ^ 2) / 2) := by
  have hint_g : IntegrableOn (gaussKernel σ) (Set.Ioi (R * σ)) :=
    (gaussKernel_integrable hσ).integrableOn
  let F : ℝ → ℝ := fun z => -((Real.sqrt (2 * Real.pi) * R)⁻¹ * Real.exp (-(z ^ 2) / (2 * σ ^ 2)))
  let f : ℝ → ℝ := fun z => (z / (R * σ)) * gaussKernel σ z
  have hderiv : ∀ z : ℝ, HasDerivAt F (f z) z := by
    intro z
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / (2 * σ ^ 2)) (-(z / σ ^ 2)) z := by
      have ha : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by
        simpa using hasDerivAt_pow 2 z
      have hb := ha.neg.div_const (2 * σ ^ 2)
      refine hb.congr_deriv ?_
      field_simp [hσ.ne']
    have h2 := ((h1.exp).const_mul (Real.sqrt (2 * Real.pi) * R)⁻¹).neg
    refine h2.congr_deriv ?_
    dsimp only [f, gaussKernel]
    have hRne : R ≠ 0 := by linarith
    have hpine : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hσ.ne', hRne, hpine]
  have hf_cont : Continuous f := by
    dsimp only [f]
    exact (continuous_id.div_const (R * σ)).mul gaussKernel_continuous
  have hf_int : IntegrableOn f (Set.Ioi (R * σ)) := by
    have hdom : Integrable (fun z : ℝ => (Real.sqrt (2 * Real.pi) * R)⁻¹ *
        (|z| / σ ^ 2) * Real.exp (-(z ^ 2) / (2 * σ ^ 2))) := by
      have hbase : Integrable (fun z : ℝ => Real.exp (-(1 / (4 * σ ^ 2)) * z ^ 2)) :=
        integrable_exp_neg_mul_sq (by positivity)
      have hdom2 := hbase.const_mul ((Real.sqrt (2 * Real.pi) * R)⁻¹ * (2 / σ))
      refine hdom2.mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hexp_le : |z| / (2 * σ) ≤ Real.exp (z ^ 2 / (4 * σ ^ 2)) := by
        have h1 : |z| / (2 * σ) ≤ 1 + (|z| / (2 * σ)) ^ 2 := by
          nlinarith [sq_nonneg (|z| / (2 * σ) - 1)]
        have h2 : 1 + (|z| / (2 * σ)) ^ 2 ≤ Real.exp ((|z| / (2 * σ)) ^ 2) := by
          linarith [Real.add_one_le_exp ((|z| / (2 * σ)) ^ 2)]
        have h3 : (|z| / (2 * σ)) ^ 2 = z ^ 2 / (4 * σ ^ 2) := by
          rw [div_pow, sq_abs]; ring
        rw [← h3]; exact h1.trans h2
      have hmul : (|z| / σ ^ 2) * Real.exp (-(z ^ 2) / (2 * σ ^ 2)) ≤
          (2 / σ) * Real.exp (-(1 / (4 * σ ^ 2)) * z ^ 2) := by
        have heq : Real.exp (-(z ^ 2) / (2 * σ ^ 2)) =
            Real.exp (-(z ^ 2 / (4 * σ ^ 2))) * Real.exp (-(1 / (4 * σ ^ 2)) * z ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [heq, ← mul_assoc]
        have h4 : (|z| / σ ^ 2) * Real.exp (-(z ^ 2 / (4 * σ ^ 2))) ≤ 2 / σ := by
          rw [Real.exp_neg]
          have hpos_e : 0 < Real.exp (z ^ 2 / (4 * σ ^ 2)) := Real.exp_pos _
          rw [← div_eq_mul_inv, div_le_iff₀ hpos_e]
          have h5 := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 2 / σ)
          calc |z| / σ ^ 2 = (2 / σ) * (|z| / (2 * σ)) := by field_simp [hσ.ne']
            _ ≤ (2 / σ) * Real.exp (z ^ 2 / (4 * σ ^ 2)) := h5
        exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      have hc0 : 0 ≤ (Real.sqrt (2 * Real.pi) * R)⁻¹ := by positivity
      calc (Real.sqrt (2 * Real.pi) * R)⁻¹ * (|z| / σ ^ 2) * Real.exp (-(z ^ 2) / (2 * σ ^ 2))
          = (Real.sqrt (2 * Real.pi) * R)⁻¹ * ((|z| / σ ^ 2) * Real.exp (-(z ^ 2) / (2 * σ ^ 2))) := by ring
        _ ≤ (Real.sqrt (2 * Real.pi) * R)⁻¹ * ((2 / σ) * Real.exp (-(1 / (4 * σ ^ 2)) * z ^ 2)) :=
            mul_le_mul_of_nonneg_left hmul hc0
        _ = (Real.sqrt (2 * Real.pi) * R)⁻¹ * (2 / σ) * Real.exp (-(1 / (4 * σ ^ 2)) * z ^ 2) := by ring
    refine hdom.integrableOn.mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [f, gaussKernel]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < R * σ),
      abs_of_pos (by positivity : 0 < (Real.sqrt (2 * Real.pi) * σ)⁻¹),
      abs_of_pos (Real.exp_pos _)]
    have hRne : R ≠ 0 := by linarith
    have hpine : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    exact le_of_eq (by field_simp [hσ.ne', hRne, hpine])
  have hF_tendsto : Tendsto F atTop (nhds 0) := by
    have hlin : Tendsto (fun z : ℝ => -(z ^ 2) / (2 * σ ^ 2)) atTop atBot := by
      have hsq : Tendsto (fun z : ℝ => z ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hdiv : Tendsto (fun z : ℝ => z ^ 2 / (2 * σ ^ 2)) atTop atTop :=
        hsq.atTop_div_const (by positivity)
      exact (tendsto_neg_atTop_atBot.comp hdiv).congr fun z => by dsimp; ring
    have hexp0 : Tendsto (fun z : ℝ => Real.exp (-(z ^ 2) / (2 * σ ^ 2))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa [F] using (hexp0.const_mul (Real.sqrt (2 * Real.pi) * R)⁻¹).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ => hderiv z) hf_int hF_tendsto
  have hle : ∫ z in Set.Ioi (R * σ), gaussKernel σ z ≤ ∫ z in Set.Ioi (R * σ), f z := by
    refine setIntegral_mono_on hint_g hf_int measurableSet_Ioi fun z hz => ?_
    have hzgt : R * σ < z := hz
    have hge1 : 1 ≤ z / (R * σ) := (one_le_div (by positivity)).mpr hzgt.le
    calc gaussKernel σ z = 1 * gaussKernel σ z := (one_mul _).symm
      _ ≤ (z / (R * σ)) * gaussKernel σ z :=
          mul_le_mul_of_nonneg_right hge1 (gaussKernel_nonneg hσ z)
  rw [hftc, zero_sub] at hle
  have hFval : -F (R * σ) = (Real.sqrt (2 * Real.pi) * R)⁻¹ * Real.exp (-(R ^ 2) / 2) := by
    dsimp only [F]
    rw [neg_neg]
    congr 2
    field_simp [hσ.ne']
  rw [hFval] at hle
  have hcoeff : (Real.sqrt (2 * Real.pi) * R)⁻¹ ≤ (1 / 2 : ℝ) := by
    have h4le : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h2le : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith)
    have h2R : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) * R := by nlinarith
    rw [one_div]
    exact inv_anti₀ (by norm_num) h2R
  exact hle.trans (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)

private lemma setIntegral_Iio_neg_eq_Ioi (f : ℝ → ℝ) (hf : ∀ x, f (-x) = f x) (a : ℝ) :
    ∫ x in Set.Iio (-a), f x = ∫ x in Set.Ioi a, f x := by
  rw [← MeasureTheory.integral_indicator measurableSet_Iio,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_neg_eq_self ((Set.Iio (-a)).indicator f)]
  congr 1; ext x
  by_cases hx : a < x
  · have h1 : -x ∈ Set.Iio (-a) := by simp [Set.mem_Iio, hx]
    have h2 : x ∈ Set.Ioi a := hx
    simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hf x]
  · have h1 : -x ∉ Set.Iio (-a) := by simp [Set.mem_Iio, hx]
    have h2 : x ∉ Set.Ioi a := hx
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- Symmetric tail bound for `gaussKernel σ` on `(-∞, -Rσ)`. -/
lemma gaussKernel_tail_Iio {σ R : ℝ} (hσ : 0 < σ) (hR : 1 ≤ R) :
    ∫ z in Set.Iio (-(R * σ)), gaussKernel σ z ≤ (1 / 2 : ℝ) * Real.exp (-(R ^ 2) / 2) := by
  rw [setIntegral_Iio_neg_eq_Ioi (gaussKernel σ) (fun z => by simp [gaussKernel]) (R * σ)]
  exact gaussKernel_tail_Ioi hσ hR

/-- Central mass lower bound for `gaussKernel σ`: for `R ≥ 1`,
`1 - exp(-R²/2) ≤ ∫_{-Rσ}^{Rσ} gaussKernel σ z dz`. -/
lemma gaussKernel_central_mass {σ R : ℝ} (hσ : 0 < σ) (hR : 1 ≤ R) :
    1 - Real.exp (-(R ^ 2) / 2) ≤ ∫ z in (-(R * σ))..(R * σ), gaussKernel σ z := by
  have hRσ : 0 ≤ R * σ := by positivity
  have hint := gaussKernel_integrable hσ
  have hsplit1 : ∫ z : ℝ, gaussKernel σ z =
      (∫ z in Set.Iic (R * σ), gaussKernel σ z) + ∫ z in Set.Ioi (R * σ), gaussKernel σ z := by
    rw [← integral_add_compl measurableSet_Iic hint, Set.compl_Iic]
  have hsplit2 : ∫ z in Set.Iic (R * σ), gaussKernel σ z =
      (∫ z in Set.Iic (-(R * σ)), gaussKernel σ z) +
      ∫ z in Set.Ioc (-(R * σ)) (R * σ), gaussKernel σ z := by
    have hunion : Set.Iic (-(R * σ)) ∪ Set.Ioc (-(R * σ)) (R * σ) = Set.Iic (R * σ) :=
      Set.Iic_union_Ioc_eq_Iic (by linarith)
    have hdisj : Disjoint (Set.Iic (-(R * σ))) (Set.Ioc (-(R * σ)) (R * σ)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx1 hx2.1
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
  have hIic_eq : ∫ z in Set.Iic (-(R * σ)), gaussKernel σ z =
      ∫ z in Set.Iio (-(R * σ)), gaussKernel σ z :=
    setIntegral_congr_set Iio_ae_eq_Iic.symm
  have hIoc_eq : ∫ z in (-(R * σ))..(R * σ), gaussKernel σ z =
      ∫ z in Set.Ioc (-(R * σ)) (R * σ), gaussKernel σ z :=
    intervalIntegral.integral_of_le (by linarith)
  have htot := integral_gaussKernel hσ
  have ht1 := gaussKernel_tail_Ioi hσ hR
  have ht2 := gaussKernel_tail_Iio hσ hR
  linarith

/-! ### Part 2: Gaussian-smoothed box and its Fourier transform -/

/-- Gaussian-smoothed indicator of `[a, b]`: `Φ_{[a, b]}(t) = ∫_a^b gaussKernel σ (t - s) ds`. -/
def smoothBox (σ a b t : ℝ) : ℝ :=
  ∫ s in a..b, gaussKernel σ (t - s)

lemma smoothBox_nonneg {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) (t : ℝ) :
    0 ≤ smoothBox σ a b t :=
  intervalIntegral.integral_nonneg hab fun _ _ => gaussKernel_nonneg hσ _

lemma smoothBox_le_one {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) (t : ℝ) :
    smoothBox σ a b t ≤ 1 := by
  unfold smoothBox
  rw [intervalIntegral.integral_of_le hab]
  have hsub : ∫ s in Set.Ioc a b, gaussKernel σ (t - s) ≤ ∫ s : ℝ, gaussKernel σ (t - s) :=
    setIntegral_le_integral ((gaussKernel_integrable hσ).comp_sub_left t)
      (Filter.Eventually.of_forall fun _ => gaussKernel_nonneg hσ _)
  have htot : ∫ s : ℝ, gaussKernel σ (t - s) = 1 := by
    rw [MeasureTheory.integral_sub_left_eq_self (gaussKernel σ) volume t]
    exact integral_gaussKernel hσ
  linarith

lemma smoothBox_ge_on_inner {σ R a b t : ℝ} (hσ : 0 < σ) (hR : 1 ≤ R)
    (ht1 : a ≤ t) (ht2 : t ≤ b) :
    1 - Real.exp (-(R ^ 2) / 2) ≤ smoothBox σ (a - R * σ) (b + R * σ) t := by
  unfold smoothBox
  have hRσ : 0 ≤ R * σ := by positivity
  have hsub : ∫ s in (t - R * σ)..(t + R * σ), gaussKernel σ (t - s) ≤
      ∫ s in (a - R * σ)..(b + R * σ), gaussKernel σ (t - s) := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_mono_set ((gaussKernel_integrable hσ).comp_sub_left t).integrableOn
      (Filter.Eventually.of_forall fun _ => gaussKernel_nonneg hσ _) ?_
    exact Filter.Eventually.of_forall fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hchg : ∫ s in (t - R * σ)..(t + R * σ), gaussKernel σ (t - s) =
      ∫ z in (-(R * σ))..(R * σ), gaussKernel σ z := by
    have h1 := intervalIntegral.integral_comp_sub_left (f := gaussKernel σ) t (a := t - R * σ) (b := t + R * σ)
    have heq1 : t - (t + R * σ) = -(R * σ) := by ring
    have heq2 : t - (t - R * σ) = R * σ := by ring
    rw [heq1, heq2] at h1
    exact h1
  rw [hchg] at hsub
  exact (gaussKernel_central_mass hσ hR).trans hsub

lemma smoothBox_le_outside_right {σ R a b t : ℝ} (hσ : 0 < σ) (hR : 1 ≤ R)
    (hab : a ≤ b) (ht : b + R * σ ≤ t) :
    smoothBox σ a b t ≤ (1 / 2 : ℝ) * Real.exp (-(R ^ 2) / 2) := by
  unfold smoothBox
  have hchg := intervalIntegral.integral_comp_sub_left (f := gaussKernel σ) t (a := a) (b := b)
  rw [hchg, intervalIntegral.integral_of_le (by linarith)]
  have hsub : ∫ z in Set.Ioc (t - b) (t - a), gaussKernel σ z ≤
      ∫ z in Set.Ioi (R * σ), gaussKernel σ z := by
    refine setIntegral_mono_set (gaussKernel_integrable hσ).integrableOn
      (Filter.Eventually.of_forall fun _ => gaussKernel_nonneg hσ _) ?_
    exact Filter.Eventually.of_forall fun z hz => by
      have hz1 : t - b < z := hz.1
      show R * σ < z
      linarith
  exact hsub.trans (gaussKernel_tail_Ioi hσ hR)

lemma smoothBox_le_outside_left {σ R a b t : ℝ} (hσ : 0 < σ) (hR : 1 ≤ R)
    (hab : a ≤ b) (ht : t ≤ a - R * σ) :
    smoothBox σ a b t ≤ (1 / 2 : ℝ) * Real.exp (-(R ^ 2) / 2) := by
  unfold smoothBox
  have hchg := intervalIntegral.integral_comp_sub_left (f := gaussKernel σ) t (a := a) (b := b)
  rw [hchg, intervalIntegral.integral_of_le (by linarith)]
  have hsub : ∫ z in Set.Ioc (t - b) (t - a), gaussKernel σ z ≤
      ∫ z in Set.Iic (-(R * σ)), gaussKernel σ z := by
    refine setIntegral_mono_set (gaussKernel_integrable hσ).integrableOn
      (Filter.Eventually.of_forall fun _ => gaussKernel_nonneg hσ _) ?_
    exact Filter.Eventually.of_forall fun z hz => by
      have hz2 : z ≤ t - a := hz.2
      show z ≤ -(R * σ)
      linarith
  have hIic : ∫ z in Set.Iic (-(R * σ)), gaussKernel σ z =
      ∫ z in Set.Iio (-(R * σ)), gaussKernel σ z :=
    setIntegral_congr_set Iio_ae_eq_Iic.symm
  rw [hIic] at hsub
  exact hsub.trans (gaussKernel_tail_Iio hσ hR)

lemma smoothBox_continuous {σ a b : ℝ} (hσ : 0 < σ) : Continuous (smoothBox σ a b) := by
  unfold smoothBox
  rw [continuous_iff_continuousAt]
  intro t0
  exact intervalIntegral.continuousAt_of_dominated_interval (μ := volume) (a := a) (b := b)
    (F := fun t s => gaussKernel σ (t - s))
    (bound := fun _ => (Real.sqrt (2 * Real.pi) * σ)⁻¹)
    (Filter.Eventually.of_forall fun t =>
      (gaussKernel_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun s _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussKernel_nonneg hσ _)]
      unfold gaussKernel
      have he : Real.exp (-((t - s) ^ 2) / (2 * σ ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      exact mul_le_of_le_one_right (by positivity) he)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun s _ =>
      (gaussKernel_continuous.comp (continuous_id.sub continuous_const)).continuousAt)

lemma integral_smoothBox_le_len {σ a b c d : ℝ} (hσ : 0 < σ) (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ t in c..d, smoothBox σ a b t ≤ b - a := by
  rw [intervalIntegral.integral_of_le hcd]
  have hint_prod : Integrable (fun p : ℝ × ℝ => gaussKernel σ (p.1 - p.2))
      ((volume.restrict (Set.Ioc c d)).prod (volume.restrict (Set.Ioc a b))) := by
    have hbd : ∀ p : ℝ × ℝ, ‖gaussKernel σ (p.1 - p.2)‖ ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ := fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussKernel_nonneg hσ _)]
      unfold gaussKernel
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    exact (integrable_const ((Real.sqrt (2 * Real.pi) * σ)⁻¹)).mono'
      (gaussKernel_continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Filter.Eventually.of_forall hbd)
  have hswap : ∫ t in Set.Ioc c d, ∫ s in Set.Ioc a b, gaussKernel σ (t - s) =
      ∫ s in Set.Ioc a b, ∫ t in Set.Ioc c d, gaussKernel σ (t - s) :=
    MeasureTheory.integral_integral_swap hint_prod
  have hrew : ∫ t in Set.Ioc c d, smoothBox σ a b t =
      ∫ t in Set.Ioc c d, ∫ s in Set.Ioc a b, gaussKernel σ (t - s) :=
    setIntegral_congr_fun measurableSet_Ioc fun t _ => intervalIntegral.integral_of_le hab
  rw [hrew, hswap]
  have hinner : ∀ s ∈ Set.Ioc a b, ∫ t in Set.Ioc c d, gaussKernel σ (t - s) ≤ 1 := fun s _ => by
    have h1 : ∫ t in Set.Ioc c d, gaussKernel σ (t - s) ≤ ∫ t : ℝ, gaussKernel σ (t - s) :=
      setIntegral_le_integral ((gaussKernel_integrable hσ).comp_sub_right s)
        (Filter.Eventually.of_forall fun _ => gaussKernel_nonneg hσ _)
    have h2 : ∫ t : ℝ, gaussKernel σ (t - s) = 1 := by
      rw [MeasureTheory.integral_sub_right_eq_self (gaussKernel σ) s]
      exact integral_gaussKernel hσ
    linarith
  have hint_in : IntegrableOn (fun s => ∫ t in Set.Ioc c d, gaussKernel σ (t - s)) (Set.Ioc a b) :=
    hint_prod.swap.integral_prod_left
  calc ∫ s in Set.Ioc a b, ∫ t in Set.Ioc c d, gaussKernel σ (t - s)
      ≤ ∫ _s in Set.Ioc a b, (1 : ℝ) :=
        setIntegral_mono_on hint_in (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hinner
    _ = b - a := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]

lemma integral_smoothBox_ge_inner {σ R a b c d : ℝ} (hσ : 0 < σ) (hR : 1 ≤ R)
    (hab : a ≤ b) (hca : c + R * σ ≤ a) (hbd : b + R * σ ≤ d) :
    (b - a) * (1 - Real.exp (-(R ^ 2) / 2)) ≤ ∫ t in c..d, smoothBox σ a b t := by
  have hRσ : 0 ≤ R * σ := by positivity
  have hcd : c ≤ d := by linarith
  rw [intervalIntegral.integral_of_le hcd]
  have hint_prod : Integrable (fun p : ℝ × ℝ => gaussKernel σ (p.1 - p.2))
      ((volume.restrict (Set.Ioc c d)).prod (volume.restrict (Set.Ioc a b))) := by
    have hbd' : ∀ p : ℝ × ℝ, ‖gaussKernel σ (p.1 - p.2)‖ ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ := fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussKernel_nonneg hσ _)]
      unfold gaussKernel
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    exact (integrable_const ((Real.sqrt (2 * Real.pi) * σ)⁻¹)).mono'
      (gaussKernel_continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Filter.Eventually.of_forall hbd')
  have hrew : ∫ t in Set.Ioc c d, smoothBox σ a b t =
      ∫ t in Set.Ioc c d, ∫ s in Set.Ioc a b, gaussKernel σ (t - s) :=
    setIntegral_congr_fun measurableSet_Ioc fun t _ => intervalIntegral.integral_of_le hab
  rw [hrew, MeasureTheory.integral_integral_swap hint_prod]
  have hinner : ∀ s ∈ Set.Ioc a b,
      1 - Real.exp (-(R ^ 2) / 2) ≤ ∫ t in Set.Ioc c d, gaussKernel σ (t - s) := fun s hs => by
    have h1 : ∫ t in Set.Ioc (s - R * σ) (s + R * σ), gaussKernel σ (t - s) ≤
        ∫ t in Set.Ioc c d, gaussKernel σ (t - s) := by
      refine setIntegral_mono_set ((gaussKernel_integrable hσ).comp_sub_right s).integrableOn
        (Filter.Eventually.of_forall fun _ => gaussKernel_nonneg hσ _) ?_
      exact Filter.Eventually.of_forall fun t ht => ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have h2 : ∫ t in Set.Ioc (s - R * σ) (s + R * σ), gaussKernel σ (t - s) =
        ∫ z in (-(R * σ))..(R * σ), gaussKernel σ z := by
      rw [← intervalIntegral.integral_of_le (by linarith)]
      have hchg := intervalIntegral.integral_comp_sub_right (f := gaussKernel σ) s
        (a := s - R * σ) (b := s + R * σ)
      have heq1 : s - R * σ - s = -(R * σ) := by ring
      have heq2 : s + R * σ - s = R * σ := by ring
      rw [heq1, heq2] at hchg
      exact hchg
    rw [h2] at h1
    exact (gaussKernel_central_mass hσ hR).trans h1
  have hint_in : IntegrableOn (fun s => ∫ t in Set.Ioc c d, gaussKernel σ (t - s)) (Set.Ioc a b) :=
    hint_prod.swap.integral_prod_left
  calc (b - a) * (1 - Real.exp (-(R ^ 2) / 2))
      = ∫ _s in Set.Ioc a b, (1 - Real.exp (-(R ^ 2) / 2)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]
    _ ≤ ∫ s in Set.Ioc a b, ∫ t in Set.Ioc c d, gaussKernel σ (t - s) :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_in measurableSet_Ioc hinner

/-- Fourier transform of `smoothBox σ a b`:
`smoothBoxHat σ a b y = (∫_a^b exp(-2πisy) ds) * exp(-2π²σ²y²)`. -/
def smoothBoxHat (σ a b y : ℝ) : ℂ :=
  (∫ s in a..b, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ)))) *
    ((Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) : ℝ) : ℂ)

lemma smoothBoxHat_continuous {σ a b : ℝ} : Continuous (smoothBoxHat σ a b) := by
  unfold smoothBoxHat
  have h1 : Continuous (fun y : ℝ => ∫ s in a..b,
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ)))) := by
    rw [continuous_iff_continuousAt]
    intro y0
    refine intervalIntegral.continuousAt_of_dominated_interval (μ := volume) (a := a) (b := b)
      (F := fun (y : ℝ) (s : ℝ) => Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ))))
      (bound := fun _ => (1 : ℝ))
      (Filter.Eventually.of_forall fun y => (by fun_prop : Continuous fun s : ℝ =>
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun (y : ℝ) => Filter.Eventually.of_forall fun (s : ℝ) _ => by
        have harg : -(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ)) =
            ((-(2 * Real.pi * s * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I])
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun (s : ℝ) _ =>
        (by fun_prop : Continuous fun y : ℝ =>
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ)))).continuousAt)
  exact h1.mul (by fun_prop)

lemma norm_smoothBoxHat_le_len {σ a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    ‖smoothBoxHat σ a b y‖ ≤ (b - a) * Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) := by
  unfold smoothBoxHat
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : ‖∫ s in a..b, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ)))‖ ≤
      b - a := by
    calc ‖∫ s in a..b, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ)))‖
        ≤ ∫ s in a..b, ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ _s in a..b, (1 : ℝ) := by
          refine intervalIntegral.integral_congr fun s _ => ?_
          have harg : -(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ)) =
              ((-(2 * Real.pi * s * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
      _ = b - a := by simp
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

lemma integral_cexp_box_eq {a b y : ℝ} (hy : y ≠ 0) :
    ∫ s in a..b, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ))) =
      (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (y : ℂ))) -
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (y : ℂ)))) /
        (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) := by
  set c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hy))
  have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt
      (fun u : ℝ => Complex.exp (c * (u : ℂ)) / c)
      (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ)))) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c
    have h2 := (h1.cexp).div_const c
    refine h2.congr_deriv ?_
    rw [mul_div_cancel_right₀ _ hc]
    congr 1; dsimp only [c]; ring
  have hint : IntervalIntegrable (fun s : ℝ =>
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ)))) volume a b :=
    (by fun_prop : Continuous fun s : ℝ =>
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ)))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [c]
  have hne : 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hy)
  have heq1 : -(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) * (b : ℂ) =
      -(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (y : ℂ)) := by ring
  have heq2 : -(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) * (a : ℂ) =
      -(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (y : ℂ)) := by ring
  rw [heq1, heq2]
  field_simp [hne]
  ring

lemma norm_smoothBoxHat_le_inv {σ a b y : ℝ} (hy : y ≠ 0) :
    ‖smoothBoxHat σ a b y‖ ≤
      (1 / (Real.pi * |y|)) * Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) := by
  unfold smoothBoxHat
  rw [integral_cexp_box_eq hy, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hnum : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (y : ℂ))) -
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (y : ℂ)))‖ ≤ 2 := by
    calc _ ≤ ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (y : ℂ)))‖ +
            ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (y : ℂ)))‖ :=
          norm_sub_le _ _
      _ = 1 + 1 := by
          have ha : -(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (y : ℂ)) =
              ((-(2 * Real.pi * a * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          have hb : -(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (y : ℂ)) =
              ((-(2 * Real.pi * b * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [ha, hb, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
      _ = 2 := by norm_num
  have hden : ‖2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)‖ = 2 * Real.pi * |y| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hden]
  have hdiv : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (y : ℂ))) -
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (y : ℂ)))‖ /
      (2 * Real.pi * |y|) ≤ 1 / (Real.pi * |y|) := by
    have hpos : 0 < 2 * Real.pi * |y| := by positivity
    calc _ ≤ 2 / (2 * Real.pi * |y|) := div_le_div_of_nonneg_right hnum hpos.le
      _ = 1 / (Real.pi * |y|) := by field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hy]
  exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le

lemma smoothBoxHat_integrable {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    Integrable (smoothBoxHat σ a b) := by
  have hbase : Integrable (fun y : ℝ => Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * y ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  refine (hbase.const_mul (b - a)).mono' smoothBoxHat_continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have h := norm_smoothBoxHat_le_len (σ := σ) hab y
  have heq : -(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2) = -(2 * Real.pi ^ 2 * σ ^ 2) * y ^ 2 := by ring
  rw [heq] at h
  exact h

/-- Exact Fourier inversion for `smoothBox σ a b`:
`smoothBox σ a b t = ∫ y, smoothBoxHat σ a b y * exp(2πity) dy`. -/
lemma smoothBox_eq_integral_hat {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) (t : ℝ) :
    (smoothBox σ a b t : ℂ) =
      ∫ y : ℝ, smoothBoxHat σ a b y *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ)) := by
  unfold smoothBox
  rw [intervalIntegral.integral_of_le hab]
  change Complex.ofRealCLM (∫ x in Set.Ioc a b, gaussKernel σ (t - x)) = _
  rw [← Complex.ofRealCLM.integral_comp_comm
    ((gaussKernel_integrable hσ).comp_sub_left t).integrableOn]
  have hpt : ∀ s : ℝ, Complex.ofRealCLM (gaussKernel σ (t - s)) =
      ∫ y : ℝ, Complex.exp ((-(2 * Real.pi ^ 2 * σ ^ 2 : ℝ) : ℂ) * (y : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((t - s : ℝ) : ℂ) * (y : ℂ)) := fun s =>
    (gaussKernel_fourier_inversion hσ (t - s)).symm
  simp_rw [hpt]
  let K : ℝ × ℝ → ℂ := fun p =>
    Complex.exp ((-(2 * Real.pi ^ 2 * σ ^ 2 : ℝ) : ℂ) * (p.2 : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * ((t - p.1 : ℝ) : ℂ) * (p.2 : ℂ))
  have hK_norm : ∀ p : ℝ × ℝ, ‖K p‖ = Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * p.2 ^ 2) := fun p => by
    dsimp only [K]
    rw [Complex.norm_exp]
    congr 1
    have h1 : ((-(2 * Real.pi ^ 2 * σ ^ 2 : ℝ) : ℂ) * (p.2 : ℂ) ^ 2).re =
        -(2 * Real.pi ^ 2 * σ ^ 2) * p.2 ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 : (2 * (Real.pi : ℂ) * Complex.I * ((t - p.1 : ℝ) : ℂ) * (p.2 : ℂ)).re = 0 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * ((t - p.1 : ℝ) : ℂ) * (p.2 : ℂ) =
          (((2 * Real.pi * (t - p.1) * p.2 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
    rw [Complex.add_re, h1, h2, add_zero]
  have hK_int : Integrable K ((volume.restrict (Set.Ioc a b)).prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * p.2 ^ 2))
        ((volume.restrict (Set.Ioc a b)).prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod
        (integrable_exp_neg_mul_sq (b := 2 * Real.pi ^ 2 * σ ^ 2) (by positivity))
        |>.congr (Filter.Eventually.of_forall fun p => by simp)
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun p => by rw [hK_norm])
  rw [MeasureTheory.integral_integral_swap hK_int]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  unfold smoothBoxHat
  rw [intervalIntegral.integral_of_le hab]
  have hfact : ∀ s : ℝ,
      Complex.exp ((-(2 * Real.pi ^ 2 * σ ^ 2 : ℝ) : ℂ) * (y : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((t - s : ℝ) : ℂ) * (y : ℂ)) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ))) *
      (((Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ))) := fun s => by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hfact, MeasureTheory.integral_mul_const]
  ring

/-- Gaussian tail bound for `smoothBoxHat`: for `σ > 0`, `η > 0`, `1 ≤ σ * η`,
`∫_{|y| > η} ‖smoothBoxHat σ a b y‖ dy ≤ exp(-π² (σ η)²)`. -/
lemma smoothBoxHat_tail_integral {σ a b η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hση : 1 ≤ σ * η)
    (hab : a ≤ b) :
    ∫ y in {y : ℝ | η < |y|}, ‖smoothBoxHat σ a b y‖ ≤
      Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) := by
  have hint_hat : Integrable (fun y : ℝ => ‖smoothBoxHat σ a b y‖) :=
    (smoothBoxHat_integrable hσ hab).norm
  have hset : {y : ℝ | η < |y|} = Set.Iio (-η) ∪ Set.Ioi η := by
    ext y; simp [lt_abs, lt_neg]; tauto
  have hdisj : Disjoint (Set.Iio (-η)) (Set.Ioi η) :=
    Set.disjoint_left.mpr fun y h1 h2 => by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  rw [hset, setIntegral_union hdisj measurableSet_Ioi hint_hat.integrableOn hint_hat.integrableOn]
  have hdom_all : Integrable (fun y : ℝ => (1 / (Real.pi * η)) *
      Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) *
      Real.exp (-(Real.pi ^ 2 * σ ^ 2) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hmono : ∀ y : ℝ, η < |y| → ‖smoothBoxHat σ a b y‖ ≤
      (1 / (Real.pi * η)) * Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) *
      Real.exp (-(Real.pi ^ 2 * σ ^ 2) * y ^ 2) := fun y hy => by
    have hy0 : y ≠ 0 := by intro h0; rw [h0, abs_zero] at hy; linarith
    have h1 := norm_smoothBoxHat_le_inv (σ := σ) (a := a) (b := b) hy0
    have h2 : 1 / (Real.pi * |y|) ≤ 1 / (Real.pi * η) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hy.le Real.pi_pos.le)
    have h3 : Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) ≤
        Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) * Real.exp (-(Real.pi ^ 2 * σ ^ 2) * y ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hysq : η ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]; exact pow_le_pow_left₀ hη.le hy.le 2
      have hdiff : Real.pi ^ 2 * σ ^ 2 * (y ^ 2 - η ^ 2) ≥ 0 :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hysq)
      linarith [show -(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2) =
        -(Real.pi ^ 2 * (σ * η) ^ 2) + -(Real.pi ^ 2 * σ ^ 2) * y ^ 2 -
        Real.pi ^ 2 * σ ^ 2 * (y ^ 2 - η ^ 2) by ring]
    exact h1.trans (by
      calc (1 / (Real.pi * |y|)) * Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2))
          ≤ (1 / (Real.pi * η)) * (Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) *
              Real.exp (-(Real.pi ^ 2 * σ ^ 2) * y ^ 2)) :=
            mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
        _ = _ := by ring)
  have hgauss_half : ∫ y : ℝ, Real.exp (-(Real.pi ^ 2 * σ ^ 2) * y ^ 2) =
      1 / (Real.sqrt Real.pi * σ) := by
    rw [integral_gaussian]
    have hdiv : Real.pi / (Real.pi ^ 2 * σ ^ 2) = 1 / (Real.pi * σ ^ 2) := by
      field_simp [Real.pi_ne_zero, hσ.ne']
    rw [hdiv, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq hσ.le]
  have hcoeff_le : (1 / (Real.pi * η)) * (1 / (Real.sqrt Real.pi * σ)) ≤ 1 / 2 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hrt3 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt Real.pi := Real.sqrt_le_sqrt (by linarith)
    have hden1 : 3 ≤ Real.pi * Real.sqrt Real.pi := by nlinarith
    have hden : 2 ≤ Real.pi * Real.sqrt Real.pi * (σ * η) := by nlinarith
    calc (1 / (Real.pi * η)) * (1 / (Real.sqrt Real.pi * σ))
        = 1 / (Real.pi * Real.sqrt Real.pi * (σ * η)) := by
          field_simp [Real.pi_ne_zero, hη.ne', hσ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hden
  have h1 : ∫ y in Set.Ioi η, ‖smoothBoxHat σ a b y‖ ≤
      (1 / 2 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) := by
    calc ∫ y in Set.Ioi η, ‖smoothBoxHat σ a b y‖
        ≤ ∫ y in Set.Ioi η, (1 / (Real.pi * η)) * Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) *
            Real.exp (-(Real.pi ^ 2 * σ ^ 2) * y ^ 2) :=
          setIntegral_mono_on hint_hat.integrableOn hdom_all.integrableOn measurableSet_Ioi
            fun y hy => hmono y (lt_of_lt_of_le hy (le_abs_self y))
      _ ≤ ∫ y : ℝ, (1 / (Real.pi * η)) * Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) *
            Real.exp (-(Real.pi ^ 2 * σ ^ 2) * y ^ 2) :=
          setIntegral_le_integral hdom_all (Filter.Eventually.of_forall fun _ => by positivity)
      _ = ((1 / (Real.pi * η)) * (1 / (Real.sqrt Real.pi * σ))) *
            Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) := by
          rw [integral_const_mul, hgauss_half]; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_pos _).le
  have h2 : ∫ y in Set.Iio (-η), ‖smoothBoxHat σ a b y‖ ≤
      (1 / 2 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) := by
    calc ∫ y in Set.Iio (-η), ‖smoothBoxHat σ a b y‖
        ≤ ∫ y in Set.Iio (-η), (1 / (Real.pi * η)) * Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) *
            Real.exp (-(Real.pi ^ 2 * σ ^ 2) * y ^ 2) :=
          setIntegral_mono_on hint_hat.integrableOn hdom_all.integrableOn measurableSet_Iio
            fun y hy => hmono y (by rw [abs_of_neg (by linarith [Set.mem_Iio.mp hy])]; linarith [Set.mem_Iio.mp hy])
      _ ≤ ∫ y : ℝ, (1 / (Real.pi * η)) * Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) *
            Real.exp (-(Real.pi ^ 2 * σ ^ 2) * y ^ 2) :=
          setIntegral_le_integral hdom_all (Filter.Eventually.of_forall fun _ => by positivity)
      _ = ((1 / (Real.pi * η)) * (1 / (Real.sqrt Real.pi * σ))) *
            Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) := by
          rw [integral_const_mul, hgauss_half]; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_pos _).le
  linarith

/-- Majorizing weight `ρ(y)` for the `y`-integral after factoring out the `n`-dependent phases. -/
def rhoWeight (N σ y : ℝ) : ℝ :=
  if |y| ≤ 1 / N then 3 * N
  else Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) / (2 * Real.pi * |y|)

lemma rhoWeight_nonneg {N σ : ℝ} (hN : 0 < N) (y : ℝ) : 0 ≤ rhoWeight N σ y := by
  unfold rhoWeight
  split_ifs <;> positivity

lemma rhoWeight_intervalIntegrable {N σ η : ℝ} (hN : 0 < N) :
    IntervalIntegrable (rhoWeight N σ) volume (-η) η := by
  have hbd : ∀ y : ℝ, ‖rhoWeight N σ y‖ ≤ 3 * N := fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (rhoWeight_nonneg hN y)]
    unfold rhoWeight
    split_ifs with h
    · exact le_rfl
    · push Not at h
      have hy_pos : 0 < |y| := lt_trans (by positivity) h
      have h1 : Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.pi * σ * y)])
      have h2 : 1 / (2 * Real.pi * |y|) ≤ N / (2 * Real.pi) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 1 < N * |y| := by
          have := mul_lt_mul_of_pos_left h hN
          rwa [mul_one_div_cancel hN.ne'] at this
        nlinarith [Real.pi_pos]
      have h3 : N / (2 * Real.pi) ≤ 3 * N := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_gt_three]
      calc Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) / (2 * Real.pi * |y|)
          ≤ 1 / (2 * Real.pi * |y|) := div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ 3 * N := h2.trans h3
  have hmeas : Measurable (rhoWeight N σ) := by
    unfold rhoWeight
    exact Measurable.ite (measurableSet_le measurable_abs measurable_const)
      measurable_const (by fun_prop)
  exact (intervalIntegrable_const (c := 3 * N)).mono_fun' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall hbd)

/-- L1 bound on `rhoWeight`: for `3 ≤ N`, `0 < σ ≤ N`, `0 < η`,
`∫_{-η}^η rhoWeight N σ y dy ≤ 8 + (1/π) * log(N / σ)`. -/
lemma integral_rhoWeight_le {N σ η : ℝ} (hN : 3 ≤ N) (hσ : 0 < σ) (hσN : σ ≤ N) (hη : 0 < η) :
    ∫ y in (-η)..η, rhoWeight N σ y ≤ 8 + (1 / Real.pi) * Real.log (N / σ) := by
  have hN0 : 0 < N := by linarith
  have hdom : Integrable (rhoWeight N σ) := by
    have h1 : Integrable (fun y : ℝ => if |y| ≤ 1 / N then 3 * N else 0) := by
      have heq : (fun y : ℝ => if |y| ≤ 1 / N then 3 * N else 0) =
          (Set.Icc (-(1 / N)) (1 / N)).indicator (fun _ => 3 * N) := by
        ext y; simp [Set.indicator, abs_le]
      rw [heq]
      exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have h2 : Integrable (fun y : ℝ => if |y| ≤ 1 / N then 0 else
        Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) / (2 * Real.pi * |y|)) := by
      have hbase : Integrable (fun y : ℝ => (N / (2 * Real.pi)) *
          Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * y ^ 2)) :=
        (integrable_exp_neg_mul_sq (by positivity)).const_mul _
      have hm : Measurable (fun y : ℝ => if |y| ≤ 1 / N then (0 : ℝ) else
          Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) / (2 * Real.pi * |y|)) :=
        Measurable.ite (measurableSet_le measurable_abs measurable_const) measurable_const (by fun_prop)
      refine hbase.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
      split_ifs with h
      · simp; positivity
      · push Not at h
        have hy_pos : 0 < |y| := lt_trans (by positivity) h
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have heq : -(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2) = -(2 * Real.pi ^ 2 * σ ^ 2) * y ^ 2 := by ring
        rw [heq, div_eq_mul_inv, mul_comm]
        have hinv : (2 * Real.pi * |y|)⁻¹ ≤ N / (2 * Real.pi) := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          have : 1 < N * |y| := by
            have := mul_lt_mul_of_pos_left h hN0
            rwa [mul_one_div_cancel hN0.ne'] at this
          have hpi : (2 * Real.pi) ≠ 0 := by positivity
          calc (1 : ℝ) ≤ N * |y| := this.le
            _ = N / (2 * Real.pi) * (2 * Real.pi * |y|) := by field_simp [hpi]
        exact mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
    have hsum : rhoWeight N σ = fun y => (if |y| ≤ 1 / N then 3 * N else 0) +
        (if |y| ≤ 1 / N then 0 else Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) / (2 * Real.pi * |y|)) := by
      ext y; unfold rhoWeight; split_ifs <;> ring
    rw [hsum]
    exact h1.add h2
  have hle_all : ∫ y in (-η)..η, rhoWeight N σ y ≤ ∫ y : ℝ, rhoWeight N σ y := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hdom (Filter.Eventually.of_forall (rhoWeight_nonneg hN0))
  have heven : ∀ y : ℝ, rhoWeight N σ (-y) = rhoWeight N σ y := fun y => by
    simp [rhoWeight]
  have hsym : ∫ y : ℝ, rhoWeight N σ y = 2 * ∫ y in Set.Ioi (0 : ℝ), rhoWeight N σ y := by
    have h1 : ∫ y : ℝ, rhoWeight N σ y =
        (∫ y in Set.Iic (0 : ℝ), rhoWeight N σ y) + ∫ y in Set.Ioi (0 : ℝ), rhoWeight N σ y := by
      rw [← integral_add_compl measurableSet_Iic hdom, Set.compl_Iic]
    have h2 : ∫ y in Set.Iic (0 : ℝ), rhoWeight N σ y = ∫ y in Set.Iio (0 : ℝ), rhoWeight N σ y :=
      setIntegral_congr_set Iio_ae_eq_Iic.symm
    have h3 : ∫ y in Set.Iio (0 : ℝ), rhoWeight N σ y = ∫ y in Set.Ioi (0 : ℝ), rhoWeight N σ y := by
      simpa using setIntegral_Iio_neg_eq_Ioi (rhoWeight N σ) heven 0
    linarith
  have h1N_le_1σ : 1 / N ≤ 1 / σ := one_div_le_one_div_of_le hσ hσN
  have hsplit_pos : ∫ y in Set.Ioi (0 : ℝ), rhoWeight N σ y =
      (∫ y in Set.Ioc (0 : ℝ) (1 / N), rhoWeight N σ y) +
      (∫ y in Set.Ioc (1 / N) (1 / σ), rhoWeight N σ y) +
      (∫ y in Set.Ioi (1 / σ), rhoWeight N σ y) := by
    have hA : Set.Ioc (0 : ℝ) (1 / N) ∪ Set.Ioi (1 / N) = Set.Ioi (0 : ℝ) :=
      Set.Ioc_union_Ioi_eq_Ioi (by positivity)
    have hB : Set.Ioc (1 / N) (1 / σ) ∪ Set.Ioi (1 / σ) = Set.Ioi (1 / N) :=
      Set.Ioc_union_Ioi_eq_Ioi h1N_le_1σ
    have hdA : Disjoint (Set.Ioc (0 : ℝ) (1 / N)) (Set.Ioi (1 / N)) :=
      Set.disjoint_left.mpr fun y h1 h2 => not_lt.mpr h1.2 h2
    have hdB : Disjoint (Set.Ioc (1 / N) (1 / σ)) (Set.Ioi (1 / σ)) :=
      Set.disjoint_left.mpr fun y h1 h2 => not_lt.mpr h1.2 h2
    rw [← hA, setIntegral_union hdA measurableSet_Ioi hdom.integrableOn hdom.integrableOn,
      ← hB, setIntegral_union hdB measurableSet_Ioi hdom.integrableOn hdom.integrableOn, add_assoc]
  have hp1 : ∫ y in Set.Ioc (0 : ℝ) (1 / N), rhoWeight N σ y = 3 := by
    have hcongr : ∫ y in Set.Ioc (0 : ℝ) (1 / N), rhoWeight N σ y =
        ∫ _y in Set.Ioc (0 : ℝ) (1 / N), (3 * N) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      unfold rhoWeight
      rw [ite_eq_left (by rw [abs_of_pos hy.1]; exact hy.2)]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity)]
    field_simp [hN0.ne']
  have hp2 : ∫ y in Set.Ioc (1 / N) (1 / σ), rhoWeight N σ y ≤
      (1 / (2 * Real.pi)) * Real.log (N / σ) := by
    have hinv_int : IntegrableOn (fun y : ℝ => (1 / (2 * Real.pi)) * y⁻¹) (Set.Ioc (1 / N) (1 / σ)) := by
      have hcont : ContinuousOn (fun y : ℝ => (1 / (2 * Real.pi)) * y⁻¹) (Set.Icc (1 / N) (1 / σ)) :=
        continuousOn_const.mul (continuousOn_inv₀.mono fun y hy =>
          ne_of_gt (lt_of_lt_of_le (by positivity) hy.1))
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hle_inv : ∫ y in Set.Ioc (1 / N) (1 / σ), rhoWeight N σ y ≤
        ∫ y in Set.Ioc (1 / N) (1 / σ), (1 / (2 * Real.pi)) * y⁻¹ := by
      refine setIntegral_mono_on hdom.integrableOn hinv_int measurableSet_Ioc fun y hy => ?_
      have hy_pos : 0 < y := lt_trans (by positivity) hy.1
      unfold rhoWeight
      rw [ite_eq_right (by rw [abs_of_pos hy_pos]; exact not_le.mpr hy.1), abs_of_pos hy_pos]
      have he : Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.pi * σ * y)])
      calc Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) / (2 * Real.pi * y)
          ≤ 1 / (2 * Real.pi * y) := div_le_div_of_nonneg_right he (by positivity)
        _ = (1 / (2 * Real.pi)) * y⁻¹ := by field_simp [Real.pi_ne_zero, hy_pos.ne']
    have heval : ∫ y in Set.Ioc (1 / N) (1 / σ), (1 / (2 * Real.pi)) * y⁻¹ =
        (1 / (2 * Real.pi)) * Real.log (N / σ) := by
      rw [← intervalIntegral.integral_of_le h1N_le_1σ, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by positivity) (by positivity)]
      congr 1
      have : (1 / σ) / (1 / N) = N / σ := by field_simp [hN0.ne', hσ.ne']
      rw [this]
    linarith
  have hp3 : ∫ y in Set.Ioi (1 / σ), rhoWeight N σ y ≤ 1 := by
    have hdom3 : Integrable (fun y : ℝ => (σ / (2 * Real.pi)) *
        Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * y ^ 2)) :=
      (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    have hle3 : ∫ y in Set.Ioi (1 / σ), rhoWeight N σ y ≤
        ∫ y : ℝ, (σ / (2 * Real.pi)) * Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * y ^ 2) := by
      calc ∫ y in Set.Ioi (1 / σ), rhoWeight N σ y
          ≤ ∫ y in Set.Ioi (1 / σ), (σ / (2 * Real.pi)) *
              Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * y ^ 2) := by
            refine setIntegral_mono_on hdom.integrableOn hdom3.integrableOn measurableSet_Ioi fun y hy => ?_
            have hy_mem : 1 / σ < y := hy
            have hy_pos : 0 < y := lt_trans (by positivity) hy_mem
            have hy_gt : 1 / N < y := lt_of_le_of_lt h1N_le_1σ hy_mem
            unfold rhoWeight
            rw [ite_eq_right (by rw [abs_of_pos hy_pos]; exact not_le.mpr hy_gt), abs_of_pos hy_pos]
            have hinv : 1 / (2 * Real.pi * y) ≤ σ / (2 * Real.pi) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have h1 : 1 ≤ σ * y := by
                have := mul_le_mul_of_nonneg_left hy_mem.le hσ.le
                rwa [mul_one_div_cancel hσ.ne'] at this
              nlinarith [Real.pi_pos]
            have heq : -(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2) = -(2 * Real.pi ^ 2 * σ ^ 2) * y ^ 2 := by ring
            rw [heq, div_eq_mul_inv, mul_comm]
            simpa [one_div] using mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
        _ ≤ ∫ y : ℝ, (σ / (2 * Real.pi)) * Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * y ^ 2) :=
            setIntegral_le_integral hdom3 (Filter.Eventually.of_forall fun _ => by positivity)
    rw [integral_const_mul, integral_gaussian] at hle3
    have hsimp : (σ / (2 * Real.pi)) * Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * σ ^ 2)) =
        1 / (2 * Real.pi * Real.sqrt (2 * Real.pi)) := by
      have hdiv : Real.pi / (2 * Real.pi ^ 2 * σ ^ 2) = 1 / (2 * Real.pi * σ ^ 2) := by
        field_simp [Real.pi_ne_zero, hσ.ne']
      rw [hdiv, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hσ.le]
      field_simp [Real.pi_ne_zero, hσ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
    rw [hsimp] at hle3
    have hle1 : 1 / (2 * Real.pi * Real.sqrt (2 * Real.pi)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      nlinarith [Real.pi_gt_three]
    exact hle3.trans hle1
  linarith [hle_all, hsym, hsplit_pos, hp1, hp2, hp3,
    show 2 * ((1 / (2 * Real.pi)) * Real.log (N / σ)) = (1 / Real.pi) * Real.log (N / σ) by ring]

/-! ### Part 3: Lower bound `1 ≤ singularSeriesS n` -/

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a t)
    have ha1 := hf1 a (Finset.mem_insert_self a t)
    have ih' := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    have hsum0 : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hprod0 : 0 ≤ ∏ i ∈ t, (1 - f i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hf1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma sum_inv_sq_from_four (M : ℕ) :
    ∑ k ∈ Finset.Icc 4 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 3 := by
  have hle : ∑ k ∈ Finset.Icc 4 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Icc 4 M, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega : 1 ≤ k)
    rw [hksub]
    have hpos1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (4 : ℝ) ≤ k by exact_mod_cast hk4]
    have hpos2 : (0 : ℝ) < (k : ℝ) := by linarith
    have h1 : (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
      field_simp [hpos1.ne', hpos2.ne']; ring
    rw [h1]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have htel : ∑ k ∈ Finset.Icc 4 M, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) ≤ 1 / 3 := by
    by_cases hM : M < 4
    · have : Finset.Icc 4 M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty]; norm_num
    · push Not at hM
      have hrec : ∀ m : ℕ, 3 ≤ m →
          ∑ k ∈ Finset.Icc 4 m, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) =
            1 / 3 - 1 / (m : ℝ) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          have : Finset.Icc 4 3 = ∅ := Finset.Icc_eq_empty (by omega)
          rw [this, Finset.sum_empty]; norm_num
        | succ m hm ih =>
          have hIcc : Finset.Icc 4 (m + 1) = insert (m + 1) (Finset.Icc 4 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ Finset.Icc 4 m := by simp
          rw [hIcc, Finset.sum_insert hnot, ih]
          simp only [Nat.add_sub_cancel]
          ring
      rw [hrec M (by omega)]
      have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      linarith
  exact hle.trans htel

private lemma twinFactor_pos_local (p : ℕ) : 0 < twinFactor p := by
  unfold twinFactor
  split_ifs with h
  · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  · norm_num

private lemma summable_log_twinFactor_local : Summable (fun p : ℕ => Real.log (twinFactor p)) := by
  have hbase : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun k : ℕ => (2 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) := by
    have h2 := (summable_nat_add_iff 2).mpr hbase
    exact (h2.mul_left 2).congr (fun k => by ring)
  have hdom : Summable (fun p : ℕ => if p < 3 then (0 : ℝ) else (2 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    rw [← summable_nat_add_iff 3]
    refine hshift.congr fun k => ?_
    have hk : ¬ (k + 3 < 3) := by omega
    rw [ite_eq_right hk]; congr 1; push_cast; ring
  have hnorm : Summable (fun p : ℕ => ‖Real.log (twinFactor p)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hdom
    unfold twinFactor
    by_cases h : Nat.Prime p ∧ 2 < p
    · rw [ite_eq_left h, ite_eq_right (by omega : ¬ (p < 3))]
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      set x : ℝ := 1 / ((p : ℝ) - 1) ^ 2
      have hx0 : 0 < x := one_div_pos.mpr (sq_pos_of_pos (by linarith : 0 < (p : ℝ) - 1))
      have hx_le : x ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      have h1mx_pos : 0 < 1 - x := by linarith
      have hlog_neg : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1mx_pos.le (by linarith)
      have hlog_ge : -2 * x ≤ Real.log (1 - x) := by
        have h1 : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
          Real.log_le_sub_one_of_pos (one_div_pos.mpr h1mx_pos)
        rw [one_div, Real.log_inv] at h1
        have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
          rw [← one_div, show 1 / (1 - x) - 1 = x / (1 - x) by field_simp [h1mx_pos.ne']; ring]
          rw [div_le_iff₀ h1mx_pos]; nlinarith
        linarith
      rw [Real.norm_eq_abs, abs_of_nonpos hlog_neg]
      dsimp only [x] at hlog_ge ⊢
      linarith [show -2 * (1 / ((p : ℝ) - 1) ^ 2) = -(2 / ((p : ℝ) - 1) ^ 2) by ring]
    · rw [ite_eq_right h, Real.log_one, norm_zero]
      split_ifs <;> positivity
  exact hnorm.of_norm

/-- The twin prime constant satisfies `twinConst ≥ 1 / 2`. -/
lemma twinConst_ge_half : (1 / 2 : ℝ) ≤ twinConst := by
  have hfin : ∀ P : ℕ, 4 ≤ P → (1 / 2 : ℝ) ≤ ∏ p ∈ Finset.range (P + 1), twinFactor p := by
    intro P hP
    have h3 : (3 : ℕ) ∈ Finset.range (P + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase _ _ h3]
    have ht3 : twinFactor 3 = 3 / 4 := by
      unfold twinFactor
      rw [ite_eq_left ⟨Nat.prime_three, by norm_num⟩]
      norm_num
    rw [ht3]
    let g : ℕ → ℝ := fun p => if Nat.Prime p ∧ 3 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
    have hfac : ∀ p ∈ (Finset.range (P + 1)).erase 3, twinFactor p = 1 - g p := by
      intro p hp
      have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
      unfold twinFactor g
      by_cases h : Nat.Prime p ∧ 2 < p
      · have h3lt : 3 < p := by omega
        rw [ite_eq_left h, ite_eq_left ⟨h.1, h3lt⟩]
      · have hnot : ¬ (Nat.Prime p ∧ 3 < p) := fun ⟨h1, h2⟩ => h ⟨h1, by omega⟩
        rw [ite_eq_right h, ite_eq_right hnot, sub_zero]
    rw [Finset.prod_congr rfl hfac]
    have hg0 : ∀ p ∈ (Finset.range (P + 1)).erase 3, 0 ≤ g p := fun p _ => by
      dsimp only [g]; split_ifs <;> positivity
    have hg1 : ∀ p ∈ (Finset.range (P + 1)).erase 3, g p ≤ 1 := fun p _ => by
      dsimp only [g]
      split_ifs with h
      · have hp4 : (3 : ℝ) ≤ (p : ℝ) - 1 := by
          have : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
          linarith
        rw [div_le_one (by positivity)]; nlinarith
      · norm_num
    have hprod_ge := prod_one_sub_ge_one_sub_sum _ g hg0 hg1
    have hsum_le : ∑ p ∈ (Finset.range (P + 1)).erase 3, g p ≤ 1 / 3 := by
      let S := ((Finset.range (P + 1)).erase 3).filter (fun p => Nat.Prime p ∧ 3 < p)
      have h1 : ∑ p ∈ (Finset.range (P + 1)).erase 3, g p =
          ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by
        dsimp only [S, g]
        rw [Finset.sum_filter]
      rw [h1]
      have hinj : Set.InjOn (fun p : ℕ => p - 1) (S : Set ℕ) := by
        intro p1 hp1 p2 hp2 heq
        have h1' : 3 < p1 := (Finset.mem_filter.mp hp1).2.2
        have h2' : 3 < p2 := (Finset.mem_filter.mp hp2).2.2
        dsimp only at heq
        omega
      have himg : S.image (fun p : ℕ => p - 1) ⊆ Finset.Icc 4 P := by
        intro k hk
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
        have hp_r : p < P + 1 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2
        have hp_gt : 3 < p := (Finset.mem_filter.mp hp).2.2
        have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
        have hp_ge5 : 5 ≤ p := by
          by_contra hlt; push Not at hlt
          have : p = 4 := by omega
          rw [this] at hp_prime; exact absurd hp_prime (by decide)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h2 : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 =
          ∑ k ∈ S.image (fun p : ℕ => p - 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun p hp => ?_
        have h1' : 1 ≤ p := by have := (Finset.mem_filter.mp hp).2.2; omega
        have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub h1'
        rw [hsub]
      rw [h2]
      exact (Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)).trans
        (sum_inv_sq_from_four P)
    nlinarith
  have hhas : HasProd twinFactor twinConst := by
    have h := summable_log_twinFactor_local.hasSum.rexp
    have h' : HasProd twinFactor (Real.exp (∑' p : ℕ, Real.log (twinFactor p))) :=
      h.congr_fun fun p => (Real.exp_log (twinFactor_pos_local p)).symm
    rwa [← h'.tprod_eq] at h'
  have htend : Tendsto (fun P : ℕ => ∏ p ∈ Finset.range (P + 1), twinFactor p) atTop (nhds twinConst) := by
    have h1 := hhas.tendsto_prod_nat
    exact h1.comp (tendsto_add_atTop_nat 1)
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨4, hfin⟩)

/-- The singular series satisfies `1 ≤ singularSeriesS n` for every `n : ℕ`. -/
lemma singularSeriesS_ge_one (n : ℕ) : (1 : ℝ) ≤ singularSeriesS n := by
  unfold singularSeriesS
  have h1 : (1 : ℝ) ≤ 2 * twinConst := by linarith [twinConst_ge_half]
  have h2 : (1 : ℝ) ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have hstep : ∀ s : Finset ℕ, (∀ p ∈ s, 2 < p) →
        (1 : ℝ) ≤ ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha]
        have ha2 : (2 : ℝ) < (a : ℝ) := by exact_mod_cast hs a (Finset.mem_insert_self a s)
        have h1a : (1 : ℝ) ≤ ((a : ℝ) - 1) / ((a : ℝ) - 2) := by
          rw [one_le_div (by linarith)]; linarith
        have h1s : (1 : ℝ) ≤ ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
          ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
        nlinarith
    exact hstep _ fun p hp => (Finset.mem_filter.mp hp).2
  nlinarith

/-! ### Part 4: Reduction from arbitrary interval `(lo, hi, lc, rc)` to `smoothBox` -/

/-- Weighted Goldbach count on an arbitrary interval `(lo, hi, lc, rc)`. -/
def intervalGoldbachR (n : ℕ) (lo hi : ℝ) (lc rc : Bool) : ℝ :=
  ∑ t ∈ Finset.range (n + 1),
    if ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
        (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
    then primeWeight t * primeWeight (n - t) else 0

/-- Weighted Goldbach count on `[0, u]`. -/
def prefixGoldbachR (n : ℕ) (u : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (n + 1),
    if (t : ℝ) ≤ u then primeWeight t * primeWeight (n - t) else 0

private lemma primeWeight_nonneg_local (k : ℕ) : 0 ≤ primeWeight k := by
  unfold primeWeight
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · exact le_rfl

private lemma primeWeight_le_log_local {k n : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) :
    primeWeight k ≤ Real.log (n : ℝ) := by
  unfold primeWeight
  split_ifs with hp
  · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hk)
  · exact Real.log_nonneg (by exact_mod_cast hn)

private lemma intervalGoldbachR_sub_prefixes (n : ℕ) (hn : 1 ≤ n) (lo hi : ℝ)
    (hlohi : lo ≤ hi) (lc rc : Bool) :
    |intervalGoldbachR n lo hi lc rc - (prefixGoldbachR n hi - prefixGoldbachR n lo)| ≤
      2 * (Real.log (n : ℝ)) ^ 2 := by
  unfold intervalGoldbachR prefixGoldbachR
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  let P (t : ℕ) : Prop :=
    (if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
    (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)
  let diff (t : ℕ) : ℝ :=
    (if P t then primeWeight t * primeWeight (n - t) else 0) -
    ((if (t : ℝ) ≤ hi then primeWeight t * primeWeight (n - t) else 0) -
     (if (t : ℝ) ≤ lo then primeWeight t * primeWeight (n - t) else 0))
  have hzero : ∀ t ∈ Finset.range (n + 1), (t : ℝ) ≠ lo → (t : ℝ) ≠ hi → diff t = 0 := by
    intro t _ hne1 hne2
    dsimp only [diff, P]
    by_cases h1 : (t : ℝ) ≤ lo
    · have hlt1 : (t : ℝ) < lo := lt_of_le_of_ne h1 hne1
      have h2 : (t : ℝ) ≤ hi := h1.trans hlohi
      have hnotP : ¬ ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
          (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) := by
        rintro ⟨ha, _⟩; cases lc <;> simp at ha <;> linarith
      rw [ite_eq_right hnotP, ite_eq_left h2, ite_eq_left h1]; ring
    · push Not at h1
      by_cases h2 : (t : ℝ) ≤ hi
      · have hlt2 : (t : ℝ) < hi := lt_of_le_of_ne h2 hne2
        have hP : (if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi) := by
          constructor
          · cases lc <;> simp <;> linarith
          · cases rc <;> simp <;> linarith
        rw [ite_eq_left hP, ite_eq_left h2, ite_eq_right (not_le.mpr h1)]; ring
      · push Not at h2
        have hnotP : ¬ ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) := by
          rintro ⟨_, hb⟩; cases rc <;> simp at hb <;> linarith
        rw [ite_eq_right hnotP, ite_eq_right (not_le.mpr h2), ite_eq_right (not_le.mpr h1)]; ring
  have hbd_pt : ∀ t ∈ Finset.range (n + 1), |diff t| ≤ (Real.log (n : ℝ)) ^ 2 := by
    intro t ht
    have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hw : 0 ≤ primeWeight t * primeWeight (n - t) :=
      mul_nonneg (primeWeight_nonneg_local t) (primeWeight_nonneg_local (n - t))
    have hw_le : primeWeight t * primeWeight (n - t) ≤ (Real.log (n : ℝ)) ^ 2 := by
      rw [sq]
      exact mul_le_mul (primeWeight_le_log_local htn hn)
        (primeWeight_le_log_local (Nat.sub_le n t) hn) (primeWeight_nonneg_local _)
        (Real.log_nonneg (by exact_mod_cast hn))
    dsimp only [diff]
    have hP_imp : P t → (t : ℝ) ≤ hi := fun h => by
      have hb := h.2; cases rc <;> simp at hb <;> linarith
    by_cases hA : P t
    · have hB : (t : ℝ) ≤ hi := hP_imp hA
      rw [ite_eq_left hA, ite_eq_left hB]
      by_cases hC : (t : ℝ) ≤ lo
      · rw [ite_eq_left hC]; rw [abs_le]; constructor <;> linarith
      · rw [ite_eq_right hC]; rw [abs_le]; constructor <;> linarith
    · rw [ite_eq_right hA]
      by_cases hB : (t : ℝ) ≤ hi
      · rw [ite_eq_left hB]
        by_cases hC : (t : ℝ) ≤ lo
        · rw [ite_eq_left hC]; rw [abs_le]; constructor <;> linarith
        · rw [ite_eq_right hC]; rw [abs_le]; constructor <;> linarith
      · have hC : ¬ (t : ℝ) ≤ lo := fun h => hB (h.trans hlohi)
        rw [ite_eq_right hB, ite_eq_right hC]; simp; positivity
  have hsub_supp : (Finset.range (n + 1)).filter (fun t => diff t ≠ 0) ⊆
      ({Nat.floor lo, Nat.floor hi} : Finset ℕ) := by
    intro t ht
    have hmem := Finset.mem_filter.mp ht
    have hnot : ¬ ((t : ℝ) ≠ lo ∧ (t : ℝ) ≠ hi) := fun ⟨h1, h2⟩ => hmem.2 (hzero t hmem.1 h1 h2)
    rw [not_and_or, not_ne_iff, not_ne_iff] at hnot
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hnot with rfl | rfl
    · left; exact (Nat.floor_natCast t).symm
    · right; exact (Nat.floor_natCast t).symm
  calc |∑ t ∈ Finset.range (n + 1), diff t|
      ≤ ∑ t ∈ Finset.range (n + 1), |diff t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ (Finset.range (n + 1)).filter (fun t => diff t ≠ 0), |diff t| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs with h
        · rfl
        · push Not at h; rw [h, abs_zero]
    _ ≤ ∑ _t ∈ (Finset.range (n + 1)).filter (fun t => diff t ≠ 0), (Real.log (n : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun t ht => hbd_pt t (Finset.mem_filter.mp ht).1
    _ = (((Finset.range (n + 1)).filter (fun t => diff t ≠ 0)).card : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (Real.log (n : ℝ)) ^ 2 := by
        have hcard : ((Finset.range (n + 1)).filter (fun t => diff t ≠ 0)).card ≤ 2 :=
          (Finset.card_le_card hsub_supp).trans Finset.card_le_two
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

private lemma log_sq_le_eighth_ϑn {N ϑ : ℝ} (hN : 3000 ≤ N) (hϑ0 : N ^ (-1 / 10 : ℝ) ≤ ϑ)
    {n : ℕ} (hn_lo : N ≤ (n : ℝ)) :
    2 * (Real.log (n : ℝ)) ^ 2 ≤ (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n := by
  have hN0 : 0 < N := by linarith
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hϑ0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hr_ge1 : (1 : ℝ) ≤ (n : ℝ) / 3000 := (one_le_div (by norm_num)).mpr (by linarith)
  have hlog3000 : Real.log 3000 ≤ 9 := by
    have h1 : (3000 : ℝ) ≤ Real.exp 9 := by
      have he1 : (2.7182818 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (3000 : ℝ) ≤ (2.7182818 : ℝ) ^ 9 := by norm_num
      have hpow2 : (2.7182818 : ℝ) ^ 9 ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) he1 9
      linarith
    have := Real.log_le_log (by norm_num) h1
    rwa [Real.log_exp] at this
  have hlog_rat : Real.log ((n : ℝ) / 3000) ≤ 4 * (((n : ℝ) / 3000) ^ (1 / 4 : ℝ) - 1) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (n : ℝ) / 3000) (1 / 4 : ℝ))
    rw [Real.log_rpow (by linarith)] at h1
    linarith
  have hlog_bd : Real.log (n : ℝ) ≤ 9 * ((n : ℝ) / 3000) ^ (1 / 4 : ℝ) := by
    have hsplit : Real.log (n : ℝ) = Real.log 3000 + Real.log ((n : ℝ) / 3000) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    have hrp1 : (1 : ℝ) ≤ ((n : ℝ) / 3000) ^ (1 / 4 : ℝ) := Real.one_le_rpow hr_ge1 (by norm_num)
    linarith
  have hsq_bd : 2 * (Real.log (n : ℝ)) ^ 2 ≤ 162 * ((n : ℝ) / 3000) ^ (1 / 2 : ℝ) := by
    have hnn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have h1 := pow_le_pow_left₀ hnn hlog_bd 2
    have hrp2 : (((n : ℝ) / 3000) ^ (1 / 4 : ℝ)) ^ 2 = ((n : ℝ) / 3000) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h2 : (9 * ((n : ℝ) / 3000) ^ (1 / 4 : ℝ)) ^ 2 = 81 * ((n : ℝ) / 3000) ^ (1 / 2 : ℝ) := by
      rw [mul_pow, hrp2]; norm_num
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / 3000) (1 / 2 : ℝ)]
  have h3000_910 : (1300 : ℝ) ≤ (3000 : ℝ) ^ (9 / 10 : ℝ) := by
    have h1 : (1300 : ℝ) ^ (10 : ℕ) ≤ (3000 : ℝ) ^ (9 : ℕ) := by norm_num
    have h2 : ((1300 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) ≤ ((3000 : ℝ) ^ (9 : ℕ)) ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    rw [← Real.rpow_natCast (1300 : ℝ) 10, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (3000 : ℝ) 9, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have hn910 : (n : ℝ) ^ (9 / 10 : ℝ) ≤ ϑ * (n : ℝ) := by
    have hNle : (n : ℝ) ^ (-1 / 10 : ℝ) ≤ N ^ (-1 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hN0 hn_lo (by norm_num)
    have h1' : (n : ℝ) ^ (9 / 10 : ℝ) = (n : ℝ) ^ (-1 / 10 : ℝ) * (n : ℝ) := by
      rw [← Real.rpow_add_one hn_pos.ne']; norm_num
    rw [h1']
    exact mul_le_mul_of_nonneg_right (hNle.trans hϑ0) hn_pos.le
  have hsplit_n : (n : ℝ) ^ (9 / 10 : ℝ) = (3000 : ℝ) ^ (9 / 10 : ℝ) * ((n : ℝ) / 3000) ^ (9 / 10 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; ring
  have hrp_mono : ((n : ℝ) / 3000) ^ (1 / 2 : ℝ) ≤ ((n : ℝ) / 3000) ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hr_ge1 (by norm_num)
  have hϑn_ge : 1300 * ((n : ℝ) / 3000) ^ (1 / 2 : ℝ) ≤ ϑ * (n : ℝ) := by
    calc 1300 * ((n : ℝ) / 3000) ^ (1 / 2 : ℝ)
        ≤ (3000 : ℝ) ^ (9 / 10 : ℝ) * ((n : ℝ) / 3000) ^ (9 / 10 : ℝ) :=
          mul_le_mul h3000_910 hrp_mono (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = (n : ℝ) ^ (9 / 10 : ℝ) := hsplit_n.symm
      _ ≤ ϑ * (n : ℝ) := hn910
  have hS_ge1 : 1 ≤ singularSeriesS n := singularSeriesS_ge_one n
  have hprod : (1 / 8 : ℝ) * (1300 * ((n : ℝ) / 3000) ^ (1 / 2 : ℝ)) ≤
      (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n := by
    have h1 : (1 / 8 : ℝ) * (1300 * ((n : ℝ) / 3000) ^ (1 / 2 : ℝ)) ≤ (1 / 8 : ℝ) * (ϑ * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hϑn_ge (by norm_num)
    have h2 : (1 / 8 : ℝ) * (ϑ * (n : ℝ)) ≤ (1 / 8 : ℝ) * (ϑ * (n : ℝ)) * singularSeriesS n :=
      le_mul_of_one_le_right (by positivity) hS_ge1
    linarith
  have hrp_nn : 0 ≤ ((n : ℝ) / 3000) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  linarith

private lemma prefix_neg_to_smoothBox {N ϑ σ R u : ℝ} {n : ℕ}
    (hϑ_pos : 0 < ϑ) (hσ_pos : 0 < σ) (hR_ge1 : 1 ≤ R)
    (hun : u ≤ (n : ℝ)) (hn_hi : (n : ℝ) ≤ 2 * N)
    (hRσ_eq : R * σ = ϑ * N / 64)
    (hexpR : Real.exp (-(R ^ 2) / 2) = ϑ / 64)
    (hR_upper : goldbachR n ≤ 2 * (n : ℝ) * singularSeriesS n)
    (h2Rσ : 2 * (R * σ) ≤ (1 / 32 : ℝ) * ϑ * (n : ℝ))
    (hS_pos : 0 < singularSeriesS n) (hϑnS_pos : 0 < ϑ * (n : ℝ) * singularSeriesS n)
    (hudev : (3 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n < u * singularSeriesS n - prefixGoldbachR n u) :
    ∃ a b sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      -(R * σ) ≤ a ∧ a ≤ b ∧ b ≤ (n : ℝ) + R * σ ∧ b - a ≤ 3 * N ∧
      (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n <
        sgn * ((∑ t ∈ Finset.range (n + 1),
          smoothBox σ a b (t : ℝ) * (primeWeight t * primeWeight (n - t))) -
          (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v) * singularSeriesS n) := by
  have hpre_nn : 0 ≤ prefixGoldbachR n u := by
    unfold prefixGoldbachR
    refine Finset.sum_nonneg fun t _ => ?_
    split_ifs
    · exact mul_nonneg (primeWeight_nonneg_local _) (primeWeight_nonneg_local _)
    · exact le_rfl
  have hu_gt : 2 * (R * σ) < u := by
    by_contra hle; push Not at hle
    have h1 : u * singularSeriesS n ≤ (1 / 32 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n :=
      mul_le_mul_of_nonneg_right (hle.trans h2Rσ) hS_pos.le
    linarith only [hudev, hpre_nn, h1, hϑnS_pos]
  have hab : R * σ ≤ u - R * σ := by linarith
  have hRσ_nn : 0 ≤ R * σ := by positivity
  refine ⟨R * σ, u - R * σ, -1, Or.inr rfl, by linarith, hab, by linarith, by linarith, ?_⟩
  have hsum_le : ∑ t ∈ Finset.range (n + 1),
        smoothBox σ (R * σ) (u - R * σ) (t : ℝ) * (primeWeight t * primeWeight (n - t)) ≤
      prefixGoldbachR n u + (ϑ / 64) * goldbachR n := by
    unfold prefixGoldbachR goldbachR
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have hw : 0 ≤ primeWeight t * primeWeight (n - t) :=
      mul_nonneg (primeWeight_nonneg_local _) (primeWeight_nonneg_local _)
    split_ifs with ht
    · have hle1 := smoothBox_le_one hσ_pos hab (t : ℝ)
      nlinarith [mul_nonneg (by positivity : 0 ≤ ϑ / 64) hw]
    · push Not at ht
      have hout := smoothBox_le_outside_right hσ_pos hR_ge1 hab (t := (t : ℝ)) (by linarith)
      rw [hexpR] at hout
      nlinarith
  have hint_ge : (u - 2 * (R * σ)) * (1 - ϑ / 64) ≤
      ∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ (R * σ) (u - R * σ) v := by
    have h1 := integral_smoothBox_ge_inner (σ := σ) (R := R) (a := R * σ) (b := u - R * σ)
      (c := 0) (d := n) hσ_pos hR_ge1 hab (by linarith) (by linarith)
    rw [hexpR] at h1
    simpa [show u - R * σ - R * σ = u - 2 * (R * σ) by ring] using h1
  have hu_term : u - (3 / 64 : ℝ) * ϑ * (n : ℝ) ≤ (u - 2 * (R * σ)) * (1 - ϑ / 64) := by
    have hsub_le : u - 2 * (R * σ) ≤ (n : ℝ) := by linarith only [hun, hRσ_nn]
    have h1 : (u - 2 * (R * σ)) * (ϑ / 64) ≤ (n : ℝ) * (ϑ / 64) :=
      mul_le_mul_of_nonneg_right hsub_le (by positivity)
    nlinarith only [h1, h2Rσ]
  have hint_S : (u - (3 / 64 : ℝ) * ϑ * (n : ℝ)) * singularSeriesS n ≤
      (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ (R * σ) (u - R * σ) v) * singularSeriesS n :=
    mul_le_mul_of_nonneg_right (hu_term.trans hint_ge) hS_pos.le
  have htail_R : (ϑ / 64) * goldbachR n ≤ (1 / 32 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n := by
    have h1 := mul_le_mul_of_nonneg_left hR_upper (by positivity : 0 ≤ ϑ / 64)
    linarith only [h1]
  have hsub_ring : (u - (3 / 64 : ℝ) * ϑ * (n : ℝ)) * singularSeriesS n =
      u * singularSeriesS n - (3 / 64 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n := by ring
  rw [hsub_ring] at hint_S
  linarith only [hudev, hsum_le, hint_S, htail_R, hϑnS_pos]

/-- Main interval reduction: given `n ∈ [N, 2N]` with `goldbachR n ≤ 2 * n * singularSeriesS n`
and an interval `(lo, hi, lc, rc) ⊆ [0, n]` with `|R_I - (hi - lo) * S n| > ϑ * n * S n`,
there exist `a, b ∈ [-Rσ, n + Rσ]` with `a ≤ b` and `sgn ∈ {1, -1}` such that the
Gaussian-smoothed box discrepancy exceeds `(1 / 8) * ϑ * n * S n`. -/
theorem interval_reduction_to_smoothBox
    {N ϑ : ℝ} (hN : 3000 ≤ N) (hϑ0 : N ^ (-1 / 10 : ℝ) ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    {n : ℕ} (hn_lo : N ≤ (n : ℝ)) (hn_hi : (n : ℝ) ≤ 2 * N)
    (hR_upper : goldbachR n ≤ 2 * (n : ℝ) * singularSeriesS n)
    (hbad : ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (n : ℝ) ∧
      |intervalGoldbachR n lo hi lc rc - (hi - lo) * singularSeriesS n| >
        ϑ * (n : ℝ) * singularSeriesS n) :
    let R := Real.sqrt (2 * Real.log (64 / ϑ))
    let σ := ϑ * N / (64 * R)
    ∃ (a b sgn : ℝ), (sgn = 1 ∨ sgn = -1) ∧
      -(R * σ) ≤ a ∧ a ≤ b ∧ b ≤ (n : ℝ) + R * σ ∧ b - a ≤ 3 * N ∧
      (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n <
        sgn * ((∑ t ∈ Finset.range (n + 1),
          smoothBox σ a b (t : ℝ) * (primeWeight t * primeWeight (n - t))) -
          (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v) * singularSeriesS n) := by
  intro R σ
  have hN0 : 0 < N := by linarith
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hϑ0
  have h64_ge : (64 : ℝ) ≤ 64 / ϑ := by
    rw [le_div_iff₀ hϑ_pos]; nlinarith
  have hlog64 : 4 ≤ Real.log (64 / ϑ) := by
    have he4 : Real.exp 4 ≤ 64 := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h0 : 0 < Real.exp 1 := Real.exp_pos 1
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h2lt : Real.exp 2 < 2.72 * 2.72 := by nlinarith
      have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 2]
    have := Real.log_le_log (Real.exp_pos 4) (he4.trans h64_ge)
    rwa [Real.log_exp] at this
  have hR_ge2 : 2 ≤ R := by
    dsimp only [R]
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * Real.log (64 / ϑ)) := Real.sqrt_le_sqrt (by linarith)
  have hR_ge1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  have hRσ_eq : R * σ = ϑ * N / 64 := by
    dsimp only [σ]; field_simp [hR_pos.ne']
  have hRσ_pos : 0 < R * σ := by positivity
  have hexpR : Real.exp (-(R ^ 2) / 2) = ϑ / 64 := by
    have hRsq : R ^ 2 = 2 * Real.log (64 / ϑ) := Real.sq_sqrt (by linarith)
    rw [hRsq]
    have harg : -(2 * Real.log (64 / ϑ)) / 2 = Real.log (ϑ / 64) := by
      rw [show -(2 * Real.log (64 / ϑ)) / 2 = -Real.log (64 / ϑ) by ring, ← Real.log_inv, inv_div]
    rw [harg, Real.exp_log (by positivity)]
  have hS_ge1 : 1 ≤ singularSeriesS n := singularSeriesS_ge_one n
  have hS_pos : 0 < singularSeriesS n := by linarith
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hϑnS_pos : 0 < ϑ * (n : ℝ) * singularSeriesS n := by positivity
  have hlog_err := log_sq_le_eighth_ϑn hN hϑ0 hn_lo
  obtain ⟨lo, hi, lc, rc, hlo, hlohi, hhi, hdev⟩ := hbad
  have hdiff := intervalGoldbachR_sub_prefixes n hn1 lo hi hlohi lc rc
  have htri : |intervalGoldbachR n lo hi lc rc - (hi - lo) * singularSeriesS n| ≤
      |intervalGoldbachR n lo hi lc rc - (prefixGoldbachR n hi - prefixGoldbachR n lo)| +
      |prefixGoldbachR n hi - hi * singularSeriesS n| +
      |prefixGoldbachR n lo - lo * singularSeriesS n| := by
    have heq : intervalGoldbachR n lo hi lc rc - (hi - lo) * singularSeriesS n =
        (intervalGoldbachR n lo hi lc rc - (prefixGoldbachR n hi - prefixGoldbachR n lo)) +
        ((prefixGoldbachR n hi - hi * singularSeriesS n) -
         (prefixGoldbachR n lo - lo * singularSeriesS n)) := by ring
    rw [heq]
    have h1 := abs_add_le
      (intervalGoldbachR n lo hi lc rc - (prefixGoldbachR n hi - prefixGoldbachR n lo))
      ((prefixGoldbachR n hi - hi * singularSeriesS n) - (prefixGoldbachR n lo - lo * singularSeriesS n))
    have h2 := abs_sub (prefixGoldbachR n hi - hi * singularSeriesS n)
      (prefixGoldbachR n lo - lo * singularSeriesS n)
    linarith
  have hpref_ex : ∃ u : ℝ, 0 ≤ u ∧ u ≤ (n : ℝ) ∧
      (3 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n < |prefixGoldbachR n u - u * singularSeriesS n| := by
    by_contra hno
    push Not at hno
    have h1 := hno hi (le_trans hlo hlohi) hhi
    have h2 := hno lo hlo (le_trans hlohi hhi)
    linarith only [hdev, htri, hdiff, hlog_err, h1, h2, hϑnS_pos]
  obtain ⟨u, hu0, hun, hudev⟩ := hpref_ex
  have h2Rσ : 2 * (R * σ) ≤ (1 / 32 : ℝ) * ϑ * (n : ℝ) := by
    rw [hRσ_eq]; nlinarith
  by_cases hpos : 0 ≤ prefixGoldbachR n u - u * singularSeriesS n
  · rw [abs_of_nonneg hpos] at hudev
    have hab_up : -(R * σ) ≤ u + R * σ := by linarith
    refine ⟨-(R * σ), u + R * σ, 1, Or.inl rfl, le_rfl, hab_up, by linarith, ?_, ?_⟩
    · have : R * σ ≤ N / 64 := by rw [hRσ_eq]; nlinarith
      linarith
    · rw [one_mul]
      have hsum_ge : (1 - ϑ / 64) * prefixGoldbachR n u ≤
          ∑ t ∈ Finset.range (n + 1),
            smoothBox σ (-(R * σ)) (u + R * σ) (t : ℝ) * (primeWeight t * primeWeight (n - t)) := by
        unfold prefixGoldbachR
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ => ?_
        have hw : 0 ≤ primeWeight t * primeWeight (n - t) :=
          mul_nonneg (primeWeight_nonneg_local _) (primeWeight_nonneg_local _)
        split_ifs with ht
        · have hge := smoothBox_ge_on_inner (σ := σ) (R := R) (a := 0) (b := u)
            hσ_pos hR_ge1 (Nat.cast_nonneg t) ht
          rw [zero_sub, hexpR] at hge
          exact mul_le_mul_of_nonneg_right hge hw
        · rw [mul_zero]
          exact mul_nonneg (smoothBox_nonneg hσ_pos hab_up _) hw
      have hint_le : ∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ (-(R * σ)) (u + R * σ) v ≤ u + 2 * (R * σ) := by
        have h1 := integral_smoothBox_le_len hσ_pos (a := -(R * σ)) (b := u + R * σ)
          (c := 0) (d := n) hab_up (Nat.cast_nonneg n)
        linarith
      have hR_le_2 : prefixGoldbachR n u ≤ 2 * (n : ℝ) * singularSeriesS n := by
        have hleR : prefixGoldbachR n u ≤ goldbachR n := by
          unfold prefixGoldbachR goldbachR
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (primeWeight_nonneg_local _) (primeWeight_nonneg_local _)
        exact hleR.trans hR_upper
      have hterm1 : (ϑ / 64) * prefixGoldbachR n u ≤ (1 / 32 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n := by
        have := mul_le_mul_of_nonneg_left hR_le_2 (by positivity : 0 ≤ ϑ / 64)
        linarith
      have hterm2 : 2 * (R * σ) * singularSeriesS n ≤ (1 / 32 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n :=
        mul_le_mul_of_nonneg_right h2Rσ hS_pos.le
      have hterm3 : (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ (-(R * σ)) (u + R * σ) v) * singularSeriesS n ≤
          (u + 2 * (R * σ)) * singularSeriesS n :=
        mul_le_mul_of_nonneg_right hint_le hS_pos.le
      linarith only [hudev, hsum_ge, hterm1, hterm2, hterm3, hϑnS_pos]
  · push Not at hpos
    rw [abs_of_neg hpos] at hudev
    have hudev' : (3 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n <
        u * singularSeriesS n - prefixGoldbachR n u := by linarith only [hudev]
    exact prefix_neg_to_smoothBox hϑ_pos hσ_pos hR_ge1 hun hn_hi hRσ_eq hexpR
      hR_upper h2Rσ hS_pos hϑnS_pos hudev'
end

end KcFirstPrimePlace
