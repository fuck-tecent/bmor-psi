import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceCauchyDifference
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtGammaProfile
import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceHalfPowerKernel

open Complex Filter MeasureTheory Set GoldbachDensityCircle
open scoped Topology

noncomputable section

private def halfCoefficient : ℝ := 2 * Real.sqrt Real.pi

private def halfMeasure : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

local instance : SFinite halfMeasure := by
  unfold halfMeasure
  infer_instance

private def halfKernel (r v : ℝ) : ℝ := (1 - Real.exp (-r * v)) * v ^ (-3 / 2 : ℝ)

private def damped {α : Type*} (r : α → ℝ) (g : α → ℂ) (s : ℝ) (a : α) : ℂ :=
  g a * (Real.exp (-(s * r a)) : ℂ)

private def differenced (S : ℝ → ℂ) (v : ℝ) : ℂ :=
  ((v ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * (S 1 - S (1 + v))

private theorem halfKernel_integral {r : ℝ} (hr : 0 ≤ r) :
    Integrable (halfKernel r) halfMeasure ∧
      (∫ v, halfKernel r v ∂halfMeasure) = halfCoefficient * Real.sqrt r :=
  Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceHalfPowerKernel r hr

private theorem halfKernel_nonneg {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ halfKernel r v := by
  refine mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)) (Real.rpow_nonneg hv _)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hv

/-- A square-root weight is the integral of differences of exponential dampings. -/
private theorem halfTransform {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (r : α → ℝ) (g : α → ℂ) (hrm : Measurable r) (hgm : Measurable g)
    (hr : ∀ᵐ a ∂μ, 0 ≤ r a) (hbase : ∀ s : ℝ, 1 ≤ s → Integrable (damped r g s) μ)
    (hweight : Integrable (fun a => damped r g 1 a * (Real.sqrt (r a) : ℂ)) μ) :
    let S := fun s => ∫ a, damped r g s a ∂μ
    Integrable (differenced S) halfMeasure ∧
      (∫ v, differenced S v ∂halfMeasure) =
        (halfCoefficient : ℂ) * ∫ a, damped r g 1 a * (Real.sqrt (r a) : ℂ) ∂μ := by
  intro S
  let F (a : α) (v : ℝ) := damped r g 1 a * (halfKernel (r a) v : ℂ)
  have hν : ∀ᵐ v : ℝ ∂halfMeasure, 0 < v := by
    exact ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  have hm : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F damped halfKernel
    fun_prop
  have hnorm (a : α) (ha : 0 ≤ r a) :
      (∫ v, ‖F a v‖ ∂halfMeasure) = halfCoefficient *
        ‖damped r g 1 a * (Real.sqrt (r a) : ℂ)‖ := by
    have he : (fun v => ‖F a v‖) =ᵐ[halfMeasure]
        (fun v => ‖damped r g 1 a‖ * halfKernel (r a) v) := by
      filter_upwards [hν] with v hv
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (halfKernel_nonneg ha hv.le)]
    rw [integral_congr_ae he, integral_const_mul, (halfKernel_integral ha).2,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  have hFp : Integrable (Function.uncurry F) (μ.prod halfMeasure) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hr] with a ha
      exact (halfKernel_integral ha).1.ofReal.const_mul (damped r g 1 a)
    · refine (hweight.norm.const_mul halfCoefficient).congr ?_
      exact hr.mono fun a ha => (hnorm a ha).symm
  have hslice : (fun v => ∫ a, F a v ∂μ) =ᵐ[halfMeasure] differenced S := by
    filter_upwards [hν] with v hv
    have hF : (fun a => F a v) = fun a => ((v ^ (-3/2 : ℝ) : ℝ) : ℂ) *
        (damped r g 1 a - damped r g (1 + v) a) := by
      funext a
      have hE : Real.exp (-(1 * r a)) * Real.exp (-r a * v) = Real.exp (-((1 + v) * r a)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      simp only [F, damped, halfKernel, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      have hce : (↑(Real.exp (-(1 * r a))) : ℂ) * ↑(Real.exp (-r a * v)) =
          ↑(Real.exp (-((1 + v) * r a))) := by exact_mod_cast hE
      rw [← hce]
      ring
    rw [hF, integral_const_mul, integral_sub (hbase 1 le_rfl) (hbase (1 + v) (by linarith))]
    rfl
  have hcol : (fun a => ∫ v, F a v ∂halfMeasure) =ᵐ[μ]
      (fun a => (halfCoefficient : ℂ) * (damped r g 1 a * (Real.sqrt (r a) : ℂ))) := by
    filter_upwards [hr] with a ha
    simp only [F, integral_const_mul]
    rw [integral_complex_ofReal, (halfKernel_integral ha).2, Complex.ofReal_mul]
    ring
  refine ⟨hFp.integral_prod_right.congr hslice, ?_⟩
  rw [← integral_congr_ae hslice, ← integral_integral_swap hFp, integral_congr_ae hcol,
    integral_const_mul]

private def phase (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * I)

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private def series (Y t : ℝ) : ℂ :=
  ∑' n : ℕ, mangoldtWeight Y n * phase (t * (n : ℝ))

private def mass (Y : ℝ) : ℝ := ∑' n : ℕ, ‖mangoldtWeight Y n‖

private theorem weight_norm (Y : ℝ) (n : ℕ) :
    ‖mangoldtWeight Y n‖ = ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / Y) := by
  rw [mangoldtWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_nonneg _)

private theorem weight_mono {Y Z : ℝ} (hY : 0 < Y) (hYZ : Y ≤ Z) (n : ℕ) :
    ‖mangoldtWeight Y n‖ ≤ ‖mangoldtWeight Z n‖ := by
  have hZ := hY.trans_le hYZ
  rw [weight_norm, weight_norm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ArithmeticFunction.vonMangoldt_nonneg
  simp only [neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) hY hYZ

private theorem weight_summable {Y : ℝ} (hY : 0 < Y) :
    Summable (fun n => ‖mangoldtWeight Y n‖) :=
  (mangoldtWeight_summable (le_max_right Y 1)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (weight_mono hY (le_max_left _ _))

private theorem series_bound {Y : ℝ} (hY : 0 < Y) (t : ℝ) : ‖series Y t‖ ≤ mass Y := by
  unfold series mass
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · simp_rw [norm_mul, phase_norm, mul_one]
    exact weight_summable hY
  · simp only [norm_mul, phase_norm, mul_one]

private theorem series_as_fourier (Y t : ℝ) :
    series Y t = positiveFrequencySeries (mangoldtWeight Y) (↑t : AddCircle (1 : ℝ)) := by
  unfold series positiveFrequencySeries
  apply tsum_congr
  intro n
  congr 1
  rw [fourier_coe_apply]
  simp [phase]
  congr 1
  ring

private def coefficient (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)

private def denominator (Y b : ℝ) : ℂ := ((Y⁻¹ : ℝ) : ℂ) - ((2 * Real.pi * b : ℝ) : ℂ) * I

private def profile (Y : ℝ) (q : ℕ) (b : ℝ) : ℂ := coefficient q / denominator Y b

private theorem profile_eq (Y : ℝ) (q : ℕ) (b : ℝ) :
    profile Y q b = GoldbachDensity.majorProfile Y q b := by
  simp only [profile, coefficient, denominator, GoldbachDensity.majorProfile, Complex.ofReal_mul,
    Complex.ofReal_ofNat]

private theorem coefficient_bound {q : ℕ} (hq : 0 < q) : ‖coefficient q‖ ≤ 1 := by
  have hμ : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [coefficient, norm_div, Complex.norm_natCast, div_le_one (by positivity)]
  exact hμ.trans hφ

private theorem denominator_re (Y b : ℝ) : (denominator Y b).re = Y⁻¹ := by
  simp [denominator, Complex.mul_re, Complex.mul_im]

private theorem denominator_bound (Y b : ℝ) : Y⁻¹ ≤ ‖denominator Y b‖ := by
  rw [← denominator_re Y b]
  exact Complex.re_le_norm _

private theorem profile_bound {Y : ℝ} (hY : 0 < Y) {q : ℕ} (hq : 0 < q) (b : ℝ) :
    ‖profile Y q b‖ ≤ Y := by
  have hD := (inv_pos.mpr hY).trans_le (denominator_bound Y b)
  rw [profile, norm_div, div_le_iff₀ hD]
  calc
    _ ≤ 1 := coefficient_bound hq
    _ = Y * Y⁻¹ := (mul_inv_cancel₀ hY.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (denominator_bound Y b) hY.le

private def GRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

private theorem arcBound (h : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ) (q a : ℕ) (b : ℝ),
      256 ≤ Y → 0 < q → a.Coprime q → (q : ℝ) ≤ Real.sqrt Y →
      |b| ≤ (2 / Real.sqrt Y) / q →
      ‖series Y ((a : ℝ) / q + b) - profile Y q b‖ ≤ C * Y ^ (7/8 : ℝ) := by
  obtain ⟨C, hC, hArc⟩ := GoldbachDensity.rational_arc_error h (η := 1/8) (by norm_num)
  refine ⟨C, hC, fun Y q a b hy hq ha hqY hb => ?_⟩
  simpa only [series_as_fourier, profile_eq, arcCenter, add_comm ((a : ℝ) / q) b,
    show (3/4 + 1/8 : ℝ) = 7/8 by norm_num] using hArc Y (q,a) b hy hq ha hqY hb

private theorem mass_eq (Y : ℝ) : (mass Y : ℂ) = series Y 0 := by
  unfold series mass
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [weight_norm]
  simp only [zero_mul, phase, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rfl

private theorem mass_nonneg (Y : ℝ) : 0 ≤ mass Y := tsum_nonneg (fun _ => norm_nonneg _)

private theorem mass_linear (h : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ Y : ℝ, 0 < Y → mass Y ≤ D * max 256 Y := by
  obtain ⟨C, hC, hArc⟩ := arcBound h
  have H (Y : ℝ) (hY : 256 ≤ Y) : mass Y ≤ (C+1) * Y := by
    have hY1 : 1 ≤ Y := by linarith
    have hY0 : 0 < Y := by linarith
    have hs : (1:ℝ) ≤ Real.sqrt Y := by
      have := Real.sqrt_le_sqrt hY1
      simpa using this
    have hb : |(0 : ℝ)| ≤ (2 / Real.sqrt Y) / (1 : ℕ) := by positivity
    have hmain : profile Y 1 0 = (Y : ℂ) := by
      simp [profile, coefficient, denominator]
    have hA := hArc Y 1 0 0 hY (by decide) (by decide) (by simpa using hs) hb
    simp only [Nat.cast_zero, zero_div, add_zero, hmain] at hA
    have hp : Y ^ (7/8 : ℝ) ≤ Y := by
      simpa using (Real.rpow_le_rpow_of_exponent_le hY1 (show (7/8 : ℝ) ≤ 1 by norm_num))
    have hN := norm_add_le (series Y 0 - (Y : ℂ)) (Y : ℂ)
    rw [sub_add_cancel] at hN
    have hN₀ : ‖series Y 0‖ = mass Y := by
      rw [← mass_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mass_nonneg Y)]
    rw [hN₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY0] at hN
    calc
      _ ≤ C * Y ^ (7/8 : ℝ) + Y := hN.trans (add_le_add_left hA _)
      _ ≤ (C+1) * Y := by linarith [mul_le_mul_of_nonneg_left hp hC.le]
  refine ⟨C+1, by linarith, fun Y hY => ?_⟩
  by_cases hbig : 256 ≤ Y
  · simpa only [max_eq_right hbig] using H Y hbig
  · have hy' : Y ≤ 256 := le_of_not_ge hbig
    rw [max_eq_left hy']
    exact ((weight_summable hY).tsum_le_tsum (weight_mono hY hy')
      (mangoldtWeight_summable (by norm_num))).trans (H 256 le_rfl)


private def frequency (t : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * phase (t * (n : ℝ))

private theorem damped_discrete {X s : ℝ} (_hs : 0 < s) (t : ℝ) (n : ℕ) :
    damped (fun n : ℕ => (n : ℝ) / X) (frequency t) s n =
      mangoldtWeight (X / s) n * phase (t * (n : ℝ)) := by
  have harg : -(s * ((n : ℝ) / X)) = -(n : ℝ) / (X / s) := by
    rw [div_div_eq_mul_div]
    ring
  simp only [damped, frequency, mangoldtWeight, harg, Complex.ofReal_mul]
  ring

private theorem power_damping_bound {x : ℝ} (hx : 0 ≤ x) :
    x * Real.exp (-x) ≤ 2 * Real.exp (-x/2) ∧
      Real.sqrt x * Real.exp (-x) ≤ 2 * Real.exp (-x/2) := by
  have he : 1 + x ≤ 2 * Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
  have hs : Real.sqrt x ≤ 1 + x := by nlinarith [Real.sq_sqrt hx]
  have hE : Real.exp (x/2) * Real.exp (-x) = Real.exp (-x/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · calc
      _ ≤ (2 * Real.exp (x/2)) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc, hE]
  · calc
      _ ≤ (2 * Real.exp (x/2)) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (hs.trans he) (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc, hE]

private def rootSeries (X t : ℝ) : ℂ :=
  ∑' n : ℕ, (Real.sqrt ((n : ℝ) / X) * ArithmeticFunction.vonMangoldt n *
    Real.exp (-(n : ℝ) / X) : ℝ) * phase (t * (n : ℝ))

private theorem countIntegral {f : ℕ → ℂ} (hf : Integrable f Measure.count) :
    (∫ n, f n ∂Measure.count) = ∑' n, f n := by
  rw [integral_countable hf]
  simp

private theorem discreteTransform {X : ℝ} (hx : 0 < X) (t : ℝ) :
    Integrable (differenced (fun s => series (X/s) t)) halfMeasure ∧
      (∫ v, differenced (fun s => series (X/s) t) v ∂halfMeasure) =
        (halfCoefficient : ℂ) * rootSeries X t := by
  let r := fun n : ℕ => (n : ℝ)/X
  let g := frequency t
  have hr : ∀ᵐ n ∂(Measure.count : Measure ℕ), 0 ≤ r n :=
    ae_of_all _ (fun n => div_nonneg (Nat.cast_nonneg n) hx.le)
  have hb (s : ℝ) (hs : 0 < s) : Integrable (damped r g s) Measure.count := by
    apply integrable_count_iff.mpr
    simp_rw [r, g, damped_discrete hs, norm_mul, phase_norm, mul_one]
    exact weight_summable (div_pos hx hs)
  have hw : Integrable (fun n => damped r g 1 n * (Real.sqrt (r n) : ℂ)) Measure.count := by
    apply integrable_count_iff.mpr
    refine ((weight_summable (show 0 < 2*X by positivity)).mul_left (2 : ℝ)).of_nonneg_of_le
      (fun n => norm_nonneg _) ?_
    intro n
    simp only [r, g]
    rw [damped_discrete zero_lt_one, div_one, norm_mul, norm_mul, phase_norm,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      weight_norm, weight_norm]
    have h := (power_damping_bound (div_nonneg (Nat.cast_nonneg n) hx.le)).2
    have harg : -((n : ℝ)/X)/2 = -(n : ℝ)/(2*X) := by ring
    rw [harg] at h
    rw [mul_right_comm, mul_left_comm (2 : ℝ)]
    simpa only [mul_assoc, neg_div] using
      (mul_le_mul_of_nonneg_left h (ArithmeticFunction.vonMangoldt_nonneg (n := n)))
  have hmeas : Measurable r := Measurable.of_discrete
  have hgmeas : Measurable g := Measurable.of_discrete
  have h := halfTransform Measure.count r g hmeas hgmeas hr
    (fun s hs => hb s (zero_lt_one.trans_le hs)) hw
  let S (s : ℝ) := ∫ n, damped r g s n ∂Measure.count
  have hS (s : ℝ) (hs : 0 < s) : S s = series (X/s) t := by
    change (∫ n, damped r g s n ∂Measure.count) = _
    rw [countIntegral (hb s hs)]
    apply tsum_congr
    exact damped_discrete hs t
  change Integrable (differenced S) halfMeasure ∧ _ at h
  have hν : ∀ᵐ v : ℝ ∂halfMeasure, 0 < v :=
    ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  have hd : differenced S =ᵐ[halfMeasure] differenced (fun s => series (X/s) t) := by
    filter_upwards [hν] with v hv
    simp only [differenced, hS 1 zero_lt_one, hS (1+v) (by linarith : 0 < 1+v)]
  refine ⟨h.1.congr hd, ?_⟩
  rw [← integral_congr_ae hd, h.2, countIntegral hw]
  congr 1
  apply tsum_congr
  intro n
  simp only [r, g, damped_discrete zero_lt_one, div_one, mangoldtWeight,
    Complex.ofReal_mul]
  ring

private def laplaceDen (s B : ℝ) : ℂ := (s : ℂ) - ((2 * Real.pi * B : ℝ) : ℂ) * I

private theorem continuousTransform (B : ℝ) :
    Integrable (differenced (fun s => (laplaceDen s B)⁻¹)) halfMeasure ∧
      (∫ v, differenced (fun s => (laplaceDen s B)⁻¹) v ∂halfMeasure) =
      (halfCoefficient : ℂ) *
        (((Real.sqrt Real.pi/2 : ℝ) : ℂ) *
          (1-((2*Real.pi*B : ℝ) : ℂ)*I)^((-(3/2 : ℝ)) : ℂ)) := by
  let g := fun u : ℝ => phase (B * u)
  have hg : Measurable g := by unfold g phase; fun_prop
  have hr : ∀ᵐ u : ℝ ∂halfMeasure, 0 ≤ id u :=
    (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))).mono
      (fun _ h => le_of_lt h)
  have hb (s : ℝ) (hs : 0 < s) : Integrable (damped id g s) halfMeasure := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1)
      (by norm_num) zero_lt_one hs
    refine (show Integrable (fun u : ℝ => Real.exp (-(s*u))) halfMeasure by
      simpa [halfMeasure, IntegrableOn, mul_neg, neg_mul] using h).mono'
        (by unfold damped g phase; fun_prop) (ae_of_all _ (fun u => ?_))
    simp only [damped, g, id_eq, norm_mul, phase_norm, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), le_refl]
  have hw : Integrable (fun u => damped id g 1 u * (Real.sqrt (id u) : ℂ)) halfMeasure := by
    have h := integrableOn_rpow_mul_exp_neg_rpow (s := 1/2) (p := 1)
      (by norm_num) zero_lt_one
    refine (show Integrable (fun u : ℝ => Real.sqrt u * Real.exp (-u)) halfMeasure by
      simpa [halfMeasure, IntegrableOn, Real.sqrt_eq_rpow] using h).mono'
        (by unfold damped g phase; fun_prop) (ae_of_all _ (fun u => ?_))
    simp only [damped, g, id_eq, one_mul, norm_mul, phase_norm, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_comm]
  let S (s : ℝ) := ∫ u, damped id g s u ∂halfMeasure
  have hS (s : ℝ) (hs : 0 < s) : S s = (laplaceDen s B)⁻¹ := by
    have hz : 0 < (laplaceDen s B).re := by simpa [laplaceDen, Complex.mul_re, Complex.mul_im]
    have ht := ConcentratedKernel84.transform_eq (s := (1 : ℂ)) (by norm_num) hz
    simp only [Complex.Gamma_one, Complex.cpow_neg_one, mul_one] at ht
    refine Eq.trans ?_ ht
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    have he : -laplaceDen s B * (u : ℂ) =
        ((-(s*u) : ℝ) : ℂ) + ((2*Real.pi*(B*u) : ℝ) : ℂ)*I := by
      unfold laplaceDen
      push_cast
      ring
    rw [ConcentratedKernel84.kernel, he, Complex.exp_add, ← Complex.ofReal_exp]
    simp only [g, damped, phase, id_eq, sub_self, Complex.cpow_zero, one_mul]
    ring
  have ht := halfTransform halfMeasure id g measurable_id hg hr
    (fun s hs => hb s (zero_lt_one.trans_le hs)) hw
  change Integrable (differenced S) halfMeasure ∧ _ at ht
  have hν : ∀ᵐ v : ℝ ∂halfMeasure, 0 < v :=
    ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  have hd : differenced S =ᵐ[halfMeasure] differenced (fun s => (laplaceDen s B)⁻¹) := by
    filter_upwards [hν] with v hv
    simp only [differenced, hS 1 zero_lt_one, hS (1+v) (by linarith : 0 < 1+v)]
  refine ⟨ht.1.congr hd, ?_⟩
  rw [← integral_congr_ae hd, ht.2]
  congr 1
  refine Eq.trans ?_ ((Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtGammaProfile).2 B).symm
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  simp only [damped, id_eq, one_mul, g, phase, Complex.ofReal_mul]
  ring


private theorem profileTransform {X : ℝ} (hx : 0 < X) (q : ℕ) (b : ℝ) :
    Integrable (differenced (fun s => profile (X/s) q b)) halfMeasure ∧
      (∫ v, differenced (fun s => profile (X/s) q b) v ∂halfMeasure) =
      (halfCoefficient : ℂ) * (coefficient q * (X : ℂ) *
        (((Real.sqrt Real.pi/2 : ℝ) : ℂ) *
          (1-((2*Real.pi*(X*b) : ℝ) : ℂ)*I)^((-(3/2 : ℝ)) : ℂ))) := by
  let k := coefficient q * (X : ℂ)
  have hmain (s : ℝ) : profile (X/s) q b = k * (laplaceDen s (X*b))⁻¹ := by
    have hD : laplaceDen s (X*b) = (X : ℂ) * denominator (X/s) b := by
      simp only [laplaceDen, denominator, inv_div, Complex.ofReal_div, Complex.ofReal_mul]
      have hc : (X : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      field_simp [hc]
    rw [hD, mul_inv_rev, profile, div_eq_mul_inv]
    have hc : (X : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    dsimp [k]
    rw [mul_assoc, mul_left_comm (X : ℂ), mul_inv_cancel₀ hc, mul_one]
  have he : (fun v => k * differenced (fun s => (laplaceDen s (X*b))⁻¹) v) =
      differenced (fun s => profile (X/s) q b) := by
    funext v
    simp only [differenced, hmain]
    ring
  obtain ⟨hI, heq⟩ := continuousTransform (X*b)
  refine ⟨?_, ?_⟩
  · rw [← he]
    exact hI.const_mul k
  · rw [← he, integral_const_mul, heq]
    dsimp [k]
    ring


private theorem arcs (h : GRH) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ) (q a : ℕ) (b : ℝ),
      256 ≤ Y → 0 < q → a.Coprime q → (q : ℝ) ≤ Real.sqrt Y →
      |b| ≤ (2 / Real.sqrt Y) / q →
      ‖series Y ((a : ℝ)/q+b) - profile Y q b‖ ≤ C*Y^(3/4+ε) := by
  obtain ⟨C, hC, hArc⟩ := GoldbachDensity.rational_arc_error h hε
  refine ⟨C, hC, fun Y q a b hy hq ha hqY hb => ?_⟩
  simpa only [series_as_fourier, profile_eq, arcCenter, add_comm ((a : ℝ)/q) b]
    using hArc Y (q,a) b hy hq ha hqY hb

private theorem q_le_root {X : ℝ} (hx : 1 ≤ X) {q : ℕ}
    (hqX : (q : ℝ) ≤ X^(1/4 : ℝ)/4) : (q : ℝ) ≤ Real.sqrt X := by
  rw [Real.sqrt_eq_rpow]
  calc
    _ ≤ X^(1/4 : ℝ)/4 := hqX
    _ ≤ X^(1/4 : ℝ) := div_le_self (Real.rpow_nonneg (by linarith) _) (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

private theorem scaledArc
    {C D X γ : ℝ} (hC : 0 < C) (hD : 0 < D) (hγ : (1/2 : ℝ) ≤ γ) (hγ' : γ ≤ 1)
    (hArc : ∀ (Y : ℝ) (q a : ℕ) (b : ℝ),
      256 ≤ Y → 0 < q → a.Coprime q → (q : ℝ) ≤ Real.sqrt Y →
      |b| ≤ (2 / Real.sqrt Y) / q →
      ‖series Y ((a : ℝ)/q+b) - profile Y q b‖ ≤ C*Y^γ)
    (hMass : ∀ Y : ℝ, 0 < Y → mass Y ≤ D * max 256 Y)
    (hx : 256 ≤ X) {q a : ℕ} {d : ℝ} (hq : 0 < q) (ha : a.Coprime q)
    (hqX : (q : ℝ) ≤ X^(1/4 : ℝ)/4)
    (hd : |d| ≤ (1/2 : ℝ)/(q*Real.sqrt X))
    {Y : ℝ} (hy : 0 < Y) (hyX : Y ≤ 2*X) :
    ‖series Y ((a : ℝ)/q+d) - profile Y q d‖ ≤ (2*C+256*(D+1))*X^γ := by
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hp1 : 1 ≤ X^γ := Real.one_le_rpow hx1 (by linarith)
  have hyroot : Real.sqrt Y ≤ 2*Real.sqrt X := by
    calc
      _ ≤ Real.sqrt (4*X) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  have hd' : |d| ≤ (2/Real.sqrt Y)/q := by
    have hR : 0 < Real.sqrt X := Real.sqrt_pos.mpr hx0
    have hRy : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hy
    refine hd.trans ?_
    rw [mul_comm (q : ℝ), div_mul_eq_div_div]
    apply (div_le_div_iff_of_pos_right hq0).mpr
    apply (div_le_div_iff₀ hR hRy).mpr
    linarith
  by_cases hlarge : 256 ≤ Y ∧ (q : ℝ) ≤ Real.sqrt Y
  · have hp : Y^γ ≤ 2*X^γ := by
      refine (Real.rpow_le_rpow hy.le hyX (by linarith)).trans ?_
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx0.le]
      exact mul_le_mul_of_nonneg_right
        (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hγ')
        (Real.rpow_nonneg hx0.le _)
    calc
      _ ≤ C*Y^γ := hArc Y q a d hlarge.1 hq ha hlarge.2 hd'
      _ ≤ C*(2*X^γ) := mul_le_mul_of_nonneg_left hp hC.le
      _ ≤ _ := by nlinarith [mul_nonneg (by linarith : 0 ≤ D+1) (zero_le_one.trans hp1)]
  · have hsmall : max 256 Y ≤ 256*X^γ := by
      refine max_le (by linarith) ?_
      by_cases h256 : Y ≤ 256
      · linarith
      have hs : Real.sqrt Y < (q : ℝ) :=
        lt_of_not_ge (fun hqY => hlarge ⟨le_of_not_ge h256, hqY⟩)
      have hq2 : (q : ℝ)^2 ≤ X^(1/2 : ℝ) := by
        calc
          _ ≤ (X^(1/4 : ℝ))^2 := pow_le_pow_left₀ hq0.le
            (hqX.trans (div_le_self (Real.rpow_nonneg hx0.le _) (by norm_num))) _
          _ = _ := by rw [sq, ← Real.rpow_add hx0]; congr 1; norm_num
      have hY : Y ≤ X^(1/2 : ℝ) := by
        rw [← Real.sq_sqrt hy.le]
        exact (pow_le_pow_left₀ (Real.sqrt_nonneg Y) hs.le 2).trans hq2
      have hY' := hY.trans (Real.rpow_le_rpow_of_exponent_le hx1 hγ)
      linarith
    have hsum := norm_sub_le (series Y ((a : ℝ)/q+d)) (profile Y q d)
    have hs := (series_bound hy ((a : ℝ)/q+d)).trans (hMass Y hy)
    have hp := profile_bound hy hq d
    calc
      _ ≤ (D+1)*max 256 Y := by linarith [le_max_right (256 : ℝ) Y]
      _ ≤ (D+1)*(256*X^γ) := mul_le_mul_of_nonneg_left hsmall (by linarith)
      _ ≤ _ := by nlinarith [mul_nonneg hC.le (zero_le_one.trans hp1)]

private def shiftedTerm (X t : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  frequency t n * Complex.exp (-(1+z)*((n : ℂ)/(X : ℂ)))

private def shiftedDen (X b : ℝ) (z : ℂ) : ℂ :=
  1 + z - ((2*Real.pi*X*b : ℝ) : ℂ)*I

private def shiftedError (X : ℝ) (q a : ℕ) (b : ℝ) (z : ℂ) : ℂ :=
  (∑' n : ℕ, shiftedTerm X ((a : ℝ)/q+b) z n) - coefficient q*(X : ℂ)/shiftedDen X b z

private theorem denominator_shifted_re (X b : ℝ) (z : ℂ) :
    (shiftedDen X b z).re = 1 + z.re := by
  simp [shiftedDen, Complex.mul_re, Complex.mul_im]

private theorem neg_norm_le_real (z : ℂ) : -‖z‖ ≤ z.re :=
  (neg_le_neg (Complex.abs_re_le_norm z)).trans (neg_abs_le _)

set_option maxHeartbeats 1000000 in
private theorem shifted_holomorphic {X : ℝ} (hx : 0 < X) (q a : ℕ) (b : ℝ) :
    DifferentiableOn ℂ (shiftedError X q a b) (Metric.ball 0 (3/4)) := by
  unfold shiftedError
  apply DifferentiableOn.sub
  · refine Complex.differentiableOn_tsum_of_summable_norm
        (weight_summable (show 0 < 4*X by positivity)) ?_ Metric.isOpen_ball ?_
    · intro n
      unfold shiftedTerm
      fun_prop
    · intro n z hz
      have hz' : ‖z‖ < 3/4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hr : - (3/4 : ℝ) < z.re := (neg_lt_neg hz').trans_le (neg_norm_le_real z)
      have hre : (-(1+z) * ((n : ℂ)/(X : ℂ))).re = -(1+z.re)*((n : ℝ)/X) := by
        rw [show (n : ℂ)/(X : ℂ) = (((n : ℝ)/X : ℝ) : ℂ) by push_cast; rfl]
        simp [Complex.mul_re]
      simp only [shiftedTerm, frequency, norm_mul, phase_norm, mul_one, Complex.norm_exp,
        hre, weight_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ArithmeticFunction.vonMangoldt_nonneg
      have hf : -(n : ℝ)/(4*X) = -(1/4 : ℝ)*((n : ℝ)/X) := by ring
      rw [hf]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hden : DifferentiableOn ℂ (shiftedDen X b) (Metric.ball (0 : ℂ) (3/4)) := by
      unfold shiftedDen
      fun_prop
    have hnum : DifferentiableOn ℂ (fun _ : ℂ => coefficient q*(X : ℂ))
        (Metric.ball (0 : ℂ) (3/4)) := differentiableOn_const _
    refine hnum.div hden ?_
    intro z hz hh
    have hz' : ‖z‖ < 3/4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hr := (neg_lt_neg hz').trans_le (neg_norm_le_real z)
    have he := congrArg Complex.re hh
    rw [denominator_shifted_re, Complex.zero_re] at he
    linarith

set_option maxHeartbeats 1000000 in
private theorem shifted_as_real {X : ℝ} (hx : 0 < X) (q a : ℕ) (b : ℝ)
    {z : ℂ} (hz : 0 < 1 + z.re) :
    let Y := X/(1+z.re)
    let d := b - z.im/(2*Real.pi*X)
    shiftedError X q a b z = series Y ((a : ℝ)/q+d) - profile Y q d := by
  intro Y d
  have hc : (X : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hXY : Y⁻¹ = (1+z.re)/X := by
    change (X/(1+z.re))⁻¹ = _
    rw [inv_div]
  have hzE : z = (z.re : ℂ) + (z.im : ℂ)*I := (Complex.re_add_im z).symm
  have hd : shiftedDen X b z = (X : ℂ)*denominator Y d := by
    unfold shiftedDen denominator
    rw [hXY]
    conv_lhs => rw [hzE]
    simp only [d]
    push_cast
    field_simp [hc, hp]
    <;> ring
  have hseries : (∑' n : ℕ, shiftedTerm X ((a : ℝ)/q+b) z n) =
      series Y ((a : ℝ)/q+d) := by
    unfold series
    apply tsum_congr
    intro n
    have he : (((2*Real.pi*(((a : ℝ)/q+b)*(n:ℝ)) : ℝ) : ℂ)*I) +
          (-(1+z)*((n : ℂ)/(X : ℂ))) =
        ((-(n : ℝ)/Y : ℝ) : ℂ) +
          (((2*Real.pi*(((a : ℝ)/q+d)*(n:ℝ)) : ℝ) : ℂ)*I) := by
      rw [show (-(n : ℝ)/Y) = -(n : ℝ)*Y⁻¹ by ring, hXY]
      conv_lhs => rw [hzE]
      simp only [d]
      push_cast
      field_simp [hc, hp]
      <;> ring
    have he' := congrArg Complex.exp he
    simp only [Complex.exp_add] at he'
    unfold shiftedTerm frequency phase mangoldtWeight
    rw [mul_assoc, he', Complex.ofReal_mul (ArithmeticFunction.vonMangoldt n)
      (Real.exp (-(n : ℝ)/Y)), Complex.ofReal_exp]
    exact (mul_assoc _ _ _).symm
  have hprofile : coefficient q*(X : ℂ)/shiftedDen X b z = profile Y q d := by
    rw [hd, profile, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, mul_assoc,
      mul_left_comm (X : ℂ), mul_inv_cancel₀ hc, mul_one]
  rw [shiftedError, hseries, hprofile]

private theorem differenceIntegralBound {A B : ℝ}
    (E : ℝ → ℂ) (hi : Integrable (differenced E) halfMeasure)
    (hsmall : ∀ v ∈ Ioc (0 : ℝ) (1/4), ‖E 1 - E (1+v)‖ ≤ A*v)
    (hlarge : ∀ v > 0, ‖E 1 - E (1+v)‖ ≤ B) :
    ‖∫ v, differenced E v ∂halfMeasure‖ ≤ A+4*B := by
  let R : ℝ := 1/4
  have hR : 0 < R := by norm_num [R]
  let f (v : ℝ) := ‖differenced E v‖
  have h1 : IntegrableOn f (Ioc 0 R) volume :=
    hi.norm.mono_measure (Measure.restrict_mono (show Ioc (0 : ℝ) R ⊆ Ioi 0 from fun _ hv => hv.1) le_rfl)
  have h2 : IntegrableOn f (Ioi R) volume :=
    hi.norm.mono_measure (Measure.restrict_mono (fun v hv => hR.trans hv) le_rfl)
  have hF1 : IntegrableOn (fun v : ℝ => (A)*v ^ (-1/2 : ℝ)) (Ioc 0 R) volume :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (by norm_num :
      (-1 : ℝ) < -1/2)).1).const_mul _
  have hF2 : IntegrableOn (fun v : ℝ => (B)*v ^ (-3/2 : ℝ)) (Ioi R) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2 : ℝ) < -1) hR).const_mul _
  have hnorm (v : ℝ) (hv : 0 < v) :
      f v = v ^ (-3/2 : ℝ) * ‖E 1 - E (1+v)‖ := by
    simp only [f, differenced, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hv.le _)]
  have ha : (∫ v in Ioc 0 R, f v) ≤ (A) * (2 * R ^ (1/2 : ℝ)) := by
    have hI : (∫ v in Ioc 0 R, v ^ (-1/2 : ℝ)) = 2 * R ^ (1/2 : ℝ) := by
      rw [← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl (by norm_num))]
      norm_num [Real.zero_rpow]
    rw [← hI, ← integral_const_mul]
    refine setIntegral_mono_on h1 hF1 measurableSet_Ioc (fun v hv => ?_)
    rw [hnorm v hv.1]
    calc
      _ ≤ v ^ (-3/2 : ℝ) * (A*v) :=
        mul_le_mul_of_nonneg_left (hsmall v hv) (Real.rpow_nonneg hv.1.le _)
      _ = (A) * (v ^ (-3/2 : ℝ) * v) := by ring
      _ = _ := by rw [← Real.rpow_add_one hv.1.ne']; norm_num
  have hb : (∫ v in Ioi R, f v) ≤ (B) * (2 * R ^ (-1/2 : ℝ)) := by
    have hI : (∫ v in Ioi R, v ^ (-3/2 : ℝ)) = 2 * R ^ (-1/2 : ℝ) := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) hR]
      norm_num
    rw [← hI, ← integral_const_mul]
    refine setIntegral_mono_on h2 hF2 measurableSet_Ioi (fun v hv => ?_)
    have hv' : 0 < v := hR.trans hv
    rw [hnorm v hv', mul_comm (B)]
    exact mul_le_mul_of_nonneg_left (hlarge v hv') (Real.rpow_nonneg hv'.le _)
  have hsplit : (∫ v, f v ∂halfMeasure) =
      (∫ v in Ioc 0 R, f v) + (∫ v in Ioi R, f v) := by
    unfold halfMeasure
    rw [← Ioc_union_Ioi_eq_Ioi hR.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2]
  have hP : R ^ (1/2 : ℝ) = 1/2 := by
    rw [← Real.sqrt_eq_rpow]
    norm_num [R]
  have hQ : R ^ (-1/2 : ℝ) = 2 := by
    rw [show (-1/2 : ℝ) = -(1/2 : ℝ) by ring, Real.rpow_neg hR.le, hP]
    norm_num
  calc
    _ ≤ ∫ v, f v ∂halfMeasure := norm_integral_le_integral_norm _
    _ ≤ (A) * (2 * R^(1/2 : ℝ)) + (B) * (2 * R^(-1/2 : ℝ)) := by
      rw [hsplit]
      exact add_le_add ha hb
    _ = _ := by rw [hP, hQ]; ring

private theorem shift_size {X : ℝ} (hx : 0 < X) {q : ℕ} (hq : 0 < q) (hqX : (q : ℝ) ≤ Real.sqrt X)
    {b : ℝ} (hb : |b| ≤ 1/(4*(q : ℝ)*Real.sqrt X))
    {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    |b-z.im/(2*Real.pi*X)| ≤ (1/2 : ℝ)/(q*Real.sqrt X) := by
  have hQ : 0 < (q : ℝ) := by exact_mod_cast hq
  have hR := Real.sqrt_pos.mpr hx
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hi := (Complex.abs_im_le_norm z).trans hz
  have hh : |z.im/(2*Real.pi*X)| ≤ 1/(4*(q : ℝ)*Real.sqrt X) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*Real.pi*X)]
    apply (div_le_div_iff₀ (by positivity : 0 < 2*Real.pi*X) (by positivity)).mpr
    have h1 := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 4*(q : ℝ)*Real.sqrt X)
    have h2 := mul_le_mul_of_nonneg_right hqX hR.le
    rw [Real.mul_self_sqrt hx.le] at h2
    nlinarith [mul_le_mul_of_nonneg_right hp hx.le]
  calc
    _ ≤ |b| + |z.im/(2*Real.pi*X)| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le b (-(z.im/(2*Real.pi*X)))
    _ ≤ 1/(4*(q : ℝ)*Real.sqrt X) + 1/(4*(q : ℝ)*Real.sqrt X) := add_le_add hb hh
    _ = _ := by ring

private theorem real_shift {X : ℝ} (hx : 0 < X) (q a : ℕ) (b : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    shiftedError X q a b (v : ℂ) =
      series (X/(1+v)) ((a : ℝ)/q+b) - profile (X/(1+v)) q b := by
  simpa only [Complex.ofReal_re, Complex.ofReal_im, zero_div, sub_zero] using
    (shifted_as_real hx q a b (z := (v : ℂ)) (by simp; linarith))

set_option maxHeartbeats 1000000 in
private theorem sharp (h : GRH) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (q a : ℕ) (b : ℝ),
      256 ≤ X → 0 < q → a.Coprime q → (q : ℝ) ≤ X^(1/4 : ℝ)/4 →
      |b| ≤ 1/(4*(q : ℝ)*Real.sqrt X) →
      ‖rootSeries X ((a : ℝ)/q+b) - coefficient q * (X : ℂ) *
        (((Real.sqrt Real.pi/2 : ℝ) : ℂ) *
          (1-((2*Real.pi*(X*b) : ℝ) : ℂ)*I)^((-(3/2 : ℝ)) : ℂ))‖ ≤ C*X^(3/4+ε) := by
  obtain ⟨C, hC, hArc⟩ := arcs h hε
  obtain ⟨D, hD, hMass⟩ := mass_linear h
  let K := 2*C+256*(D+1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hhalf : 0 < halfCoefficient := by unfold halfCoefficient; positivity
  refine ⟨(12*K)/halfCoefficient, by positivity, ?_⟩
  intro X q a b hx hq ha hqX hb
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  let t : ℝ := (a : ℝ)/q+b
  let γ : ℝ := 3/4+ε
  let E (s : ℝ) := series (X/s) t - profile (X/s) q b
  let F := shiftedError X q a b
  have hscl := @scaledArc C D X γ hC hD (by dsimp [γ]; linarith) (by dsimp [γ]; linarith)
    hArc hMass hx q a
  have hF (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) (1/2)) : ‖F z‖ ≤ K*X^γ := by
    have hzn : ‖z‖ ≤ 1/2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hre := (neg_le_neg hzn).trans (neg_norm_le_real z)
    have hR : 0 < 1+z.re := by linarith
    have hy : X/(1+z.re) ≤ 2*X := by
      apply (div_le_iff₀ hR).mpr
      nlinarith [mul_nonneg hx0.le (show 0 ≤ 1+2*z.re by linarith)]
    rw [show F z = _ from shifted_as_real hx0 q a b hR]
    exact hscl hq ha hqX (shift_size hx0 hq (q_le_root hx1 hqX) hb hzn) (div_pos hx0 hR) hy
  have hzero : F 0 = E 1 := by
    simpa only [Complex.ofReal_zero, E, t, add_zero] using real_shift hx0 q a b (v := 0) le_rfl
  have hreal (v : ℝ) (hv : 0 ≤ v) : F (v : ℂ) = E (1+v) := real_shift hx0 q a b hv
  have hsmall (v : ℝ) (hv : v ∈ Set.Ioc (0 : ℝ) (1/4)) :
      ‖E 1 - E (1+v)‖ ≤ (4*(K*X^γ))*v := by
    have hvz : (v : ℂ) ∈ Metric.closedBall (0 : ℂ) (1/4) := by
      simpa only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hv.1.le] using hv.2
    have hd := Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceCauchyDifference F (K*X^γ)
      (shifted_holomorphic hx0 q a b) hF (v : ℂ) hvz
    rw [hreal v hv.1.le, hzero, norm_sub_rev, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hv.1.le] at hd
    exact hd
  have hlarge (v : ℝ) (hv : 0 < v) : ‖E 1 - E (1+v)‖ ≤ 2*(K*X^γ) := by
    have hz0 : ‖E 1‖ ≤ K*X^γ := hzero ▸ hF 0 (Metric.mem_closedBall_self (by norm_num))
    have hb' := shift_size hx0 hq (q_le_root hx1 hqX) hb (z := 0) (by simp)
    simp only [Complex.zero_im, zero_div, sub_zero] at hb'
    have hs : 0 < 1+v := by linarith
    have hY : X/(1+v) ≤ 2*X :=
      (div_le_self hx0.le (by linarith : 1 ≤ 1+v)).trans (by linarith)
    have hy : ‖E (1+v)‖ ≤ K*X^γ := hscl hq ha hqX hb' (div_pos hx0 hs) hY
    exact (norm_sub_le _ _).trans ((add_le_add hz0 hy).trans_eq (by ring))
  obtain ⟨hI, hS⟩ := discreteTransform hx0 t
  obtain ⟨hJ, hP⟩ := profileTransform hx0 q b
  have heq : differenced E =
      fun v => differenced (fun s => series (X/s) t) v - differenced (fun s => profile (X/s) q b) v := by
    funext v
    simp only [E, differenced]
    ring
  have hE : Integrable (differenced E) halfMeasure := by
    rw [heq]
    exact hI.sub hJ
  have he := differenceIntegralBound E hE hsmall hlarge
  rw [heq, integral_sub hI hJ, hS, hP, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hhalf] at he
  change ‖rootSeries X t - _‖ ≤ _
  rw [div_mul_eq_mul_div₀]
  apply (le_div_iff₀ hhalf).mpr
  rw [mul_comm _ halfCoefficient]
  exact he.trans_eq (by dsimp [γ]; ring)

end

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorSharp : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let V := fun b : ℝ =>
      ((Real.sqrt Real.pi/2 : ℝ) : ℂ)*(1-((2*Real.pi*b : ℝ) : ℂ)*Complex.I)^((-(3/2 : ℝ)) : ℂ)
    let M := fun (X : ℝ) (q : ℕ) (b : ℝ) =>
      (ArithmeticFunction.moebius q : ℂ)/(q.totient : ℂ)*(X : ℂ)*V (X*b)
    let w := fun (X : ℝ) (n : ℕ) =>
      (Real.sqrt ((n : ℝ)/X)*ArithmeticFunction.vonMangoldt n*Real.exp (-(n : ℝ)/X) : ℂ)
    let W := fun (X t : ℝ) => ∑' n : ℕ, w X n*e (t*(n : ℝ))
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
    ∀ ε : ℝ, 0 < ε → ε < 1/8 →
      ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (q a : ℕ) (b : ℝ),
        256 ≤ X → 0 < q → a.Coprime q → (q : ℝ) ≤ X^(1/4 : ℝ)/4 →
        |b| ≤ 1/(4*(q : ℝ)*Real.sqrt X) →
        ‖W X ((a : ℝ)/(q : ℝ)+b)-M X q b‖ ≤ C*X^(3/4+ε)) := by
  intro e V M w W hGRH ε hε hlt
  simpa [e, V, M, w, W, rootSeries, coefficient, phase] using sharp hGRH ε hε hlt
