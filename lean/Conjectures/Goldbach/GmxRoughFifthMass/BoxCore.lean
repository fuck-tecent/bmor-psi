import Conjectures.Goldbach.GmxRoughFifthMass.CharacterBound

/-! Generic forward box smoothing. The one-step integral lemmas are
adapted from the platform's direct-character BoxKernel. Three boxes give
cubic decay without any differentiability assumption on the input. -/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Box
open Complex Real MeasureTheory Set GoldbachR581
noncomputable def boxStep (δ : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / δ) * ∫ v in (0 : ℝ)..δ, g (u + v)
noncomputable def lap (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ s : ℝ, (h s : ℂ) * Complex.exp (z * (s : ℂ))
private lemma intervalIntegrable_of_measurable_bounded {M : ℝ} {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bd : ∀ x, |g x| ≤ M) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hint : Integrable g (volume.restrict (Set.uIoc a b)) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hg_bd x)
  exact intervalIntegrable_iff.mpr hint

private lemma continuous_boxStep {δ M : ℝ} (hM : 0 ≤ M) {g : ℝ → ℝ}
    (hg_int : ∀ a b, IntervalIntegrable g volume a b) (hg_bd : ∀ x, |g x| ≤ M) :
    Continuous (boxStep δ g) := by
  have hF : Continuous (fun x : ℝ => ∫ t in (0 : ℝ)..x, g t) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (M + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hsub : (∫ t in (0 : ℝ)..y, g t) - (∫ t in (0 : ℝ)..x, g t) = ∫ t in x..y, g t := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 x) (hg_int x y)
      linarith
    rw [hsub]
    have hbd : ‖∫ t in x..y, g t‖ ≤ M * |y - x| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun t _ => by simpa [Real.norm_eq_abs] using hg_bd t)
    rw [Real.norm_eq_abs] at hbd
    have hM1 : 0 < M + 1 := by linarith
    have hlt : (M + 1) * |y - x| < ε := by
      have := (lt_div_iff₀' hM1).mp hy
      linarith
    have hle : M * |y - x| ≤ (M + 1) * |y - x| := by
      have : 0 ≤ |y - x| := abs_nonneg _
      nlinarith
    linarith
  have heq : boxStep δ g =
      fun u : ℝ => (1 / δ) * ((∫ t in (0 : ℝ)..(u + δ), g t) - (∫ t in (0 : ℝ)..u, g t)) := by
    funext u
    unfold boxStep
    congr 1
    rw [intervalIntegral.integral_comp_add_left]
    simp only [add_zero]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 u) (hg_int u (u + δ))
    linarith
  rw [heq]
  exact continuous_const.mul ((hF.comp (continuous_id.add continuous_const)).sub hF)

private lemma boxStep_nonneg {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (u : ℝ) :
    0 ≤ boxStep δ g u := by
  unfold boxStep
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg hδ.le (fun v _ => hg (u + v))

private lemma boxStep_le {δ M : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg_int : ∀ a b, IntervalIntegrable g volume a b) (hg : ∀ x, g x ≤ M) (u : ℝ) :
    boxStep δ g u ≤ M := by
  unfold boxStep
  have hcomp : IntervalIntegrable (fun v => g (u + v)) volume 0 δ := by
    simpa using (hg_int (u + 0) (u + δ)).comp_add_left u
  have hmono : (∫ v in (0 : ℝ)..δ, g (u + v)) ≤ ∫ _v in (0 : ℝ)..δ, M :=
    intervalIntegral.integral_mono_on hδ.le hcomp intervalIntegrable_const (fun v _ => hg (u + v))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  calc (1 / δ) * (∫ v in (0 : ℝ)..δ, g (u + v))
      ≤ (1 / δ) * (δ * M) := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = M := by field_simp [hδ.ne']

private lemma boxStep_eq_zero_of_lt {δ a : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : ∀ x, x < a → g x = 0) {u : ℝ} (hu : u < a - δ) :
    boxStep δ g u = 0 := by
  unfold boxStep
  have hzero : ∫ v in (0 : ℝ)..δ, g (u + v) = ∫ _v in (0 : ℝ)..δ, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hδ.le] at hv
    exact hg (u + v) (by linarith [hv.2])
  rw [hzero, intervalIntegral.integral_zero, mul_zero]

private lemma boxStep_eq_zero_of_ge {δ b : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : ∀ x, b ≤ x → g x = 0) {u : ℝ} (hu : b ≤ u) :
    boxStep δ g u = 0 := by
  unfold boxStep
  have hzero : ∫ v in (0 : ℝ)..δ, g (u + v) = ∫ _v in (0 : ℝ)..δ, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hδ.le] at hv
    exact hg (u + v) (by linarith [hv.1])
  rw [hzero, intervalIntegral.integral_zero, mul_zero]

private lemma boxStep_eq_zero_of_not_mem_Icc {δ a b : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : ∀ x, x ∉ Set.Icc a b → g x = 0) {u : ℝ} (hu : u ∉ Set.Icc (a - δ) b) :
    boxStep δ g u = 0 := by
  unfold boxStep
  have hzero : ∫ v in (0 : ℝ)..δ, g (u + v) = ∫ _v in (0 : ℝ)..δ, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hδ.le] at hv
    apply hg
    intro hmem
    apply hu
    exact ⟨by linarith [hmem.1, hv.2], by linarith [hmem.2, hv.1]⟩
  rw [hzero, intervalIntegral.integral_zero, mul_zero]

private noncomputable def boxFactor (δ : ℝ) (z : ℂ) : ℂ :=
  (1 / (δ : ℂ)) * ∫ v in (0 : ℝ)..δ, Complex.exp (-z * (v : ℂ))

lemma integral_cexp_mul_ofReal {w : ℂ} (hw : w ≠ 0) (a b : ℝ) :
    (∫ s in a..b, Complex.exp (w * (s : ℂ))) =
      (Complex.exp (w * (b : ℂ)) - Complex.exp (w * (a : ℂ))) / w := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.exp (w * (t : ℂ)) / w)
        (Complex.exp (w * (s : ℂ))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => w * (t : ℂ)) w s := by
      simpa using h1.const_mul w
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp (w * (t : ℂ)))
        (Complex.exp (w * (s : ℂ)) * w) s := h2.cexp
    simpa [mul_div_cancel_right₀ _ hw] using h3.div_const w
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (w * (t : ℂ))) volume a b := by
    have hcont : Continuous (fun t : ℝ => Complex.exp (w * (t : ℂ))) := by fun_prop
    exact hcont.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

private lemma boxFactor_eq {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0) :
    boxFactor δ z = (1 - Complex.exp (-(δ : ℂ) * z)) / ((δ : ℂ) * z) := by
  unfold boxFactor
  rw [integral_cexp_mul_ofReal (neg_ne_zero.mpr hz) 0 δ]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hmul : -z * (δ : ℂ) = -(δ : ℂ) * z := by ring
  rw [hmul]
  field_simp [hδc, hz]
  ring

private lemma norm_boxFactor_le_one {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖boxFactor δ z‖ ≤ 1 := by
  unfold boxFactor
  rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hbd : ‖∫ v in (0 : ℝ)..δ, Complex.exp (-z * (v : ℂ))‖ ≤ 1 * |δ - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    rw [Set.uIoc_of_le hδ.le] at hv
    rw [Complex.norm_exp]
    have hre : (-z * (v : ℂ)).re = -z.re * v := by simp
    rw [hre]
    have hle : -z.re * v ≤ 0 := by nlinarith [hv.1]
    exact Real.exp_le_one_iff.mpr hle
  rw [one_mul, sub_zero, abs_of_pos hδ] at hbd
  calc δ⁻¹ * ‖∫ v in (0 : ℝ)..δ, Complex.exp (-z * (v : ℂ))‖
      ≤ δ⁻¹ * δ := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = 1 := inv_mul_cancel₀ hδ.ne'

private lemma norm_boxFactor_le_div_norm {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0) :
    ‖boxFactor δ z‖ ≤ 2 * Real.exp (max 0 (-δ * z.re)) / (δ * ‖z‖) := by
  rw [boxFactor_eq hδ hz, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have htri : ‖(1 : ℂ) - Complex.exp (-(δ : ℂ) * z)‖ ≤ 1 + ‖Complex.exp (-(δ : ℂ) * z)‖ := by
    calc ‖(1 : ℂ) - Complex.exp (-(δ : ℂ) * z)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(δ : ℂ) * z)‖ := norm_sub_le _ _
      _ = 1 + ‖Complex.exp (-(δ : ℂ) * z)‖ := by simp
  rw [Complex.norm_exp] at htri
  have hre : (-(δ : ℂ) * z).re = -δ * z.re := by simp
  rw [hre] at htri
  have h1 : (1 : ℝ) ≤ Real.exp (max 0 (-δ * z.re)) :=
    Real.one_le_exp (le_max_left 0 (-δ * z.re))
  have h2 : Real.exp (-δ * z.re) ≤ Real.exp (max 0 (-δ * z.re)) :=
    Real.exp_le_exp.mpr (le_max_right 0 (-δ * z.re))
  linarith

private lemma norm_boxFactor_le_div_abs_im {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖boxFactor δ z‖ ≤ 2 * Real.exp (max 0 (-δ * z.re)) / (δ * |z.im|) := by
  have hz0 : z ≠ 0 := by
    intro h
    apply hz
    simp [h]
  have him : 0 < |z.im| := abs_pos.mpr hz
  have him_le : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  calc ‖boxFactor δ z‖
      ≤ 2 * Real.exp (max 0 (-δ * z.re)) / (δ * ‖z‖) := norm_boxFactor_le_div_norm hδ hz0
    _ ≤ 2 * Real.exp (max 0 (-δ * z.re)) / (δ * |z.im|) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left him_le hδ.le

private lemma norm_boxFactor_one_sub_one {δ : ℝ} (hδ : 0 < δ) :
    ‖boxFactor δ 1 - 1‖ ≤ δ := by
  have hcont : Continuous (fun v : ℝ => Complex.exp (-(1 : ℂ) * (v : ℂ))) := by fun_prop
  have hsub : boxFactor δ 1 - 1 =
      (1 / (δ : ℂ)) * ∫ v in (0 : ℝ)..δ, (Complex.exp (-(1 : ℂ) * (v : ℂ)) - 1) := by
    unfold boxFactor
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 δ) intervalIntegrable_const,
      intervalIntegral.integral_const, Complex.real_smul, sub_zero, mul_sub]
    congr 1
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    field_simp [hδc]
  rw [hsub, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hbd : ‖∫ v in (0 : ℝ)..δ, (Complex.exp (-(1 : ℂ) * (v : ℂ)) - 1)‖ ≤ δ * |δ - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    rw [Set.uIoc_of_le hδ.le] at hv
    have hcast : Complex.exp (-(1 : ℂ) * (v : ℂ)) - 1 = ((Real.exp (-v) - 1 : ℝ) : ℂ) := by
      simp [Complex.ofReal_exp]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hle1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
    have hge : 1 - v ≤ Real.exp (-v) := by
      have := Real.add_one_le_exp (-v)
      linarith
    rw [abs_of_nonpos (by linarith)]
    linarith [hv.2]
  rw [sub_zero, abs_of_pos hδ] at hbd
  calc δ⁻¹ * ‖∫ v in (0 : ℝ)..δ, (Complex.exp (-(1 : ℂ) * (v : ℂ)) - 1)‖
      ≤ δ⁻¹ * (δ * δ) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = δ := by field_simp [hδ.ne']

private lemma lap_boxStep {δ a b M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bd : ∀ x, |g x| ≤ M)
    (hg_supp : ∀ x, x ∉ Set.Icc a b → g x = 0) (z : ℂ) :
    lap (boxStep δ g) z = lap g z * boxFactor δ z := by
  set S : Set ℝ := Set.Icc (a - δ) b
  set T : Set ℝ := Set.Ioc (0 : ℝ) δ
  set μ : Measure ℝ := volume.restrict S
  set ν : Measure ℝ := volume.restrict T
  have hfinμ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hfinν : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let F : ℝ → ℝ → ℂ := fun u v => (g (u + v) : ℂ) * Complex.exp (z * (u : ℂ))
  have hlap_restrict : lap (boxStep δ g) z =
      ∫ u in S, ((boxStep δ g u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) := by
    unfold lap
    symm
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      rw [boxStep_eq_zero_of_not_mem_Icc hδ hg_supp hu, Complex.ofReal_zero, zero_mul]
  have hrewrite :
      (∫ u in S, ((boxStep δ g u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) =
      (1 / (δ : ℂ)) * ∫ u, (∫ v, F u v ∂ν) ∂μ := by
    have hpt : ∀ u : ℝ,
        ((boxStep δ g u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
        (1 / (δ : ℂ)) * ∫ v, F u v ∂ν := by
      intro u
      unfold boxStep
      rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        ← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le hδ.le,
        mul_assoc, ← MeasureTheory.integral_mul_const]
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul]
  have hF_meas : Measurable (Function.uncurry F) := by
    have h1 : Measurable (fun p : ℝ × ℝ => (g (p.1 + p.2) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hg_meas.comp measurable_add)
    have h2 : Measurable (fun p : ℝ × ℝ => Complex.exp (z * (p.1 : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))
    exact h1.mul h2
  have hF_int : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable
      (M * Real.exp (max (z.re * (a - δ)) (z.re * b))) ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p ∈ S ×ˢ T := by
      rw [show μ.prod ν = (volume.prod volume).restrict (S ×ˢ T) from Measure.prod_restrict S T]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioc)
    filter_upwards [hae] with p hp
    simp only [Function.uncurry, F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp]
    have hre : (z * (p.1 : ℂ)).re = z.re * p.1 := by simp
    rw [hre]
    have hle_exp : z.re * p.1 ≤ max (z.re * (a - δ)) (z.re * b) := by
      rcases le_total 0 z.re with hz | hz
      · exact le_trans (mul_le_mul_of_nonneg_left hp.1.2 hz) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hp.1.1 hz) (le_max_left _ _)
    exact mul_le_mul (hg_bd (p.1 + p.2)) (Real.exp_le_exp.mpr hle_exp)
      (Real.exp_pos _).le hM
  have hswap : (∫ u, (∫ v, F u v ∂ν) ∂μ) = ∫ v, (∫ u, F u v ∂μ) ∂ν :=
    MeasureTheory.integral_integral_swap hF_int
  have hinner : ∀ v ∈ T,
      (∫ u, F u v ∂μ) = lap g z * Complex.exp (-z * (v : ℂ)) := by
    intro v hv
    have hcompl : ∀ u : ℝ, u ∉ S → F u v = 0 := by
      intro u hu
      have hnot : u + v ∉ Set.Icc a b := by
        intro hmem
        apply hu
        exact ⟨by linarith [hmem.1, hv.2], by linarith [hmem.2, hv.1]⟩
      simp only [F, hg_supp (u + v) hnot, Complex.ofReal_zero, zero_mul]
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    have hsplit : ∀ u : ℝ,
        F u v = ((g (u + v) : ℂ) * Complex.exp (z * ((u + v : ℝ) : ℂ))) *
          Complex.exp (-z * (v : ℂ)) := by
      intro u
      simp only [F]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hsplit]
    rw [MeasureTheory.integral_mul_const]
    have hshift :
        (∫ u : ℝ, (g (u + v) : ℂ) * Complex.exp (z * ((u + v : ℝ) : ℂ))) = lap g z :=
      MeasureTheory.integral_add_right_eq_self
        (fun s : ℝ => (g s : ℂ) * Complex.exp (z * (s : ℂ))) v
    rw [hshift]
  have houter : (∫ v, (∫ u, F u v ∂μ) ∂ν) =
      lap g z * ∫ v in (0 : ℝ)..δ, Complex.exp (-z * (v : ℂ)) := by
    have hcongr : (∫ v, (∫ u, F u v ∂μ) ∂ν) =
        ∫ v, (lap g z * Complex.exp (-z * (v : ℂ))) ∂ν := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact hinner v hv
    rw [hcongr, MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le hδ.le]
  rw [hlap_restrict, hrewrite, hswap, houter]
  unfold boxFactor
  ring


structure Good (a L : ℝ) (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  nn : ∀ x, 0 ≤ g x
  bd : ∀ x, g x ≤ 61/50
  low : ∀ x, x < a → g x = 0
  high : ∀ x, L ≤ x → g x = 0

variable {a L δ : ℝ} {g : ℝ → ℝ}
lemma Good.abs (hg : Good a L g) (x : ℝ) : |g x| ≤ 61/50 := by
  rw [abs_of_nonneg (hg.nn x)]
  exact hg.bd x

lemma Good.int (hg : Good a L g) (s t : ℝ) : IntervalIntegrable g volume s t :=
  intervalIntegrable_of_measurable_bounded hg.meas hg.abs _ _

lemma Good.cont (hg : Good a L g) : Continuous (boxStep δ g) :=
  continuous_boxStep (by norm_num : (0:ℝ) ≤ 61/50) hg.int hg.abs

lemma Good.next (hg : Good a L g) (hδ : 0 < δ) : Good (a-δ) L (boxStep δ g) where
  meas := hg.cont.measurable
  nn := boxStep_nonneg hδ hg.nn
  bd := boxStep_le hδ hg.int hg.bd
  low := fun _ hu => boxStep_eq_zero_of_lt hδ hg.low hu
  high := fun _ hu => boxStep_eq_zero_of_ge hδ hg.high hu

lemma Good.supp (hg : Good a L g) (x : ℝ) (hx : x ∉ Set.Icc a L) : g x = 0 := by
  by_cases h : x < a
  · exact hg.low x h
  · exact hg.high x (le_of_not_gt fun h' => hx ⟨le_of_not_gt h,h'.le⟩)

lemma Good.lower (hg : Good a L g) {b : ℝ} (hb : b ≤ a) : Good b L g :=
  ⟨hg.meas,hg.nn,hg.bd,fun x h => hg.low x (h.trans_le hb),hg.high⟩

lemma Good.norm_lap (hg : Good a L g) (ha : 0 ≤ a) (hal : a ≤ L) (s : ℂ) :
    ‖lap g s‖ ≤ (61/50)*L * Real.exp (max (s.re*a) (s.re*L)) := by
  have heq : lap g s = ∫ u in a..L, (g u : ℂ) * Complex.exp (s * (u:ℂ)) := by
    unfold lap
    rw [intervalIntegral.integral_of_le hal, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    symm
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      rw [hg.supp u hu, Complex.ofReal_zero, zero_mul]
  rw [heq]
  have hbd : ‖∫ u in a..L, (g u : ℂ) * Complex.exp (s * (u:ℂ))‖ ≤
      (61/50 * Real.exp (max (s.re*a) (s.re*L))) * |L-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [Set.uIoc_of_le hal] at hu
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,
        show (s * (u:ℂ)).re = s.re*u by simp]
    refine mul_le_mul (hg.abs u) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
    rcases le_total 0 s.re with h|h
    · exact le_trans (mul_le_mul_of_nonneg_left hu.2 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hu.1.le h) (le_max_left _ _)
  rw [abs_of_nonneg (sub_nonneg.mpr hal)] at hbd
  linarith [mul_nonneg ha (Real.exp_pos (max (s.re*a) (s.re*L))).le]

def triple (δ : ℝ) (g : ℝ → ℝ) := boxStep δ (boxStep δ (boxStep δ g))

lemma Good.lap_step (hg : Good a L g) (hδ : 0 < δ) (s : ℂ) :
    lap (boxStep δ g) s = lap g s * boxFactor δ s :=
  lap_boxStep hδ (by norm_num : (0:ℝ) ≤ 61/50) hg.meas hg.abs hg.supp s

lemma Good.lap_triple (hg : Good a L g) (hδ : 0 < δ) (s : ℂ) :
    lap (triple δ g) s = lap g s * boxFactor δ s ^ 3 := by
  rw [triple,((hg.next hδ).next hδ).lap_step hδ,(hg.next hδ).lap_step hδ,hg.lap_step hδ]
  ring

lemma Good.bound_triple (hg : Good a L g) (hδ : 0 < δ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖lap (triple δ g) s‖ ≤ ‖lap g s‖ := by
  rw [hg.lap_triple hδ,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (norm_boxFactor_le_one hδ hs))

lemma Good.triple_pole (hg : Good a L g) (hδ : 0 < δ) {n : ℕ}
    (hs : (n:ℝ)* (3*δ) ≤ 1) (hp : ‖lap g 1 - (n:ℂ)‖ ≤ 1) :
    ‖lap (triple δ g) 1 - (n:ℂ)‖ ≤ 2 := by
  let b := boxFactor δ 1
  have hb : ‖b‖ ≤ 1 := norm_boxFactor_le_one hδ (by simp)
  have hstep : ‖b^3 - 1‖ ≤ 3*δ := by
    rw [show b^3 - 1 = (b^2+b+1)*(b-1) by ring,norm_mul]
    apply mul_le_mul _ (norm_boxFactor_one_sub_one hδ) (norm_nonneg _) (by norm_num)
    have h1 := norm_add_le (b^2+b) 1
    have h2 := norm_add_le (b^2) b
    rw [norm_pow] at h2
    rw [norm_one] at h1
    linarith [pow_le_one₀ (norm_nonneg _) hb (n := 2)]
  rw [hg.lap_triple hδ]
  change ‖lap g 1*b^3 - (n:ℂ)‖ ≤ _
  rw [show lap g 1*b^3 - (n:ℂ) = (lap g 1-n)*b^3 + n*(b^3-1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  have h1 := mul_le_of_le_one_right (norm_nonneg (lap g 1-(n:ℂ)))
    (pow_le_one₀ (norm_nonneg _) hb (n := 3))
  linarith [mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg n)]

lemma Good.approx (hg : Good a L g) (hδ : 0 < δ) {x c r : ℝ}
    (h : ∀ v : ℝ, 0 ≤ v → v ≤ δ → |g (x+v)-c| ≤ r) :
    |boxStep δ g x - c| ≤ r := by
  have hi : IntervalIntegrable (fun v => g (x+v)) volume 0 δ := by
    simpa using (hg.int (x+0) (x+δ)).comp_add_left x
  have hsub : boxStep δ g x - c = 1/δ * ∫ v in (0:ℝ)..δ, g (x+v)-c := by
    rw [boxStep,intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_sub]
    field_simp
  have hm : ‖∫ v in (0:ℝ)..δ, g (x+v)-c‖ ≤ r * |δ-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    rw [Set.uIoc_of_le hδ.le] at hv
    rw [Real.norm_eq_abs]
    exact h v hv.1.le hv.2
  rw [Real.norm_eq_abs,sub_zero,abs_of_pos hδ] at hm
  rw [hsub,abs_mul,abs_of_pos (by positivity : 0 < 1/δ),one_div,inv_mul_le_iff₀ hδ,mul_comm]
  exact hm

lemma Good.triple_approx (hg : Good a L g) (hδ : 0 < δ) {x c r : ℝ}
    (h : ∀ v : ℝ, 0 ≤ v → v ≤ 3*δ → |g (x+v)-c| ≤ r) :
    |triple δ g x - c| ≤ r := by
  apply ((hg.next hδ).next hδ).approx hδ
  intro i hi hi'
  apply (hg.next hδ).approx hδ
  intro j hj hj'
  apply hg.approx hδ
  intro k hk hk'
  rw [add_assoc,add_assoc]
  exact h _ (by linarith) (by linarith)


lemma Good.triple_good (hg : Good (1/3) L g) (hδ : 0 < δ) (hs : 3*δ ≤ 1/12) :
    Good (1/4) L (triple δ g) :=
  (((hg.next hδ).next hδ).next hδ).lower (by linarith)

lemma Good.cubic (hg : Good (1/3) L g) (hL : 1 ≤ L) (hδ : 0 < δ) (hs : 3*δ ≤ 1/12) :
    HasLaplaceCubicDecay (triple δ g) (1/4) L := by
  have hl : 0 ≤ L := by linarith
  refine ⟨(61/50)*L*(1+(2/δ)^3),by positivity,?_⟩
  intro s
  let E := max (s.re*(1/4)) (s.re*L)
  let H := max (s.re*(1/3)) (s.re*L)
  let D := max 0 (-δ*s.re)
  have hED : H+3*D ≤ E := by
    dsimp only [H,D,E]
    rcases le_total 0 s.re with h|h
    · rw [max_eq_left (by nlinarith : -δ*s.re ≤ 0)]
      rw [max_eq_right (by nlinarith : s.re*(1/3) ≤ s.re*L)]
      simp
    · rw [max_eq_right (by nlinarith : 0 ≤ -δ*s.re)]
      rw [max_eq_left (by nlinarith : s.re*L ≤ s.re*(1/3))]
      exact le_trans (by nlinarith [mul_le_mul_of_nonpos_right hs h]) (le_max_left _ _)
  have hB : ‖boxFactor δ s‖ * |s.im| ≤ 2/δ * Real.exp D := by
    by_cases him : s.im = 0
    · rw [him,abs_zero,mul_zero]
      positivity
    have h1 := norm_boxFactor_le_div_abs_im hδ him
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    dsimp only [D]
    linarith
  have hhigh : ‖lap (triple δ g) s‖ * |s.im|^3 ≤ 61/50*L*(2/δ)^3*Real.exp E := by
    rw [hg.lap_triple hδ,norm_mul,norm_pow,mul_assoc,← mul_pow]
    calc
      _ ≤ ((61/50)*L*Real.exp H) * (2/δ * Real.exp D)^3 :=
        mul_le_mul (hg.norm_lap (by norm_num) (by linarith) s)
          (pow_le_pow_left₀ (by positivity) hB 3) (by positivity) (by positivity)
      _ = 61/50*L*(2/δ)^3*Real.exp (H+3*D) := by
        rw [mul_pow,← Real.exp_nat_mul,Real.exp_add]
        push_cast
        ring
      _ ≤ _ := by gcongr
  have hlow := (hg.triple_good hδ hs).norm_lap (by norm_num) (by linarith) s
  change ‖lap (triple δ g) s‖ ≤ 61/50*L*(1+(2/δ)^3)*Real.exp E/(1+|s.im|^3)
  change ‖lap (triple δ g) s‖ ≤ 61/50*L*Real.exp E at hlow
  rw [le_div_iff₀ (by positivity)]
  linarith only [hlow,hhigh]

theorem kernel {n : ℕ} (hn : 442414 < n) (hg : Good (1/3) (Real.log n) g)
    (hδ : 0 < δ) (hs : 3*δ ≤ 1/12) (hsmall : (n:ℝ)*(3*δ) ≤ 1)
    (happ : ∀ b : ℕ, 2 ≤ b → b < n → ∀ v : ℝ, 0 ≤ v → v ≤ 3*δ →
      |g (Real.log b + v) - W ((b:ℝ)/n)| ≤ 1/(n:ℝ)^2)
    (hpole : ‖lap g 1 - (n:ℂ)‖ ≤ 1)
    (hcrit : ∀ s : ℂ, s.re = 1/2 →
      ‖lap g s‖ ≤ (396/25*√(n:ℝ) + 430*Real.exp (-(Real.log n/5))) / (35/4 + s.im^2)) :
    Source.Kernel n (triple δ g) := by
  have hl := log_cut hn
  have hg' := hg.triple_good hδ hs
  refine ⟨((hg.next hδ).next hδ).cont,?_,hg.cubic (by linarith) hδ hs,?_,?_,
    hg.triple_pole hδ hsmall hpole,?_,?_⟩
  · apply closure_minimal _ isClosed_Icc
    intro x hx
    exact by_contradiction (fun h => hx (hg'.supp x h))
  · exact fun b hb hu => hg.triple_approx hδ (happ b hb hu)
  · intro b hb
    exact hg'.high _ (Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
      (by exact_mod_cast hb))
  · intro s hs'
    have h := hg'.norm_lap (by norm_num) (by linarith) s
    rw [max_eq_left (mul_le_mul_of_nonpos_left (by linarith : (1:ℝ)/4 ≤ Real.log n) hs'),
      show s.re*(1/4) = s.re/4 by ring] at h
    exact h
  · intro s h
    exact (hg.bound_triple hδ (by linarith : 0 ≤ s.re)).trans (hcrit s h)

end Conjectures.Goldbach.GmxRoughFifthMass.Box
