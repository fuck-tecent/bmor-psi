import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.Kernel

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

/-- Block transform of a continuous function `g` over `[a, b]`. -/
def blockT (g : ℝ → ℂ) (a b τ : ℝ) : ℂ :=
  ∫ t in a..b, g t * Complex.exp (I * (t : ℂ) * (τ : ℂ))

/-- Truncated autocorrelation of `g` over `[a, b]`. -/
def autoC (g : ℝ → ℂ) (a b r : ℝ) : ℂ :=
  ∫ t in a..b, g t * (starRingEnd ℂ) (Set.indicator (Set.Ioc a b) g (t - r))

/-! ### Auxiliary lemmas -/

/-- The oscillating factor has norm one. -/
theorem BF_norm_exp (x y : ℝ) : ‖Complex.exp (I * (x : ℂ) * (y : ℂ))‖ = 1 := by
  have h : I * (x : ℂ) * (y : ℂ) = ((x * y : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- A continuous function is bounded on a compact interval; the truncation is dominated
by a constant times the indicator of the interval. -/
theorem BF_exists_bound {g : ℝ → ℂ} (hg : Continuous g) (a b : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ t ∈ Set.Icc a b, ‖g t‖ ≤ A) ∧
      (∀ t, ‖Set.indicator (Set.Ioc a b) g t‖ ≤ Set.indicator (Set.Ioc a b) (fun _ => A) t) ∧
      (∀ t, ‖Set.indicator (Set.Ioc a b) g t‖ ≤ A) := by
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Set.Icc a b))
  have hC0 : ∀ t ∈ Set.Icc a b, ‖g t‖ ≤ max C 0 :=
    fun t ht => (hC t ht).trans (le_max_left _ _)
  refine ⟨max C 0, le_max_right _ _, hC0, fun t => ?_, fun t => ?_⟩
  · by_cases ht : t ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      exact hC0 t (Set.Ioc_subset_Icc_self ht)
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, norm_zero]
  · by_cases ht : t ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem ht]
      exact hC0 t (Set.Ioc_subset_Icc_self ht)
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact le_max_right _ _

theorem BF_ind_integrable (a b A : ℝ) :
    Integrable (Set.indicator (Set.Ioc a b) (fun _ : ℝ => A)) :=
  (integrableOn_const (measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc

/-- The block transform as an integral over the whole line. -/
theorem BF_blockT_eq (g : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) (τ : ℝ) :
    blockT g a b τ =
      ∫ t : ℝ, Set.indicator (Set.Ioc a b) g t * Complex.exp (I * (t : ℂ) * (τ : ℂ)) := by
  unfold blockT
  rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  beta_reduce
  by_cases ht : t ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]

/-- The autocorrelation as an integral over the whole line. -/
theorem BF_autoC_eq (g : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) (r : ℝ) :
    autoC g a b r =
      ∫ t : ℝ, Set.indicator (Set.Ioc a b) g t *
        (starRingEnd ℂ) (Set.indicator (Set.Ioc a b) g (t - r)) := by
  unfold autoC
  rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  beta_reduce
  by_cases ht : t ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]

/-- The block transform is continuous in the frequency variable. -/
theorem BF_blockT_continuous {g : ℝ → ℂ} (hg : Continuous g) (a b : ℝ) :
    Continuous (blockT g a b) := by
  have hc : Continuous (Function.uncurry fun (τ : ℝ) (t : ℝ) =>
      g t * Complex.exp (I * (t : ℂ) * (τ : ℂ))) := by
    have : Continuous (fun p : ℝ × ℝ => g p.2 * Complex.exp (I * (p.2 : ℂ) * (p.1 : ℂ))) := by
      fun_prop
    exact this
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc a b

/-- The squared norm of a Fourier-type integral as a double integral. -/
theorem BF_normsq (f : ℝ → ℂ) (τ : ℝ) :
    ((‖∫ t : ℝ, f t * Complex.exp (I * (t : ℂ) * (τ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, (f p.1 * Complex.exp (I * (p.1 : ℂ) * (τ : ℂ))) *
        (starRingEnd ℂ) (f p.2 * Complex.exp (I * (p.2 : ℂ) * (τ : ℂ)))
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have h := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun t : ℝ => f t * Complex.exp (I * (t : ℂ) * (τ : ℂ)))
    (fun t : ℝ => (starRingEnd ℂ) (f t * Complex.exp (I * (t : ℂ) * (τ : ℂ))))
  rw [integral_conj, Complex.mul_conj'] at h
  rw [Complex.ofReal_pow]
  exact h.symm

/-- Pointwise algebra for the integrand after the first exchange of integrals. -/
theorem BF_pointwise (c1 c2 : ℂ) (t t' τ₀ v : ℝ) (P : ℂ) :
    P * ((c1 * Complex.exp (I * (t : ℂ) * ((τ₀ + v : ℝ) : ℂ))) *
        (starRingEnd ℂ) (c2 * Complex.exp (I * (t' : ℂ) * ((τ₀ + v : ℝ) : ℂ)))) =
      (c1 * (starRingEnd ℂ) c2 * Complex.exp (I * ((t - t' : ℝ) : ℂ) * (τ₀ : ℂ))) *
        (P * Complex.exp (I * ((t - t' : ℝ) : ℂ) * (v : ℂ))) := by
  have h1 : (starRingEnd ℂ) (Complex.exp (I * (t' : ℂ) * ((τ₀ + v : ℝ) : ℂ))) =
      Complex.exp (-(I * (t' : ℂ) * ((τ₀ + v : ℝ) : ℂ))) := by
    rw [← Complex.exp_conj]
    congr 1
    rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    ring
  have h2 : Complex.exp (I * (t : ℂ) * ((τ₀ + v : ℝ) : ℂ)) *
        Complex.exp (-(I * (t' : ℂ) * ((τ₀ + v : ℝ) : ℂ))) =
      Complex.exp (I * ((t - t' : ℝ) : ℂ) * (τ₀ : ℂ)) *
        Complex.exp (I * ((t - t' : ℝ) : ℂ) * (v : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [map_mul, h1]
  calc P * (c1 * Complex.exp (I * (t : ℂ) * ((τ₀ + v : ℝ) : ℂ)) *
          ((starRingEnd ℂ) c2 * Complex.exp (-(I * (t' : ℂ) * ((τ₀ + v : ℝ) : ℂ)))))
      = P * c1 * (starRingEnd ℂ) c2 * (Complex.exp (I * (t : ℂ) * ((τ₀ + v : ℝ) : ℂ)) *
          Complex.exp (-(I * (t' : ℂ) * ((τ₀ + v : ℝ) : ℂ)))) := by ring
    _ = (c1 * (starRingEnd ℂ) c2 * Complex.exp (I * ((t - t' : ℝ) : ℂ) * (τ₀ : ℂ))) *
        (P * Complex.exp (I * ((t - t' : ℝ) : ℂ) * (v : ℂ))) := by
      rw [h2]
      ring

/-- Integrability on the triple product, for the first exchange of integrals. -/
theorem BF_G_integrable {M : ℝ} (hM : 0 < M) {f : ℝ → ℂ} (hf : Measurable f) {ind : ℝ → ℝ}
    (hind : Integrable ind) (hfi : ∀ t, ‖f t‖ ≤ ind t) (τ₀ : ℝ) :
    Integrable (fun q : ℝ × (ℝ × ℝ) => (PhiK M q.1 : ℂ) *
      ((f q.2.1 * Complex.exp (I * (q.2.1 : ℂ) * ((τ₀ + q.1 : ℝ) : ℂ))) *
        (starRingEnd ℂ) (f q.2.2 * Complex.exp (I * (q.2.2 : ℂ) * ((τ₀ + q.1 : ℝ) : ℂ)))))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) => PhiK M q.1 * (ind q.2.1 * ind q.2.2))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (PhiK_integrable hM).mul_prod (hind.mul_prod hind)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
  · apply Measurable.aestronglyMeasurable
    have h0 : Measurable (fun q : ℝ × (ℝ × ℝ) => (PhiK M q.1 : ℂ)) :=
      (Complex.continuous_ofReal.comp ((PhiK_continuous hM).comp continuous_fst)).measurable
    have h1 : Measurable (fun q : ℝ × (ℝ × ℝ) => f q.2.1) :=
      hf.comp (measurable_fst.comp measurable_snd)
    have h2 : Measurable (fun q : ℝ × (ℝ × ℝ) => f q.2.2) :=
      hf.comp (measurable_snd.comp measurable_snd)
    have h3 : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        Complex.exp (I * (q.2.1 : ℂ) * ((τ₀ + q.1 : ℝ) : ℂ))) :=
      (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) =>
        Complex.exp (I * (q.2.1 : ℂ) * ((τ₀ + q.1 : ℝ) : ℂ))).measurable
    have h4 : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        Complex.exp (I * (q.2.2 : ℂ) * ((τ₀ + q.1 : ℝ) : ℂ))) :=
      (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) =>
        Complex.exp (I * (q.2.2 : ℂ) * ((τ₀ + q.1 : ℝ) : ℂ))).measurable
    exact h0.mul ((h1.mul h3).mul (Complex.continuous_conj.measurable.comp (h2.mul h4)))
  · rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul, norm_mul, BF_norm_exp, BF_norm_exp,
      mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (PhiK_nonneg hM _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hfi _) (hfi _) (norm_nonneg _) ((norm_nonneg _).trans (hfi _)))
      (PhiK_nonneg hM _)

/-- Integrability on the plane after the inner integral has been evaluated. -/
theorem BF_H_integrable {M : ℝ} (hM : 0 < M) {f : ℝ → ℂ} (hf : Measurable f) {ind : ℝ → ℝ}
    (hind : Integrable ind) (hfi : ∀ t, ‖f t‖ ≤ ind t) (τ₀ : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      (f p.1 * (starRingEnd ℂ) (f p.2) * Complex.exp (I * ((p.1 - p.2 : ℝ) : ℂ) * (τ₀ : ℂ))) *
        (2 * (Real.pi : ℂ) * phiM M ((p.1 - p.2 : ℝ) : ℂ)))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hdom : Integrable (fun p : ℝ × ℝ => ind p.1 * (2 * Real.pi * ind p.2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hind.mul_prod (hind.const_mul (2 * Real.pi))
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · apply Measurable.aestronglyMeasurable
    have h1 : Measurable (fun p : ℝ × ℝ => phiM M ((p.1 - p.2 : ℝ) : ℂ)) := by
      have he : (fun p : ℝ × ℝ => phiM M ((p.1 - p.2 : ℝ) : ℂ)) =
          fun p : ℝ × ℝ => ((phiR M (p.1 - p.2) : ℝ) : ℂ) := by
        funext p
        exact phiM_ofReal hM _
      rw [he]
      exact (Complex.continuous_ofReal.comp
        ((phiR_continuous hM).comp (continuous_fst.sub continuous_snd))).measurable
    have h2 : Measurable (fun p : ℝ × ℝ =>
        Complex.exp (I * ((p.1 - p.2 : ℝ) : ℂ) * (τ₀ : ℂ))) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ =>
        Complex.exp (I * ((p.1 - p.2 : ℝ) : ℂ) * (τ₀ : ℂ))).measurable
    have h3 : Measurable (fun p : ℝ × ℝ => f p.1) := hf.comp measurable_fst
    have h4 : Measurable (fun p : ℝ × ℝ => (starRingEnd ℂ) (f p.2)) :=
      Complex.continuous_conj.measurable.comp (hf.comp measurable_snd)
    exact ((h3.mul h4).mul h2).mul (measurable_const.mul h1)
  · have hphi : ‖phiM M ((p.1 - p.2 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [phiM_ofReal hM, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (phiR_nonneg hM _)]
      exact phiR_le_one hM _
    have h2pi : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
      have : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hi1 : 0 ≤ ind p.1 := (norm_nonneg _).trans (hfi p.1)
    have hi2 : 0 ≤ ind p.2 := (norm_nonneg _).trans (hfi p.2)
    rw [norm_mul, norm_mul, norm_mul, BF_norm_exp, mul_one, Complex.norm_conj,
      norm_mul (2 * (Real.pi : ℂ)), h2pi]
    calc ‖f p.1‖ * ‖f p.2‖ * (2 * Real.pi * ‖phiM M ((p.1 - p.2 : ℝ) : ℂ)‖)
        ≤ ind p.1 * ind p.2 * (2 * Real.pi * 1) := by
          refine mul_le_mul (mul_le_mul (hfi _) (hfi _) (norm_nonneg _) hi1) ?_
            (by positivity) (mul_nonneg hi1 hi2)
          exact mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = ind p.1 * (2 * Real.pi * ind p.2) := by ring

/-- Integrability on the plane after the translation, used for the last exchange of
integrals and for the integrability of the autocorrelation side. -/
theorem BF_K_integrable {M : ℝ} (hM : 0 < M) {f : ℝ → ℂ} (hf : Measurable f) {ind : ℝ → ℝ}
    (hind : Integrable ind) {A : ℝ} (hfi : ∀ t, ‖f t‖ ≤ ind t) (hfA : ∀ t, ‖f t‖ ≤ A)
    (τ₀ : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      (phiM M (p.2 : ℂ) * Complex.exp (I * (p.2 : ℂ) * (τ₀ : ℂ))) *
        (f p.1 * (starRingEnd ℂ) (f (p.1 - p.2))))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hphi : Integrable (phiR M) := by
    have h := phiR_moment_integrable (M := M) (a := 0) hM (by norm_num) (by norm_num)
    simpa using h
  have hdom : Integrable (fun p : ℝ × ℝ => ind p.1 * (A * phiR M p.2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hind.mul_prod (hphi.const_mul A)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · apply Measurable.aestronglyMeasurable
    have h1 : Measurable (fun p : ℝ × ℝ => phiM M (p.2 : ℂ)) := by
      have he : (fun p : ℝ × ℝ => phiM M (p.2 : ℂ)) =
          fun p : ℝ × ℝ => ((phiR M p.2 : ℝ) : ℂ) := by
        funext p
        exact phiM_ofReal hM _
      rw [he]
      exact (Complex.continuous_ofReal.comp
        ((phiR_continuous hM).comp continuous_snd)).measurable
    have h2 : Measurable (fun p : ℝ × ℝ => Complex.exp (I * (p.2 : ℂ) * (τ₀ : ℂ))) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ =>
        Complex.exp (I * (p.2 : ℂ) * (τ₀ : ℂ))).measurable
    have h3 : Measurable (fun p : ℝ × ℝ => f p.1) := hf.comp measurable_fst
    have h4 : Measurable (fun p : ℝ × ℝ => (starRingEnd ℂ) (f (p.1 - p.2))) :=
      Complex.continuous_conj.measurable.comp (hf.comp (measurable_fst.sub measurable_snd))
    exact (h1.mul h2).mul (h3.mul h4)
  · have hi1 : 0 ≤ ind p.1 := (norm_nonneg _).trans (hfi p.1)
    rw [norm_mul, norm_mul, norm_mul, BF_norm_exp, mul_one, Complex.norm_conj,
      phiM_ofReal hM, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (phiR_nonneg hM _)]
    calc phiR M p.2 * (‖f p.1‖ * ‖f (p.1 - p.2)‖)
        ≤ phiR M p.2 * (ind p.1 * A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hfi _) (hfA _) (norm_nonneg _) hi1)
            (phiR_nonneg hM _)
      _ = ind p.1 * (A * phiR M p.2) := by ring

/-- The core identity for a bounded measurable function dominated by an integrable one. -/
theorem BF_core {M : ℝ} (hM : 0 < M) {f : ℝ → ℂ} (hf : Measurable f) {ind : ℝ → ℝ}
    (hind : Integrable ind) {A : ℝ} (hfi : ∀ t, ‖f t‖ ≤ ind t) (hfA : ∀ t, ‖f t‖ ≤ A)
    (τ₀ : ℝ) :
    ∫ v : ℝ, (PhiK M v : ℂ) *
        ((‖∫ t : ℝ, f t * Complex.exp (I * (t : ℂ) * ((τ₀ + v : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * ∫ r : ℝ, phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ)) *
        ∫ t : ℝ, f t * (starRingEnd ℂ) (f (t - r)) := by
  have hK := BF_K_integrable hM hf hind hfi hfA τ₀
  have hE : ∀ t : ℝ,
      ∫ t' : ℝ, (f t * (starRingEnd ℂ) (f t') *
          Complex.exp (I * ((t - t' : ℝ) : ℂ) * (τ₀ : ℂ))) *
          (2 * (Real.pi : ℂ) * phiM M ((t - t' : ℝ) : ℂ)) =
        ∫ r : ℝ, 2 * (Real.pi : ℂ) *
          ((phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ))) *
            (f t * (starRingEnd ℂ) (f (t - r)))) := by
    intro t
    refine (integral_sub_left_eq_self (fun t' : ℝ => (f t * (starRingEnd ℂ) (f t') *
          Complex.exp (I * ((t - t' : ℝ) : ℂ) * (τ₀ : ℂ))) *
          (2 * (Real.pi : ℂ) * phiM M ((t - t' : ℝ) : ℂ))) volume t).symm.trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only [sub_sub_cancel]
    ring
  calc ∫ v : ℝ, (PhiK M v : ℂ) *
        ((‖∫ t : ℝ, f t * Complex.exp (I * (t : ℂ) * ((τ₀ + v : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ)
      = ∫ v : ℝ, ∫ p : ℝ × ℝ, (PhiK M v : ℂ) *
          ((f p.1 * Complex.exp (I * (p.1 : ℂ) * ((τ₀ + v : ℝ) : ℂ))) *
            (starRingEnd ℂ) (f p.2 * Complex.exp (I * (p.2 : ℂ) * ((τ₀ + v : ℝ) : ℂ))))
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        beta_reduce
        rw [BF_normsq f (τ₀ + v)]
        exact (integral_const_mul _ _).symm
    _ = ∫ p : ℝ × ℝ, (∫ v : ℝ, (PhiK M v : ℂ) *
          ((f p.1 * Complex.exp (I * (p.1 : ℂ) * ((τ₀ + v : ℝ) : ℂ))) *
            (starRingEnd ℂ) (f p.2 * Complex.exp (I * (p.2 : ℂ) * ((τ₀ + v : ℝ) : ℂ)))))
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
        integral_integral_swap (BF_G_integrable hM hf hind hfi τ₀)
    _ = ∫ p : ℝ × ℝ, (f p.1 * (starRingEnd ℂ) (f p.2) *
            Complex.exp (I * ((p.1 - p.2 : ℝ) : ℂ) * (τ₀ : ℂ))) *
          (2 * (Real.pi : ℂ) * phiM M ((p.1 - p.2 : ℝ) : ℂ))
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        beta_reduce
        simp only [BF_pointwise]
        rw [integral_const_mul, PhiK_fourier hM]
    _ = ∫ t : ℝ, ∫ t' : ℝ, (f t * (starRingEnd ℂ) (f t') *
            Complex.exp (I * ((t - t' : ℝ) : ℂ) * (τ₀ : ℂ))) *
          (2 * (Real.pi : ℂ) * phiM M ((t - t' : ℝ) : ℂ)) :=
        integral_prod _ (BF_H_integrable hM hf hind hfi τ₀)
    _ = ∫ t : ℝ, ∫ r : ℝ, 2 * (Real.pi : ℂ) *
          ((phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ))) *
            (f t * (starRingEnd ℂ) (f (t - r)))) :=
        integral_congr_ae (Filter.Eventually.of_forall hE)
    _ = ∫ r : ℝ, ∫ t : ℝ, 2 * (Real.pi : ℂ) *
          ((phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ))) *
            (f t * (starRingEnd ℂ) (f (t - r)))) :=
        integral_integral_swap (hK.const_mul (2 * (Real.pi : ℂ)))
    _ = ∫ r : ℝ, 2 * (Real.pi : ℂ) *
          (phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ)) *
            ∫ t : ℝ, f t * (starRingEnd ℂ) (f (t - r))) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
        beta_reduce
        rw [integral_const_mul, integral_const_mul]
    _ = 2 * (Real.pi : ℂ) * ∫ r : ℝ, phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ)) *
          ∫ t : ℝ, f t * (starRingEnd ℂ) (f (t - r)) := integral_const_mul _ _

/-! ### Main statements -/

theorem window_integrable {M : ℝ} (hM : 0 < M) {g : ℝ → ℂ} (hg : Continuous g) {a b : ℝ}
    (hab : a ≤ b) (τ₀ : ℝ) :
    Integrable fun v : ℝ => PhiK M v * ‖blockT g a b (τ₀ + v)‖ ^ 2 := by
  obtain ⟨A, hA0, hA, -, -⟩ := BF_exists_bound hg a b
  have hB : ∀ τ : ℝ, ‖blockT g a b τ‖ ≤ A * |b - a| := by
    intro τ
    unfold blockT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le hab] at ht
    rw [norm_mul, BF_norm_exp, mul_one]
    exact hA t (Set.Ioc_subset_Icc_self ht)
  have hcont : Continuous (fun v : ℝ => PhiK M v * ‖blockT g a b (τ₀ + v)‖ ^ 2) :=
    (PhiK_continuous hM).mul
      ((((BF_blockT_continuous hg a b).comp (continuous_const.add continuous_id)).norm).pow 2)
  refine ((PhiK_integrable hM).mul_const ((A * |b - a|) ^ 2)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (PhiK_nonneg hM v), norm_pow, norm_norm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB _) 2)
    (PhiK_nonneg hM v)

theorem autoC_integrable {M : ℝ} (hM : 0 < M) {g : ℝ → ℂ} (hg : Continuous g) {a b : ℝ}
    (hab : a ≤ b) (τ₀ : ℝ) :
    Integrable fun r : ℝ =>
      phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ)) * autoC g a b r := by
  obtain ⟨A, hA0, -, hA, hA'⟩ := BF_exists_bound hg a b
  have hf : Measurable (Set.indicator (Set.Ioc a b) g) :=
    hg.measurable.indicator measurableSet_Ioc
  have hK := BF_K_integrable hM hf (BF_ind_integrable a b A) hA hA' τ₀
  refine hK.integral_prod_right.congr (Filter.Eventually.of_forall fun r => ?_)
  dsimp only
  rw [integral_const_mul, BF_autoC_eq g hab]

/-- Positivity identity: the windowed mean square of the block transform equals the
autocorrelation tested against `phi_M`. -/
theorem window_identity {M : ℝ} (hM : 0 < M) {g : ℝ → ℂ} (hg : Continuous g) {a b : ℝ}
    (hab : a ≤ b) (τ₀ : ℝ) :
    ((∫ v : ℝ, PhiK M v * ‖blockT g a b (τ₀ + v)‖ ^ 2 : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * ∫ r : ℝ,
        phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ)) * autoC g a b r := by
  obtain ⟨A, hA0, -, hA, hA'⟩ := BF_exists_bound hg a b
  have hf : Measurable (Set.indicator (Set.Ioc a b) g) :=
    hg.measurable.indicator measurableSet_Ioc
  have hcore := BF_core hM hf (BF_ind_integrable a b A) hA hA' τ₀
  calc ((∫ v : ℝ, PhiK M v * ‖blockT g a b (τ₀ + v)‖ ^ 2 : ℝ) : ℂ)
      = ∫ v : ℝ, ((PhiK M v * ‖blockT g a b (τ₀ + v)‖ ^ 2 : ℝ) : ℂ) :=
        integral_complex_ofReal.symm
    _ = ∫ v : ℝ, (PhiK M v : ℂ) *
          ((‖∫ t : ℝ, Set.indicator (Set.Ioc a b) g t *
            Complex.exp (I * (t : ℂ) * ((τ₀ + v : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        beta_reduce
        rw [Complex.ofReal_mul, BF_blockT_eq g hab]
    _ = 2 * (Real.pi : ℂ) * ∫ r : ℝ, phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ)) *
          ∫ t : ℝ, Set.indicator (Set.Ioc a b) g t *
            (starRingEnd ℂ) (Set.indicator (Set.Ioc a b) g (t - r)) := hcore
    _ = 2 * (Real.pi : ℂ) * ∫ r : ℝ,
          phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ)) * autoC g a b r := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
        beta_reduce
        rw [BF_autoC_eq g hab]

end

end GouLegendre
