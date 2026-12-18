import Mathlib
open MeasureTheory FourierTransform Real
open scoped ComplexInnerProductSpace SchwartzMap ContDiff ComplexConjugate
noncomputable section
namespace CosKernel

private lemma compat {f : ℝ → ℂ} (hi : Integrable f) (h : MemLp f 2) :
    (𝓕 (h.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] (𝓕 f : ℝ → ℂ) := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (h.toLp f))).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hcg
  have hcp : HasCompactSupport (Complex.ofRealCLM ∘ g) := hcg.comp_left rfl
  have hsm : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let u := hcp.toSchwartzMap hsm
  have hf : (∫ x, 𝓕 (u : ℝ → ℂ) x * f x) = ∫ x, u x * 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) continuous_fourierChar continuous_inner
      (u.integrable (μ := volume)) hi
  calc
    _ = (Lp.toTemperedDistribution (𝓕 (h.toLp f))) u := by simp [u]
    _ = ∫ x, 𝓕 (u : ℝ → ℂ) x * f x := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h.coeFn_toLp] with x hx
      rw [hx]
      rfl
    _ = _ := by rw [hf]; simp [u]

private lemma parseval {f g : ℝ → ℂ} (fi : Integrable f) (gi : Integrable g)
    (fm : MemLp f 2) (gm : MemLp g 2) :
    Integrable (fun x => 𝓕 f x * conj (𝓕 g x)) ∧
    (∫ x, 𝓕 f x * conj (𝓕 g x)) = ∫ x, f x * conj (g x) := by
  have h : (fun x => ⟪(𝓕 (gm.toLp g)) x, (𝓕 (fm.toLp f)) x⟫) =ᵐ[volume]
      (fun x => 𝓕 f x * conj (𝓕 g x)) := by
    filter_upwards [compat fi fm, compat gi gm] with x hx hy
    rw [hx, hy, RCLike.inner_apply]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) _ _).congr h, ?_⟩
  rw [← integral_congr_ae h, ← L2.inner_def, Lp.inner_fourier_eq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fm.coeFn_toLp, gm.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply]


open Set

private def K (r x : ℝ) := (1-Real.cos (r*x))/r^2
private def box (x : ℝ) := (Ioc 0 |x|).indicator (fun _ => (1:ℂ))

private lemma box_sq (x w : ℝ) (hw : w ≠ 0) :
    ‖𝓕 (box x) w‖^2 = 2 * K (2*π*w) x := by
  let r := 2*π*w
  let c : ℂ := ↑(-r)*Complex.I
  have hr : r ≠ 0 := by unfold r; positivity
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast neg_ne_zero.mpr hr) Complex.I_ne_zero
  have eq : 𝓕 (box x) w = ∫ t in (0:ℝ)..|x|, Complex.exp (c * t) := by
    rw [Real.fourier_real_eq_integral_exp_smul, intervalIntegral.integral_of_le (abs_nonneg _),
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    by_cases h : t ∈ Ioc (0:ℝ) |x|
    · simp only [box, indicator_of_mem h, smul_eq_mul, mul_one]
      congr 1
      unfold c r
      push_cast
      ring
    · simp [box,h]
  rw [eq, integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    norm_div, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  have ce : c * ↑|x| = ↑(-r*|x|)*Complex.I := by unfold c; push_cast; ring
  have cn : ‖c‖^2 = r^2 := by simp [c,sq_abs]
  have co : cos (-r*|x|) = cos (r*x) := by
    rcases le_total x 0 with hx | hx
    · rw [abs_of_nonpos hx, neg_mul_neg]
    · rw [abs_of_nonneg hx, neg_mul, cos_neg]
  rw [ce, cn, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  simp only [map_one, mul_one, Complex.exp_re, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, add_zero, exp_zero, one_mul, co]
  change _ = 2 * ((1-cos (r*x))/r^2)
  ring

private lemma kernel (x : ℝ) : Integrable (fun r => K r x) ∧
    (∫ r, K r x) = π*|x| := by
  have hi : Integrable (box x) := (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (by simp))
  have hm : MemLp (box x) 2 := memLp_indicator_const _ measurableSet_Ioc.nullMeasurableSet _
    (Or.inr (by simp))
  obtain ⟨hi',he⟩ := parseval hi hi hm hm
  have ee : (fun w => RCLike.re (𝓕 (box x) w * conj (𝓕 (box x) w))) =ᵐ[volume]
      fun w : ℝ => 2 * K (2*π*w) x := by
    filter_upwards [show ∀ᵐ w : ℝ, w ≠ 0 from ae_iff.mpr (by simp)] with w hw
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, box_sq x w hw]
    rfl
  have bb : (fun t => box x t * conj (box x t)) = box x := by
    funext t
    by_cases h : t ∈ Ioc (0:ℝ) |x| <;> simp [box,h]
  rw [bb] at he
  have val : (∫ t, box x t) = (|x|:ℝ) := by
    rw [box,integral_indicator measurableSet_Ioc,setIntegral_const]
    simp [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [val] at he
  have hh := integral_re hi'
  rw [integral_congr_ae ee, he, integral_const_mul,
      Measure.integral_comp_mul_left (fun r => K r x) (2*π), abs_of_pos (by positivity),
      smul_eq_mul] at hh
  change 2*((2*π)⁻¹ * ∫ r, K r x) = |x| at hh
  constructor
  · apply (integrable_comp_mul_left_iff (fun r => K r x) (by positivity : 2*π ≠ 0)).mp
    have ii := (hi'.re.congr ee).div_const 2
    simpa using ii
  · field_simp at hh
    linarith

private lemma pair (x y : ℝ) :
    Integrable (fun z : ℝ × ℝ => K z.1 x * K z.2 y) ∧
    (∫ z : ℝ × ℝ, K z.1 x * K z.2 y) = π^2 * |x*y| := by
  refine ⟨(kernel x).1.mul_prod (kernel y).1, ?_⟩
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul (fun r => K r x) (fun r => K r y), (kernel x).2, (kernel y).2, abs_mul]
  ring

private lemma kn (r x : ℝ) : 0 ≤ K r x :=
  div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg _)

end CosKernel
open CosKernel

theorem Conjectures.TriangleLogSaving.Am53 : (open MeasureTheory in
open scoped Classical in
∀ (a b : ℝ → ℝ) (w : ℝ → ℂ),
Measurable a → Measurable b → Measurable w → (∀ t, ‖w t‖ ≤ 1) →
let I := Set.Icc (0:ℝ) 1
IntegrableOn (fun t => a t * b t) I →
let K := fun r x : ℝ => (1-Real.cos (r*x))/r^2
let F := fun p : ℝ × ℝ => ∫ t in I, w t * ((K p.1 (a t)*K p.2 (b t):ℝ):ℂ)
Integrable F ∧ (∫ p, F p) =
 (Real.pi:ℂ)^2 * ∫ t in I, w t * (|a t*b t|:ℝ)) := by
  intro a b w ha hb hw hbound I hab K₀ F
  let G := fun (p : ℝ × ℝ) (t : ℝ) => w t * ((K p.1 (a t)*K p.2 (b t):ℝ):ℂ)
  let μ := volume.restrict I
  have mg : Measurable (Function.uncurry G) := by
    unfold Function.uncurry G K
    fun_prop
  have ig : Integrable (Function.uncurry G) (volume.prod μ) := by
    apply (integrable_prod_iff' mg.aestronglyMeasurable).mpr
    constructor
    · exact Filter.Eventually.of_forall fun t =>
        (pair (a t) (b t)).1.ofReal.const_mul (w t)
    · have hval (t : ℝ) : (∫ p : ℝ × ℝ, ‖G p t‖) = ‖w t‖ * (π^2 * |a t*b t|) := by
        rw [← (pair (a t) (b t)).2, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with p
        unfold G
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (kn _ _) (kn _ _))]
      change Integrable (fun t => ∫ p, ‖G p t‖) μ
      simp_rw [hval]
      apply (hab.abs.const_mul (π^2)).bdd_mul hw.norm.aestronglyMeasurable (c := 1)
      exact Filter.Eventually.of_forall fun t => by simpa using hbound t
  refine ⟨ig.integral_prod_left, ?_⟩
  change (∫ p, ∫ t, G p t ∂μ) = _
  rw [integral_integral_swap ig, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold G
  rw [integral_const_mul, integral_complex_ofReal, (pair (a t) (b t)).2,
    Complex.ofReal_mul (π^2), Complex.ofReal_pow]
  ring
