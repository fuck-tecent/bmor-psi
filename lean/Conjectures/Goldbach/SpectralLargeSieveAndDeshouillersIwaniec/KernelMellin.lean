import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.GammaFactor

/-!
# The unfolding kernel K_s (bilinear_norms.md, A.2 second form, A.3a, elementary bounds)

* `kint`, `Kker`: the kernel in the second form of Prop. A.2 (the blueprint form).
* `integrable_kint`: absolute convergence on (0, oo) x R for Re s > 1/2, xi >= 0.
* `Kker_zero`: K_s(0) = A(s) (A.3a), via the closed form of int (1+u^2)^(-c) du.
* `Kker_differentiableOn`: holomorphy in s on Re s > 1/2 (K5).
* `norm_Kker_le`, `norm_Kker_sub_A_le`: elementary bounds by absolute values.
-/

namespace DISoft

open Complex MeasureTheory Set Filter Topology

noncomputable section

/-- The integrand of K_s (second form of A.2). -/
def kint (s : ℂ) (ξ y u : ℝ) : ℂ :=
  (y : ℂ) * (Real.exp (-2 * Real.pi * y) : ℂ) * ((1 + u ^ 2 : ℝ) : ℂ) ^ (-s) *
    Complex.exp (-2 * Real.pi * I * y * u) *
    Complex.exp (-2 * Real.pi * I * ξ / ((y : ℂ) * (u + I)))

/-- The kernel K_s(xi) (bilinear_norms.md, Prop. A.2, second form). -/
def Kker (s : ℂ) (ξ : ℝ) : ℂ := ∫ y in Ioi (0 : ℝ), ∫ u : ℝ, kint s ξ y u

/-- The measure on (0, oo) x R used for the double integral. -/
abbrev μK : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod volume

lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := by positivity

lemma u_add_I_ne_zero (u : ℝ) : (u : ℂ) + I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

/-- The phase of the last factor: -2 pi i xi/(y(u+i)) has real part -2 pi xi/(y(1+u^2)). -/
lemma phase_eq (ξ y u : ℝ) (hy : y ≠ 0) :
    -2 * (Real.pi : ℂ) * I * ξ / ((y : ℂ) * (u + I)) =
      ((-2 * Real.pi * ξ / (y * (1 + u ^ 2)) : ℝ) : ℂ) +
        ((-2 * Real.pi * ξ * u / (y * (1 + u ^ 2)) : ℝ) : ℂ) * I := by
  have h1 : (y : ℂ) * (u + I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy) (u_add_I_ne_zero u)
  have h2 : ((1 + u ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (one_add_sq_pos u).ne'
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy
  rw [div_eq_iff h1]
  push_cast at h2 ⊢
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma phase_re (ξ y u : ℝ) (hy : y ≠ 0) :
    (-2 * (Real.pi : ℂ) * I * ξ / ((y : ℂ) * (u + I))).re = -2 * Real.pi * ξ / (y * (1 + u ^ 2)) := by
  rw [phase_eq ξ y u hy, add_re, Complex.re_ofReal_mul, I_re, mul_zero, add_zero, ofReal_re]

lemma norm_kint (s : ℂ) (ξ y u : ℝ) (hy : 0 < y) :
    ‖kint s ξ y u‖ = y * Real.exp (-2 * Real.pi * y) * (1 + u ^ 2) ^ (-s.re) *
      Real.exp (-2 * Real.pi * ξ / (y * (1 + u ^ 2))) := by
  unfold kint
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
    phase_re ξ y u hy.ne', Complex.norm_cpow_eq_rpow_re_of_pos (one_add_sq_pos u)]
  have e1 : (-2 * (Real.pi : ℂ) * I * y * u).re = 0 := by simp
  rw [e1, Real.exp_zero, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hy, abs_of_pos (Real.exp_pos _), neg_re]

lemma norm_kint_le (s : ℂ) {ξ : ℝ} (hξ : 0 ≤ ξ) (y u : ℝ) (hy : 0 < y) :
    ‖kint s ξ y u‖ ≤ y * Real.exp (-2 * Real.pi * y) * (1 + u ^ 2) ^ (-s.re) := by
  rw [norm_kint s ξ y u hy]
  have h : Real.exp (-2 * Real.pi * ξ / (y * (1 + u ^ 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 2 * Real.pi * ξ / (y * (1 + u ^ 2)) := by
      have := one_add_sq_pos u
      positivity
    have e : -2 * Real.pi * ξ / (y * (1 + u ^ 2)) = -(2 * Real.pi * ξ / (y * (1 + u ^ 2))) := by
      ring
    linarith
  have h0 : 0 ≤ y * Real.exp (-2 * Real.pi * y) * (1 + u ^ 2) ^ (-s.re) := by
    have := one_add_sq_pos u
    positivity
  calc _ ≤ y * Real.exp (-2 * Real.pi * y) * (1 + u ^ 2) ^ (-s.re) * 1 :=
        mul_le_mul_of_nonneg_left h h0
    _ = _ := mul_one _

lemma integrableOn_y_exp :
    IntegrableOn (fun y : ℝ => y * Real.exp (-2 * Real.pi * y)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 2 * Real.pi)
    (by norm_num) one_pos (by positivity)
  refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one]
  ring_nf

lemma integrable_one_add_sq_rpow {σ : ℝ} (hσ : 1 / 2 < σ) :
    Integrable (fun u : ℝ => (1 + u ^ 2) ^ (-σ)) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 * σ)
    (by simp; linarith)
  refine h.congr (Eventually.of_forall (fun u => ?_))
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  ring

lemma integrable_majorant {σ : ℝ} (hσ : 1 / 2 < σ) :
    Integrable (fun p : ℝ × ℝ => p.1 * Real.exp (-2 * Real.pi * p.1) * (1 + p.2 ^ 2) ^ (-σ)) μK :=
  Integrable.mul_prod (f := fun y : ℝ => y * Real.exp (-2 * Real.pi * y))
    (g := fun u : ℝ => (1 + u ^ 2) ^ (-σ)) integrableOn_y_exp (integrable_one_add_sq_rpow hσ)

lemma measurable_kint (s : ℂ) (ξ : ℝ) : Measurable (fun p : ℝ × ℝ => kint s ξ p.1 p.2) := by
  unfold kint
  fun_prop

lemma ae_pos_fst : ∀ᵐ p ∂μK, 0 < p.1 := by
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)]
  exact (ae_restrict_mem measurableSet_Ioi).mono (fun y hy => Eventually.of_forall (fun _ => hy))

theorem integrable_kint {s : ℂ} (hs : 1 / 2 < s.re) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Integrable (fun p : ℝ × ℝ => kint s ξ p.1 p.2) μK := by
  refine (integrable_majorant hs).mono' (measurable_kint s ξ).aestronglyMeasurable ?_
  exact ae_pos_fst.mono (fun p hp => norm_kint_le s hξ p.1 p.2 hp)

/-- The kernel as an integral over the product measure. -/
theorem Kker_eq_prod {s : ℂ} (hs : 1 / 2 < s.re) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Kker s ξ = ∫ p, kint s ξ p.1 p.2 ∂μK := by
  rw [integral_prod _ (integrable_kint hs hξ)]
  rfl

/-! ## The integral J(c) = int (1+u^2)^(-c) du = sqrt(pi) Gamma(c-1/2)/Gamma(c) -/

/-- J(c) = int_R (1+u^2)^(-c) du. -/
def Jc (c : ℂ) : ℂ := ∫ u : ℝ, ((1 + u ^ 2 : ℝ) : ℂ) ^ (-c)

lemma norm_one_add_sq_cpow (c : ℂ) (u : ℝ) :
    ‖((1 + u ^ 2 : ℝ) : ℂ) ^ (-c)‖ = (1 + u ^ 2) ^ (-c.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (one_add_sq_pos u), neg_re]

lemma integrable_one_add_sq_cpow {c : ℂ} (hc : 1 / 2 < c.re) :
    Integrable (fun u : ℝ => ((1 + u ^ 2 : ℝ) : ℂ) ^ (-c)) := by
  refine (integrable_one_add_sq_rpow hc).mono' ?_
    (Eventually.of_forall (fun u => (norm_one_add_sq_cpow c u).le))
  exact (by fun_prop : Measurable (fun u : ℝ => ((1 + u ^ 2 : ℝ) : ℂ) ^ (-c))).aestronglyMeasurable

lemma ofReal_one_div_cpow {r : ℝ} (hr : 0 < r) (c : ℂ) :
    (1 / (r : ℂ)) ^ c = (r : ℂ) ^ (-c) := by
  rw [one_div, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hr.le]; exact
    Real.pi_pos.ne), Complex.cpow_neg]

/-- Gamma(c) r^(-c) = int_0^oo w^(c-1) e^(-r w) dw. -/
lemma gamma_rep {c : ℂ} (hc : 0 < c.re) {r : ℝ} (hr : 0 < r) :
    ∫ w in Ioi (0 : ℝ), (w : ℂ) ^ (c - 1) * Complex.exp (-((r : ℂ) * w)) =
      Complex.Gamma c * (r : ℂ) ^ (-c) := by
  rw [integral_cpow_mul_exp_neg_mul_Ioi hc hr, ofReal_one_div_cpow hr, mul_comm]

/-- The integrand of the Gaussian representation of J. -/
def Gint (c : ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) ^ (c - 1) * Complex.exp (-(((1 + p.2 ^ 2 : ℝ) : ℂ) * p.1))

lemma norm_Gint (c : ℂ) (w u : ℝ) (hw : 0 < w) :
    ‖Gint c (w, u)‖ = w ^ (c.re - 1) * (Real.exp (-w) * Real.exp (-w * u ^ 2)) := by
  unfold Gint
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw, Complex.norm_exp, ← Real.exp_add]
  rw [show -(((1 + u ^ 2 : ℝ) : ℂ) * (w : ℂ)) = ((-((1 + u ^ 2) * w) : ℝ) : ℂ) by push_cast; ring,
    ofReal_re, sub_re, one_re]
  ring_nf

lemma Gint_inner (c : ℂ) (w : ℝ) (hw : 0 < w) :
    ∫ u : ℝ, Gint c (w, u) =
      (Real.sqrt Real.pi : ℂ) * ((w : ℂ) ^ (c - 1 / 2 - 1) * Complex.exp (-((1 : ℝ) * (w : ℂ)))) := by
  have hpt : ∀ u : ℝ, Gint c (w, u) =
      ((w : ℂ) ^ (c - 1) * Complex.exp (-(w : ℂ))) * ((Real.exp (-w * u ^ 2) : ℝ) : ℂ) := by
    intro u
    unfold Gint
    rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_complex_ofReal, integral_gaussian]
  have hw0 : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  have hsq : Real.sqrt (Real.pi / w) = Real.sqrt Real.pi * w ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_div' _ hw.le, Real.rpow_neg hw.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [hsq]
  push_cast
  rw [Complex.ofReal_cpow hw.le]
  have e : (w : ℂ) ^ (c - 1 / 2 - 1) = (w : ℂ) ^ (c - 1) * (w : ℂ) ^ (((-(1 / 2) : ℝ)) : ℂ) := by
    rw [← Complex.cpow_add _ _ hw0]
    congr 1
    push_cast
    ring
  rw [e, one_mul]
  ring

lemma integrable_Gint {c : ℂ} (hc : 1 / 2 < c.re) : Integrable (Gint c) μK := by
  have hmeas : Measurable (Gint c) := by
    unfold Gint
    fun_prop
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  constructor
  · refine (ae_restrict_mem measurableSet_Ioi).mono (fun w hw => ?_)
    have hw : (0 : ℝ) < w := hw
    refine ((integrable_exp_neg_mul_sq hw).const_mul (w ^ (c.re - 1) * Real.exp (-w))).mono'
      (hmeas.comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall (fun u => ?_))
    rw [norm_Gint c w u hw, mul_assoc]
  · have hI : ∀ w : ℝ, 0 < w → ∫ u : ℝ, ‖Gint c (w, u)‖ =
        Real.sqrt Real.pi * (w ^ (c.re - 3 / 2) * Real.exp (-1 * w ^ (1 : ℝ))) := by
      intro w hw
      have hpt : ∀ u : ℝ, ‖Gint c (w, u)‖ = (w ^ (c.re - 1) * Real.exp (-w)) *
          Real.exp (-w * u ^ 2) := by
        intro u; rw [norm_Gint c w u hw]; ring
      simp_rw [hpt]
      rw [integral_const_mul, integral_gaussian, Real.sqrt_div' _ hw.le, Real.rpow_one]
      have h1 : w ^ (c.re - 1) = w ^ (c.re - 3 / 2) * Real.sqrt w := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hw]
        ring_nf
      rw [h1]
      have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
      field_simp
    have hint := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := c.re - 3 / 2) (b := 1)
      (by linarith) one_pos one_pos).const_mul (Real.sqrt Real.pi)
    exact hint.congr ((ae_restrict_mem measurableSet_Ioi).mono
      (fun w (hw : w ∈ Ioi (0 : ℝ)) => (hI w hw).symm))

theorem Jc_eq {c : ℂ} (hc : 1 / 2 < c.re) :
    Complex.Gamma c * Jc c = (Real.sqrt Real.pi : ℂ) * Complex.Gamma (c - 1 / 2) := by
  have hc0 : 0 < c.re := by linarith
  have h1 := integral_prod (Gint c) (integrable_Gint hc)
  have h2 := integral_prod_symm (Gint c) (integrable_Gint hc)
  rw [h1] at h2
  have hL : ∫ w in Ioi (0 : ℝ), ∫ u : ℝ, Gint c (w, u) =
      (Real.sqrt Real.pi : ℂ) * Complex.Gamma (c - 1 / 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun w (hw : w ∈ Ioi (0 : ℝ)) => Gint_inner c w hw),
      integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi (by simp; linarith) one_pos]
    simp
  have hR : ∫ u : ℝ, ∫ w in Ioi (0 : ℝ), Gint c (w, u) = Complex.Gamma c * Jc c := by
    unfold Jc
    rw [← integral_const_mul]
    congr 1
    funext u
    exact gamma_rep hc0 (one_add_sq_pos u)
  rw [← hR, ← hL]
  exact h2.symm

/-! ## K_s(0) = A(s) (A.3a) -/

lemma norm_cexp_neg_mul (c : ℂ) (y : ℝ) :
    ‖Complex.exp (-(c * (y : ℂ)))‖ = Real.exp (-(c.re * y)) := by
  rw [Complex.norm_exp]
  simp

/-- int_0^oo y e^(-c y) dy = 1/c^2 for Re c > 0. -/
lemma integral_mul_cexp {c : ℂ} (hc : 0 < c.re) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) * Complex.exp (-(c * y)) = 1 / c ^ 2 := by
  have hc0 : c ≠ 0 := by intro h; rw [h] at hc; simp at hc
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  set f : ℝ → ℂ := fun y => -((y : ℂ) / c + 1 / c ^ 2) * Complex.exp (-(c * y)) with hf
  have hderiv : ∀ y : ℝ, HasDerivAt f ((y : ℂ) * Complex.exp (-(c * y))) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := by
      simpa using (hasDerivAt_id y).ofReal_comp
    have h2 : HasDerivAt (fun y : ℝ => Complex.exp (-(c * y)))
        (Complex.exp (-(c * y)) * (-(c * 1))) y :=
      ((h1.const_mul c).neg).cexp
    have h4 : HasDerivAt (fun y : ℝ => -((y : ℂ) / c + 1 / c ^ 2)) (-(1 / c)) y :=
      ((h1.div_const c).add_const (1 / c ^ 2)).fun_neg
    have h3 := h4.fun_mul h2
    convert h3 using 1
    field_simp
    ring
  have hint : IntegrableOn (fun y : ℝ => (y : ℂ) * Complex.exp (-(c * y))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := c.re)
      (by norm_num) one_pos hc
    refine Integrable.mono' h (by fun_prop : Measurable (fun y : ℝ =>
      (y : ℂ) * Complex.exp (-(c * y)))).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono (fun y (hy : 0 < y) => le_of_eq ?_)
    rw [norm_mul, norm_cexp_neg_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
    simp only [Real.rpow_one, neg_mul]
  have htend : Tendsto f atTop (𝓝 0) := by
    have hA := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c.re hc).const_mul (1 / ‖c‖)).add
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c.re hc).const_mul (1 / ‖c‖ ^ 2))
    simp only [mul_zero, add_zero] at hA
    refine squeeze_zero_norm' ?_ hA
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    rw [hf]
    simp only
    rw [norm_mul, norm_neg, norm_cexp_neg_mul, Real.rpow_one, Real.rpow_zero, one_mul]
    have e : ‖(y : ℂ) / c + 1 / c ^ 2‖ ≤ y / ‖c‖ + 1 / ‖c‖ ^ 2 := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy, norm_pow,
        norm_one]
    calc ‖(y : ℂ) / c + 1 / c ^ 2‖ * Real.exp (-(c.re * y))
        ≤ (y / ‖c‖ + 1 / ‖c‖ ^ 2) * Real.exp (-(c.re * y)) :=
          mul_le_mul_of_nonneg_right e (Real.exp_pos _).le
      _ = _ := by ring_nf
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := f) (a := 0) (m := 0)
    (by fun_prop : Continuous f).continuousWithinAt (fun y _ => hderiv y) hint htend
  rw [h, hf]
  simp

lemma one_add_I_mul_ne_zero (u : ℝ) : 1 + I * (u : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

lemma inner_y_integral (s : ℂ) (u : ℝ) :
    ∫ y in Ioi (0 : ℝ), kint s 0 y u =
      ((1 + u ^ 2 : ℝ) : ℂ) ^ (-s) * (1 / (2 * (Real.pi : ℂ) * (1 + I * u)) ^ 2) := by
  set c : ℂ := 2 * (Real.pi : ℂ) * (1 + I * u) with hc
  have hpt : ∀ y : ℝ, kint s 0 y u =
      ((1 + u ^ 2 : ℝ) : ℂ) ^ (-s) * ((y : ℂ) * Complex.exp (-(c * y))) := by
    intro y
    simp only [kint, ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, Complex.ofReal_exp]
    rw [show -(c * (y : ℂ)) = ((-2 * Real.pi * y : ℝ) : ℂ) + (-2 * Real.pi * I * y * u) by
      rw [hc]; push_cast; ring, Complex.exp_add]
    ring
  have hcre : 0 < c.re := by
    rw [hc]
    simp [Real.pi_pos]
  simp_rw [hpt]
  rw [integral_const_mul, integral_mul_cexp hcre]

lemma inv_sq_eq (u : ℝ) :
    1 / (2 * (Real.pi : ℂ) * (1 + I * u)) ^ 2 =
      (1 - I * u) ^ 2 / (4 * (Real.pi : ℂ) ^ 2 * (1 + (u : ℂ) ^ 2) ^ 2) := by
  have h1 := one_add_I_mul_ne_zero u
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hb : (1 + (u : ℂ) ^ 2) ≠ 0 := by
    have := (one_add_sq_pos u).ne'
    exact_mod_cast this
  rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero hpi) h1))
    (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 2 hpi)) (pow_ne_zero 2 hb))]
  linear_combination (4 * (Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 2 * (2 + (u : ℂ) ^ 2 - I ^ 2 * (u : ℂ) ^ 2))
    * I_sq

lemma cpow_neg_add_nat (b s : ℂ) (hb : b ≠ 0) (k : ℕ) :
    b ^ (-(s + k)) = b ^ (-s) / b ^ k := by
  rw [show -(s + k) = -s + (-(k : ℂ)) by ring, Complex.cpow_add _ _ hb, Complex.cpow_neg b (k : ℂ),
    Complex.cpow_natCast, div_eq_mul_inv]

lemma pointwise_K0 (s : ℂ) (u : ℝ) :
    ((1 + u ^ 2 : ℝ) : ℂ) ^ (-s) * (1 / (2 * (Real.pi : ℂ) * (1 + I * u)) ^ 2) =
      (1 / (4 * (Real.pi : ℂ) ^ 2)) * (2 * ((1 + u ^ 2 : ℝ) : ℂ) ^ (-(s + 2)) -
        ((1 + u ^ 2 : ℝ) : ℂ) ^ (-(s + 1)) - 2 * I * u * ((1 + u ^ 2 : ℝ) : ℂ) ^ (-(s + 2))) := by
  have hb : ((1 + u ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (one_add_sq_pos u).ne'
  have e2 := cpow_neg_add_nat (((1 + u ^ 2 : ℝ) : ℂ)) s hb 2
  have e1 := cpow_neg_add_nat (((1 + u ^ 2 : ℝ) : ℂ)) s hb 1
  simp only [Nat.cast_one, Nat.cast_ofNat] at e1 e2
  rw [e1, e2, inv_sq_eq, pow_one]
  set P := ((1 + u ^ 2 : ℝ) : ℂ) ^ (-s)
  have hb' : (1 + (u : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hb
  have hb1 : P / ((1 + u ^ 2 : ℝ) : ℂ) = P * (1 + (u : ℂ) ^ 2) / (1 + (u : ℂ) ^ 2) ^ 2 := by
    push_cast
    field_simp
  rw [hb1]
  push_cast
  simp only [div_eq_mul_inv, mul_inv, one_mul]
  set B := ((1 + (u : ℂ) ^ 2) ^ 2)⁻¹
  linear_combination (P * (4 : ℂ)⁻¹ * ((Real.pi : ℂ) ^ 2)⁻¹ * B * (u : ℂ) ^ 2) * I_sq

lemma integral_odd_vanish (s : ℂ) :
    ∫ u : ℝ, (u : ℂ) * ((1 + u ^ 2 : ℝ) : ℂ) ^ (-(s + 2)) = 0 := by
  have h := integral_neg_eq_self (fun u : ℝ => (u : ℂ) * ((1 + u ^ 2 : ℝ) : ℂ) ^ (-(s + 2))) volume
  simp only [ofReal_neg, neg_sq, neg_mul, integral_neg] at h
  have h2 : (2 : ℂ) * ∫ u : ℝ, (u : ℂ) * ((1 + u ^ 2 : ℝ) : ℂ) ^ (-(s + 2)) = 0 := by
    linear_combination -h
  simpa using h2

lemma integrable_u_mul {s : ℂ} (hs : 1 / 2 < s.re) :
    Integrable (fun u : ℝ => (u : ℂ) * ((1 + u ^ 2 : ℝ) : ℂ) ^ (-(s + 2))) := by
  have h := integrable_one_add_sq_rpow (σ := s.re + 1) (by linarith)
  refine h.mono' (by fun_prop : Measurable (fun u : ℝ =>
    (u : ℂ) * ((1 + u ^ 2 : ℝ) : ℂ) ^ (-(s + 2)))).aestronglyMeasurable
    (Eventually.of_forall (fun u => ?_))
  rw [norm_mul, norm_one_add_sq_cpow, Complex.norm_real, Real.norm_eq_abs]
  have hb := one_add_sq_pos u
  have hu : |u| ≤ 1 + u ^ 2 := by
    rcases le_or_gt |u| 1 with h1 | h1
    · nlinarith [abs_nonneg u]
    · nlinarith [sq_abs u]
  have e : (1 + u ^ 2) ^ (-(s + 2).re) = (1 + u ^ 2) ^ (-1 : ℝ) * (1 + u ^ 2) ^ (-(s.re + 1)) := by
    rw [← Real.rpow_add hb]
    congr 1
    simp
    ring
  rw [e, Real.rpow_neg_one]
  calc |u| * ((1 + u ^ 2)⁻¹ * (1 + u ^ 2) ^ (-(s.re + 1)))
      ≤ (1 + u ^ 2) * ((1 + u ^ 2)⁻¹ * (1 + u ^ 2) ^ (-(s.re + 1))) :=
        mul_le_mul_of_nonneg_right hu (by positivity)
    _ = (1 + u ^ 2) ^ (-(s.re + 1)) := by field_simp

lemma Jc_combination {s : ℂ} (hs : 1 / 2 < s.re) :
    (1 / (4 * (Real.pi : ℂ) ^ 2)) * (2 * Jc (s + 2) - Jc (s + 1)) = A s := by
  have hs0 : 0 < s.re := by linarith
  have hsn : s ≠ 0 := by intro h; rw [h] at hs0; simp at hs0
  have hs1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hsh : s + 1 / 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hH : Complex.Gamma (s + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hq : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hF : (2 : ℂ) ^ (1 - 2 * s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have j2 := Jc_eq (c := s + 2) (by simp; linarith)
  have j1 := Jc_eq (c := s + 1) (by simp; linarith)
  have r5 : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one _ hsn
  have r6 : Complex.Gamma (s + 2) = (s + 1) * (s * Complex.Gamma s) := by
    rw [show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one _ hs1, r5]
  have r4 : Complex.Gamma (s + 2 - 1 / 2) = (s + 1 / 2) * Complex.Gamma (s + 1 / 2) := by
    rw [show s + 2 - 1 / 2 = (s + 1 / 2) + 1 by ring]
    exact Complex.Gamma_add_one _ hsh
  have r3 : s + 1 - 1 / 2 = s + 1 / 2 := by ring
  rw [r6, r4] at j2
  rw [r5, r3] at j1
  have hJ2 : Jc (s + 2) = ((Real.sqrt Real.pi : ℝ) : ℂ) * ((s + 1 / 2) * Complex.Gamma (s + 1 / 2)) /
      ((s + 1) * (s * Complex.Gamma s)) := by
    rw [eq_div_iff (mul_ne_zero hs1 (mul_ne_zero hsn hG)), ← j2]; ring
  have hJ1 : Jc (s + 1) = ((Real.sqrt Real.pi : ℝ) : ℂ) * Complex.Gamma (s + 1 / 2) /
      (s * Complex.Gamma s) := by
    rw [eq_div_iff (mul_ne_zero hsn hG), ← j1]; ring
  have r1 : Complex.Gamma (2 * s + 1) = 2 * s * Complex.Gamma (2 * s) :=
    Complex.Gamma_add_one _ (mul_ne_zero two_ne_zero hsn)
  have r2 := Complex.Gamma_mul_Gamma_add_half s
  have hD : Complex.Gamma (2 * s) = Complex.Gamma s * Complex.Gamma (s + 1 / 2) /
      ((2 : ℂ) ^ (1 - 2 * s) * ((Real.sqrt Real.pi : ℝ) : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero hF hq), r2]; ring
  have r7 : (2 : ℂ) ^ (2 * s + 2) * 2 ^ (1 - 2 * s) = 8 := by
    rw [← Complex.cpow_add _ _ two_ne_zero,
      show 2 * s + 2 + (1 - 2 * s) = ((3 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
    norm_num
  have hE : (2 : ℂ) ^ (2 * s + 2) = 8 / (2 : ℂ) ^ (1 - 2 * s) := by
    rw [eq_div_iff hF, r7]
  have hpi : (Real.pi : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  unfold A
  rw [hJ2, hJ1, r1, hD, hE, r6, hpi]
  field_simp
  ring

/-- (K2) K_s(0) = A(s) for Re s > 1/2 (bilinear_norms.md, A.3a). -/
theorem Kker_zero {s : ℂ} (hs : 1 / 2 < s.re) : Kker s 0 = A s := by
  rw [Kker_eq_prod hs le_rfl, integral_prod_symm _ (integrable_kint hs le_rfl)]
  simp only
  simp_rw [inner_y_integral, pointwise_K0]
  have i2 := integrable_one_add_sq_cpow (c := s + 2) (by simp; linarith)
  have i1 := integrable_one_add_sq_cpow (c := s + 1) (by simp; linarith)
  have i3 := integrable_u_mul hs
  have hA : Integrable (fun u : ℝ => 2 * ((1 + u ^ 2 : ℝ) : ℂ) ^ (-(s + 2)) -
      ((1 + u ^ 2 : ℝ) : ℂ) ^ (-(s + 1))) := (i2.const_mul 2).sub i1
  have hB : Integrable (fun u : ℝ => 2 * I * (u : ℂ) * ((1 + u ^ 2 : ℝ) : ℂ) ^ (-(s + 2))) := by
    simp_rw [mul_assoc (2 * I)]
    exact i3.const_mul _
  rw [integral_const_mul, integral_sub hA hB, integral_sub (i2.const_mul 2) i1,
    integral_const_mul]
  have e : ∫ u : ℝ, 2 * I * (u : ℂ) * ((1 + u ^ 2 : ℝ) : ℂ) ^ (-(s + 2)) = 0 := by
    simp_rw [mul_assoc (2 * I)]
    rw [integral_const_mul, integral_odd_vanish, mul_zero]
  rw [e, sub_zero]
  exact Jc_combination hs

/-! ## Holomorphy in s (K5) -/

lemma hasDerivAt_kint (s : ℂ) (ξ y u : ℝ) :
    HasDerivAt (fun s => kint s ξ y u) (-((Real.log (1 + u ^ 2) : ℝ) : ℂ) * kint s ξ y u) s := by
  have hb : ((1 + u ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (one_add_sq_pos u).ne'
  have h1 : HasDerivAt (fun s : ℂ => ((1 + u ^ 2 : ℝ) : ℂ) ^ (-s))
      (((1 + u ^ 2 : ℝ) : ℂ) ^ (-s) * Complex.log ((1 + u ^ 2 : ℝ) : ℂ) * (-1)) s :=
    (hasDerivAt_neg s).const_cpow (Or.inl hb)
  have h2 := ((h1.const_mul ((y : ℂ) * (Real.exp (-2 * Real.pi * y) : ℂ))).mul_const
    (Complex.exp (-2 * Real.pi * I * y * u))).mul_const
    (Complex.exp (-2 * Real.pi * I * ξ / ((y : ℂ) * (u + I))))
  unfold kint
  convert h2 using 1
  rw [← Complex.ofReal_log (one_add_sq_pos u).le]
  ring

lemma norm_log_mul_kint_le (s : ℂ) {ξ : ℝ} (hξ : 0 ≤ ξ) (y u : ℝ) (hy : 0 < y) {σ1 : ℝ}
    (hσ : σ1 ≤ s.re) :
    ‖-((Real.log (1 + u ^ 2) : ℝ) : ℂ) * kint s ξ y u‖ ≤
      Real.log (1 + u ^ 2) * (y * Real.exp (-2 * Real.pi * y) * (1 + u ^ 2) ^ (-σ1)) := by
  have hb := one_add_sq_pos u
  have hlog : 0 ≤ Real.log (1 + u ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg u])
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  refine mul_le_mul_of_nonneg_left ((norm_kint_le s hξ y u hy).trans ?_) hlog
  have : (1 + u ^ 2) ^ (-s.re) ≤ (1 + u ^ 2) ^ (-σ1) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) (by linarith)
  have h0 : 0 ≤ y * Real.exp (-2 * Real.pi * y) := by positivity
  exact mul_le_mul_of_nonneg_left this h0

lemma integrable_log_majorant {σ1 : ℝ} (hσ : 1 / 2 < σ1) :
    Integrable (fun p : ℝ × ℝ => Real.log (1 + p.2 ^ 2) *
      (p.1 * Real.exp (-2 * Real.pi * p.1) * (1 + p.2 ^ 2) ^ (-σ1))) μK := by
  set κ : ℝ := (σ1 - 1 / 2) / 2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hM := (integrable_majorant (σ := σ1 - κ) (by rw [hκ]; linarith)).const_mul (1 / κ)
  refine hM.mono' (by fun_prop) ?_
  refine ae_pos_fst.mono (fun p hp => ?_)
  have hb := one_add_sq_pos p.2
  have hlog : 0 ≤ Real.log (1 + p.2 ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg p.2])
  have h0 : 0 ≤ p.1 * Real.exp (-2 * Real.pi * p.1) * (1 + p.2 ^ 2) ^ (-σ1) := by
    have := hp.le; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlog h0)]
  have hl := Real.log_le_rpow_div hb.le hκ0
  have e : (1 + p.2 ^ 2) ^ κ * (1 + p.2 ^ 2) ^ (-σ1) = (1 + p.2 ^ 2) ^ (-(σ1 - κ)) := by
    rw [← Real.rpow_add hb]; ring_nf
  calc Real.log (1 + p.2 ^ 2) * (p.1 * Real.exp (-2 * Real.pi * p.1) * (1 + p.2 ^ 2) ^ (-σ1))
      ≤ (1 + p.2 ^ 2) ^ κ / κ * (p.1 * Real.exp (-2 * Real.pi * p.1) * (1 + p.2 ^ 2) ^ (-σ1)) :=
        mul_le_mul_of_nonneg_right hl h0
    _ = 1 / κ * (p.1 * Real.exp (-2 * Real.pi * p.1) *
          ((1 + p.2 ^ 2) ^ κ * (1 + p.2 ^ 2) ^ (-σ1))) := by ring
    _ = _ := by rw [e]

lemma isOpen_re_gt_half : IsOpen {s : ℂ | 1 / 2 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem Kker_hasDerivAt {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    HasDerivAt (fun s => Kker s ξ)
      (∫ p, -((Real.log (1 + p.2 ^ 2) : ℝ) : ℂ) * kint s₀ ξ p.1 p.2 ∂μK) s₀ := by
  set ε : ℝ := (s₀.re - 1 / 2) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hball : Metric.ball s₀ ε ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hε0
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μK)
    (F := fun s p => kint s ξ p.1 p.2)
    (F' := fun s p => -((Real.log (1 + p.2 ^ 2) : ℝ) : ℂ) * kint s ξ p.1 p.2)
    (bound := fun p => Real.log (1 + p.2 ^ 2) *
      (p.1 * Real.exp (-2 * Real.pi * p.1) * (1 + p.2 ^ 2) ^ (-(s₀.re - ε))))
    hball (Eventually.of_forall (fun s => (measurable_kint s ξ).aestronglyMeasurable))
    (integrable_kint hs₀ hξ)
    ((by fun_prop : Measurable (fun p : ℝ × ℝ => ((Real.log (1 + p.2 ^ 2) : ℝ) : ℂ))).neg.mul
      (measurable_kint s₀ ξ)).aestronglyMeasurable
    (ae_pos_fst.mono (fun p hp s hs => by
      refine norm_log_mul_kint_le s hξ p.1 p.2 hp ?_
      have h1 : dist s s₀ < ε := hs
      rw [Complex.dist_eq] at h1
      have h2 := Complex.abs_re_le_norm (s - s₀)
      rw [sub_re] at h2
      have h3 := neg_abs_le (s.re - s₀.re)
      linarith))
    (integrable_log_majorant (by rw [hε]; linarith))
    (Eventually.of_forall (fun p s _ => hasDerivAt_kint s ξ p.1 p.2))
  refine key.2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_re_gt_half.mem_nhds hs₀] with s hs
  exact Kker_eq_prod hs hξ

/-- (K5) s -> K_s(xi) is holomorphic on Re s > 1/2, for every xi >= 0. -/
theorem Kker_differentiableOn {ξ : ℝ} (hξ : 0 ≤ ξ) :
    DifferentiableOn ℂ (fun s => Kker s ξ) {s : ℂ | 1 / 2 < s.re} :=
  fun _ hs => (Kker_hasDerivAt hs hξ).differentiableAt.differentiableWithinAt

/-! ## Elementary bounds (K5) -/

/-- |K_s(xi)| <= (int_0^oo y e^(-2 pi y) dy) (int (1+u^2)^(-sigma) du), uniformly in xi >= 0 and t. -/
theorem norm_Kker_le {s : ℂ} (hs : 1 / 2 < s.re) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ‖Kker s ξ‖ ≤ (∫ y in Ioi (0 : ℝ), y * Real.exp (-2 * Real.pi * y)) *
      ∫ u : ℝ, (1 + u ^ 2) ^ (-s.re) := by
  rw [Kker_eq_prod hs hξ, ← integral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume)
    (fun y : ℝ => y * Real.exp (-2 * Real.pi * y)) (fun u : ℝ => (1 + u ^ 2) ^ (-s.re))]
  exact norm_integral_le_of_norm_le (integrable_majorant hs)
    (ae_pos_fst.mono (fun p hp => norm_kint_le s hξ p.1 p.2 hp))

lemma norm_cexp_sub_one_le {z : ℂ} (hz : z.re ≤ 0) : ‖Complex.exp z - 1‖ ≤ ‖z‖ := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := Complex.exp) (C := 1)
    (s := {w : ℂ | w.re ≤ 0}) (fun w _ => Complex.differentiableAt_exp)
    (fun w hw => by
      rw [Complex.deriv_exp, Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hw)
    (convex_halfSpace_re_le 0) (x := 0) (y := z) (by simp) hz
  simpa using h

lemma kint_sub (s : ℂ) (ξ y u : ℝ) :
    kint s ξ y u - kint s 0 y u =
      kint s 0 y u * (Complex.exp (-2 * Real.pi * I * ξ / ((y : ℂ) * (u + I))) - 1) := by
  simp only [kint, ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
  ring

lemma norm_phase_le (ξ y u : ℝ) (hξ : 0 ≤ ξ) (hy : 0 < y) :
    ‖-2 * (Real.pi : ℂ) * I * ξ / ((y : ℂ) * (u + I))‖ =
      2 * Real.pi * ξ / (y * Real.sqrt (1 + u ^ 2)) := by
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hy, abs_of_nonneg hξ, abs_of_pos Real.pi_pos,
    show (u : ℂ) + I = (u : ℂ) + (1 : ℝ) * I by simp, Complex.norm_add_mul_I]
  norm_num
  ring_nf

lemma norm_kint_sub_le (s : ℂ) (hs : 1 / 2 ≤ s.re) {ξ : ℝ} (hξ : 0 ≤ ξ) (y u : ℝ) (hy : 0 < y) :
    ‖kint s ξ y u - kint s 0 y u‖ ≤
      2 * Real.pi * ξ * (Real.exp (-2 * Real.pi * y) * (1 + u ^ 2)⁻¹) := by
  have hb := one_add_sq_pos u
  rw [kint_sub, norm_mul, norm_kint s 0 y u hy]
  have hz : (-2 * (Real.pi : ℂ) * I * ξ / ((y : ℂ) * (u + I))).re ≤ 0 := by
    rw [phase_re ξ y u hy.ne']
    have : 0 ≤ 2 * Real.pi * ξ / (y * (1 + u ^ 2)) := by positivity
    have e : -2 * Real.pi * ξ / (y * (1 + u ^ 2)) = -(2 * Real.pi * ξ / (y * (1 + u ^ 2))) := by ring
    linarith
  have h1 := (norm_cexp_sub_one_le hz).trans (le_of_eq (norm_phase_le ξ y u hξ hy))
  have hsq : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr hb
  have hr : (1 + u ^ 2) ^ (-s.re) ≤ (Real.sqrt (1 + u ^ 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hb.le]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) (by linarith)
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one]
  have hss : Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + u ^ 2) = 1 + u ^ 2 :=
    Real.mul_self_sqrt hb.le
  calc y * Real.exp (-2 * Real.pi * y) * (1 + u ^ 2) ^ (-s.re) *
        ‖Complex.exp (-2 * (Real.pi : ℂ) * I * ξ / ((y : ℂ) * (u + I))) - 1‖
      ≤ y * Real.exp (-2 * Real.pi * y) * (Real.sqrt (1 + u ^ 2))⁻¹ *
          (2 * Real.pi * ξ / (y * Real.sqrt (1 + u ^ 2))) := by
        gcongr
    _ = 2 * Real.pi * ξ * (Real.exp (-2 * Real.pi * y) *
          (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + u ^ 2))⁻¹) := by
        field_simp
    _ = _ := by rw [hss]

lemma integral_exp_neg_two_pi :
    ∫ y in Ioi (0 : ℝ), Real.exp (-2 * Real.pi * y) = 1 / (2 * Real.pi) := by
  have h := integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x)) 0 (b := 2 * Real.pi)
    (by positivity)
  simp only [mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one] at h
  rw [← one_div] at h
  rw [← h]
  congr 1
  funext y
  ring_nf

/-- |K_s(xi) - A(s)| <= pi xi for Re s > 1/2, xi >= 0 (uniform in s; idea3_check.md (E1)). -/
theorem norm_Kker_sub_A_le {s : ℂ} (hs : 1 / 2 < s.re) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ‖Kker s ξ - A s‖ ≤ Real.pi * ξ := by
  rw [← Kker_zero hs, Kker_eq_prod hs hξ, Kker_eq_prod hs le_rfl,
    ← integral_sub (integrable_kint hs hξ) (integrable_kint hs le_rfl)]
  have hI : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * Real.pi * p.1) * (1 + p.2 ^ 2)⁻¹) μK :=
    Integrable.mul_prod (f := fun y : ℝ => Real.exp (-2 * Real.pi * y))
      (g := fun u : ℝ => (1 + u ^ 2)⁻¹)
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0) integrable_inv_one_add_sq
  refine (norm_integral_le_of_norm_le (hI.const_mul (2 * Real.pi * ξ))
    (ae_pos_fst.mono (fun p hp => norm_kint_sub_le s hs.le hξ p.1 p.2 hp))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume)
    (fun y : ℝ => Real.exp (-2 * Real.pi * y)) (fun u : ℝ => (1 + u ^ 2)⁻¹),
    integral_exp_neg_two_pi, integral_univ_inv_one_add_sq]
  field_simp

end

end DISoft
