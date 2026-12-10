import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Resolvent

/-!
# Scalar estimates of Step 5 (assembly Section 3)

For `s = 1/2 + δ + i t` put `lamT δ t = s (1 - s) = 1/4 - (δ + i t)^2`.

* Lemma 3.1 (`slitDist_lamT`): the distance of `lamT δ t` to `[1/4, oo)` is `2 δ |t|` for
  `δ <= |t|` and `δ^2 + t^2` for `|t| < δ` (referee report 2, issue 1: the bound
  `1/(δ^2+t^2)` is only valid for `|t| <= δ`).
* Lemma 3.4 (`integral_inv_norm_sub_lamT_le`): `sup_{μ >= 1/4} ∫_ℝ dt / |μ - lamT δ t| <= π/δ`.
  Proof: with `μ = 1/4 + r^2`, `|μ - lamT|^2 = P Q`, `P = δ^2+(t-r)^2`, `Q = δ^2+(t+r)^2`;
  AM-GM gives `1/sqrt(P Q) <= (1/P + 1/Q)/2`, and `∫ dt/P = ∫ dt/Q = π/δ`.
* `frozen_weight_le`, `frozen_weight_hK`: the form consumed by `norm_integral_inner_res_le`.
* The weight integrals (diff) `integral_abs_div_slitDist_le` and (far) `integral_far_le`.
-/

namespace DISoft.SR

open Complex MeasureTheory

/-- `lamT δ t = s (1 - s)` for `s = 1/2 + δ + i t`. -/
noncomputable def lamT (δ t : ℝ) : ℂ := 1 / 4 - ((δ : ℂ) + t * Complex.I) ^ 2

theorem lamT_eq (δ t : ℝ) :
    lamT δ t = (1/2 + δ + t * Complex.I) * (1 - (1/2 + δ + t * Complex.I)) := by
  unfold lamT
  ring

lemma lamT_decomp (δ t : ℝ) :
    lamT δ t = ((1/4 - δ ^ 2 + t ^ 2 : ℝ) : ℂ) + ((-2 * δ * t : ℝ) : ℂ) * I := by
  unfold lamT
  push_cast
  linear_combination (-(t : ℂ) ^ 2) * I_sq

lemma lamT_re (δ t : ℝ) : (lamT δ t).re = 1/4 - δ ^ 2 + t ^ 2 := by
  rw [lamT_decomp, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
    mul_zero, add_zero]

lemma lamT_im (δ t : ℝ) : (lamT δ t).im = -2 * δ * t := by
  rw [lamT_decomp, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
    mul_one, zero_add]

theorem slit_four_fifths : slit (1 / (4/5 : ℝ) - 1) = slit (1 / 4) := by
  norm_num

lemma lamT_mem_slit_of_ne {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) : lamT δ t ∈ slit (1 / 4) := by
  show (lamT δ t).im ≠ 0 ∨ (lamT δ t).re < 1 / 4
  by_cases ht : t = 0
  · right
    rw [lamT_re, ht]
    have : 0 < δ ^ 2 := by positivity
    linarith
  · left
    rw [lamT_im]
    intro h
    have h2 : δ * t = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hδ h3
    · exact ht h3

lemma mul_one_sub_eq_lamT (s : ℂ) : s * (1 - s) = lamT (s.re - 1/2) s.im := by
  have e : ((s.re - 1/2 : ℝ) : ℂ) + (s.im : ℂ) * I = s - 1/2 := by
    push_cast
    linear_combination Complex.re_add_im s
  unfold lamT
  rw [e]
  ring

theorem lam_mem_slit {s : ℂ} (hs : s.re ≠ 1/2) : s * (1 - s) ∈ slit (1 / 4) := by
  rw [mul_one_sub_eq_lamT]
  exact lamT_mem_slit_of_ne (sub_ne_zero.mpr hs) _

theorem lamT_mem_slit {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : lamT δ t ∈ slit (1 / 4) :=
  lamT_mem_slit_of_ne hδ.ne' t

theorem lamT_mem_slit_four_fifths {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    lamT δ t ∈ slit (1 / (4/5 : ℝ) - 1) := by
  rw [slit_four_fifths]
  exact lamT_mem_slit hδ t

theorem continuous_lamT (δ : ℝ) : Continuous (lamT δ) := by
  unfold lamT
  fun_prop

lemma abs_neg_two_mul (δ t : ℝ) (hδ : 0 < δ) : |-2 * δ * t| = 2 * δ * |t| := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonpos (by nlinarith)]
    ring
  · rw [abs_of_nonpos h, abs_of_nonneg (by nlinarith)]
    ring

/-- Lemma 3.1 (distance formula). -/
theorem slitDist_lamT {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    slitDist (1 / 4) (lamT δ t) = if δ ≤ |t| then 2 * δ * |t| else δ ^ 2 + t ^ 2 := by
  unfold slitDist
  rw [lamT_re]
  by_cases h : δ ≤ |t|
  · have h1 : δ ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ hδ.le h 2
    rw [if_pos (by linarith), if_pos h, lamT_im, abs_neg_two_mul δ t hδ]
  · push Not at h
    have h1 : t ^ 2 < δ ^ 2 := by
      rw [← sq_abs t]
      exact pow_lt_pow_left₀ h (abs_nonneg t) (by norm_num)
    rw [if_neg (by linarith), if_neg (by linarith)]
    have e : lamT δ t - ((1 / 4 : ℝ) : ℂ) = -(((δ : ℂ) + t * I) ^ 2) := by
      unfold lamT
      push_cast
      ring
    rw [e, norm_neg, Complex.norm_pow, Complex.sq_norm, Complex.normSq_add_mul_I]

theorem sq_le_slitDist_lam {s : ℂ} (hs : 1/2 < s.re) :
    (s.re - 1/2) ^ 2 ≤ slitDist (1 / 4) (s * (1 - s)) := by
  have hδ : 0 < s.re - 1/2 := by linarith
  rw [mul_one_sub_eq_lamT, slitDist_lamT hδ]
  split_ifs with h
  · nlinarith
  · nlinarith [sq_nonneg s.im]

lemma norm_sub_lamT_pos {δ : ℝ} (hδ : 0 < δ) {μ : ℝ} (hμ : 1/4 ≤ μ) (t : ℝ) :
    0 < ‖(μ : ℂ) - lamT δ t‖ :=
  lt_of_lt_of_le (slitDist_pos (lamT_mem_slit hδ t)) (slitDist_le hμ _)

lemma continuous_norm_sub_lamT (δ μ : ℝ) : Continuous fun t : ℝ => ‖(μ : ℂ) - lamT δ t‖ :=
  continuous_norm.comp (continuous_const.sub (continuous_lamT δ))

lemma norm_sub_lamT_sq (δ t μ : ℝ) :
    ‖(μ : ℂ) - lamT δ t‖ ^ 2 = (μ - 1/4 + δ ^ 2 - t ^ 2) ^ 2 + (2 * δ * t) ^ 2 := by
  have e : (μ : ℂ) - lamT δ t
      = ((μ - 1/4 + δ ^ 2 - t ^ 2 : ℝ) : ℂ) + ((2 * δ * t : ℝ) : ℂ) * I := by
    unfold lamT
    push_cast
    linear_combination ((t : ℂ) ^ 2) * I_sq
  rw [e, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- Pointwise AM-GM bound behind Lemma 3.4. -/
lemma inv_norm_sub_lamT_le {δ : ℝ} (hδ : 0 < δ) {μ : ℝ} (hμ : 1/4 ≤ μ) (t : ℝ) :
    1 / ‖(μ : ℂ) - lamT δ t‖ ≤
      (1 / (δ ^ 2 + (t - Real.sqrt (μ - 1/4)) ^ 2) +
        1 / (δ ^ 2 + (t + Real.sqrt (μ - 1/4)) ^ 2)) / 2 := by
  set r := Real.sqrt (μ - 1/4) with hr_def
  have hr : r ^ 2 = μ - 1/4 := Real.sq_sqrt (by linarith)
  set n := ‖(μ : ℂ) - lamT δ t‖ with hn_def
  have hn : 0 < n := norm_sub_lamT_pos hδ hμ t
  set P := δ ^ 2 + (t - r) ^ 2 with hP_def
  set Q := δ ^ 2 + (t + r) ^ 2 with hQ_def
  have hP : 0 < P := by positivity
  have hQ : 0 < Q := by positivity
  have hn2 : n ^ 2 = P * Q := by
    rw [hn_def, norm_sub_lamT_sq, hP_def, hQ_def]
    linear_combination (-((μ - 1/4) + r ^ 2 + 2 * δ ^ 2 - 2 * t ^ 2)) * hr
  have h2 : 2 * n ≤ P + Q := by
    by_contra hc
    push Not at hc
    have := mul_lt_mul'' hc hc (by positivity) (by positivity)
    nlinarith [sq_nonneg (P - Q)]
  have e : (1 / P + 1 / Q) / 2 = (P + Q) / (2 * (P * Q)) := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ hn (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h2 hn.le]

lemma integrable_inv_sq_shift {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    Integrable (fun t : ℝ => 1 / (δ ^ 2 + (t - r) ^ 2)) := by
  have e : (fun t : ℝ => 1 / (δ ^ 2 + (t - r) ^ 2))
      = fun t => (δ ^ 2)⁻¹ * (1 + ((t - r) / δ) ^ 2)⁻¹ := by
    funext t
    field_simp
  rw [e]
  exact ((integrable_inv_one_add_sq.comp_div hδ.ne').comp_sub_right r).const_mul _

lemma integral_inv_sq_shift {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    ∫ t : ℝ, 1 / (δ ^ 2 + (t - r) ^ 2) = Real.pi / δ := by
  calc ∫ t : ℝ, 1 / (δ ^ 2 + (t - r) ^ 2)
      = ∫ t : ℝ, (δ ^ 2)⁻¹ * (1 + ((t - r) / δ) ^ 2)⁻¹ := by
        congr 1
        funext t
        field_simp
    _ = (δ ^ 2)⁻¹ * ∫ t : ℝ, (1 + ((t - r) / δ) ^ 2)⁻¹ := integral_const_mul _ _
    _ = (δ ^ 2)⁻¹ * ∫ u : ℝ, (1 + (u / δ) ^ 2)⁻¹ := by
        rw [integral_sub_right_eq_self (fun u : ℝ => (1 + (u / δ) ^ 2)⁻¹) r]
    _ = (δ ^ 2)⁻¹ * (|δ| * Real.pi) := by
        rw [Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) δ,
          integral_univ_inv_one_add_sq, smul_eq_mul]
    _ = Real.pi / δ := by
        rw [abs_of_pos hδ]
        field_simp

/-- Lemma 3.4, integrability. -/
theorem integrable_inv_norm_sub_lamT {δ : ℝ} (hδ : 0 < δ) {μ : ℝ} (hμ : 1/4 ≤ μ) :
    MeasureTheory.Integrable (fun t : ℝ => 1 / ‖(μ : ℂ) - lamT δ t‖) := by
  have h1 := integrable_inv_sq_shift hδ (Real.sqrt (μ - 1/4))
  have h2 := integrable_inv_sq_shift hδ (-Real.sqrt (μ - 1/4))
  simp only [sub_neg_eq_add] at h2
  have hb := (h1.add h2).div_const 2
  have hc : Continuous fun t : ℝ => 1 / ‖(μ : ℂ) - lamT δ t‖ :=
    continuous_const.div (continuous_norm_sub_lamT δ μ)
      (fun t => (norm_sub_lamT_pos hδ hμ t).ne')
  refine hb.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := norm_sub_lamT_pos hδ hμ t; positivity)]
  exact inv_norm_sub_lamT_le hδ hμ t

/-- Lemma 3.4: `∫_ℝ dt / |μ - lamT δ t| <= π/δ` for every `μ >= 1/4`. -/
theorem integral_inv_norm_sub_lamT_le {δ : ℝ} (hδ : 0 < δ) {μ : ℝ} (hμ : 1/4 ≤ μ) :
    ∫ t : ℝ, 1 / ‖(μ : ℂ) - lamT δ t‖ ≤ Real.pi / δ := by
  set r := Real.sqrt (μ - 1/4) with hr
  let A : ℝ → ℝ := fun t => 1 / (δ ^ 2 + (t - r) ^ 2)
  let B : ℝ → ℝ := fun t => 1 / (δ ^ 2 + (t - -r) ^ 2)
  have h1 : Integrable A := integrable_inv_sq_shift hδ r
  have h2 : Integrable B := integrable_inv_sq_shift hδ (-r)
  have i1 : ∫ t, A t = Real.pi / δ := integral_inv_sq_shift hδ r
  have i2 : ∫ t, B t = Real.pi / δ := integral_inv_sq_shift hδ (-r)
  have hAB : Integrable fun t => (A t + B t) / 2 := (h1.add h2).div_const 2
  have hle : ∀ t, 1 / ‖(μ : ℂ) - lamT δ t‖ ≤ (A t + B t) / 2 := by
    intro t
    have := inv_norm_sub_lamT_le hδ hμ t
    simp only [A, B, sub_neg_eq_add]
    exact this
  have hmono : ∫ t : ℝ, 1 / ‖(μ : ℂ) - lamT δ t‖ ≤ ∫ t : ℝ, (A t + B t) / 2 :=
    integral_mono (integrable_inv_norm_sub_lamT hδ hμ) hAB hle
  have hval : ∫ t : ℝ, (A t + B t) / 2 = Real.pi / δ := by
    rw [integral_div, integral_add h1 h2, i1, i2]
    ring
  exact hmono.trans hval.le

/-- Form consumed by `Resolvent.norm_integral_inner_res_le` (hypothesis `hK`). -/
theorem frozen_weight_le {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℂ} (hg : Continuous g) {G : ℝ}
    (hG : ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖g t‖ ≤ G) (μ : ℝ) (hμ : 1/4 ≤ μ) :
    ∫ t in (-1:ℝ)..1, ‖g t‖ / ‖(μ : ℂ) - lamT δ t‖ ≤ G * (Real.pi / δ) := by
  have hG0 : 0 ≤ G := le_trans (norm_nonneg _) (hG 0 ⟨by norm_num, by norm_num⟩)
  have hpos := norm_sub_lamT_pos hδ hμ
  have hcn := continuous_norm_sub_lamT δ μ
  have hint := integrable_inv_norm_sub_lamT hδ hμ
  have hc1 : Continuous fun t : ℝ => ‖g t‖ / ‖(μ : ℂ) - lamT δ t‖ :=
    hg.norm.div hcn (fun t => (hpos t).ne')
  have hc2 : Continuous fun t : ℝ => G * (1 / ‖(μ : ℂ) - lamT δ t‖) :=
    continuous_const.mul (continuous_const.div hcn (fun t => (hpos t).ne'))
  calc ∫ t in (-1:ℝ)..1, ‖g t‖ / ‖(μ : ℂ) - lamT δ t‖
      ≤ ∫ t in (-1:ℝ)..1, G * (1 / ‖(μ : ℂ) - lamT δ t‖) := by
        apply intervalIntegral.integral_mono_on (by norm_num) (hc1.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _)
        intro t ht
        rw [mul_one_div]
        have := hpos t
        gcongr
        exact hG t ht
    _ = G * ∫ t in (-1:ℝ)..1, 1 / ‖(μ : ℂ) - lamT δ t‖ := intervalIntegral.integral_const_mul _ _
    _ ≤ G * ∫ t : ℝ, 1 / ‖(μ : ℂ) - lamT δ t‖ := by
        apply mul_le_mul_of_nonneg_left _ hG0
        rw [intervalIntegral.integral_of_le (by norm_num)]
        apply setIntegral_le_integral hint
        refine Filter.Eventually.of_forall fun t => ?_
        have := hpos t
        simp only [Pi.zero_apply]
        positivity
    _ ≤ G * (Real.pi / δ) := mul_le_mul_of_nonneg_left (integral_inv_norm_sub_lamT_le hδ hμ) hG0

/-- `frozen_weight_le` verbatim in the shape of hypothesis `hK` of
`norm_integral_inner_res_le` with `b = 4/5`, `a = -1`, `c = 1`, `γ = lamT δ`. -/
theorem frozen_weight_hK {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℂ} (hg : Continuous g) {G : ℝ}
    (hG : ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖g t‖ ≤ G) :
    ∀ μ : ℝ, 1 / (4/5 : ℝ) - 1 ≤ μ →
      ∫ t in (-1:ℝ)..1, ‖g t‖ / ‖(μ : ℂ) - lamT δ t‖ ≤ G * (Real.pi / δ) := by
  intro μ hμ
  have hμ' : (1:ℝ) / 4 ≤ μ := by
    have e : (1:ℝ) / (4/5) - 1 = 1 / 4 := by norm_num
    linarith
  exact frozen_weight_le hδ hg hG μ hμ'

lemma continuous_slitDist_lamT (δ : ℝ) :
    Continuous fun t : ℝ => slitDist (1 / 4) (lamT δ t) := by
  have e : (fun t : ℝ => slitDist (1 / 4) (lamT δ t))
      = fun t => Metric.infDist (lamT δ t) ((↑) '' Set.Ici (1 / 4 : ℝ) : Set ℂ) :=
    funext fun t => slitDist_eq_infDist _ _
  rw [e]
  exact (Metric.continuous_infDist_pt _).comp (continuous_lamT δ)

/-- Pointwise: `|t| / dist(lamT δ t, [1/4, oo)) <= 1/(2δ)` (AM-GM `δ^2 + t^2 >= 2 δ |t|`). -/
lemma abs_div_slitDist_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |t| / slitDist (1 / 4) (lamT δ t) ≤ 1 / (2 * δ) := by
  rw [slitDist_lamT hδ]
  split_ifs with h
  · have ht : 0 < |t| := lt_of_lt_of_le hδ h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (|t| - δ), sq_abs t]

/-- The (diff) weight, sharper form: `∫_{-1}^{1} |t| / dist <= 1/δ`. -/
theorem integral_abs_div_slitDist_le_inv {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in (-1:ℝ)..1, |t| / slitDist (1 / 4) (lamT δ t) ≤ 1 / δ := by
  have hb : ‖∫ t in (-1:ℝ)..1, |t| / slitDist (1 / 4) (lamT δ t)‖ ≤ 1 / (2 * δ) * |1 - (-1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    have hd := slitDist_pos (lamT_mem_slit hδ t)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact abs_div_slitDist_le hδ t
  have e : 1 / (2 * δ) * |1 - (-1 : ℝ)| = 1 / δ := by
    rw [show (1 : ℝ) - (-1) = 2 by norm_num, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    field_simp
  rw [e] at hb
  exact le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact hb)

/-- The (diff) weight integral of assembly Section 3.5. -/
theorem integral_abs_div_slitDist_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ t in (-1:ℝ)..1, |t| / slitDist (1 / 4) (lamT δ t) ≤ Real.log 2 + 1 / δ := by
  have := integral_abs_div_slitDist_le_inv hδ
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

lemma far_set_eq : {t : ℝ | 1 < |t|} = (Set.Icc (-1 : ℝ) 1)ᶜ := by
  ext t
  rw [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le]

lemma integral_far_inv_one_add_sq :
    ∫ t in {t : ℝ | 1 < |t|}, (1 + t ^ 2)⁻¹ = Real.pi / 2 := by
  have h := integral_add_compl (μ := volume) (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))
    integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)] at h
  have h2 : ∫ x in (-1 : ℝ)..1, (1 + x ^ 2)⁻¹ = Real.pi / 2 := by
    have := integral_inv_one_add_sq (a := (-1 : ℝ)) (b := 1)
    rw [this, Real.arctan_one, Real.arctan_neg, Real.arctan_one]
    ring
  rw [far_set_eq]
  linarith

/-- The (far) weight integral of assembly Section 3.5. -/
theorem integral_far_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    MeasureTheory.IntegrableOn
        (fun t : ℝ => (1 + |t|) ^ (-(5/2) : ℝ) / slitDist (1 / 4) (lamT δ t)) {t | 1 < |t|} ∧
      ∫ t in {t : ℝ | 1 < |t|}, (1 + |t|) ^ (-(5/2) : ℝ) / slitDist (1 / 4) (lamT δ t)
        ≤ 1 / δ := by
  have hS : MeasurableSet {t : ℝ | 1 < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hh : Integrable fun t : ℝ => (1 + t ^ 2)⁻¹ / (2 * δ) :=
    integrable_inv_one_add_sq.div_const _
  have hFc : Continuous fun t : ℝ => (1 + |t|) ^ (-(5/2) : ℝ) / slitDist (1 / 4) (lamT δ t) := by
    refine Continuous.div ?_ (continuous_slitDist_lamT δ)
      (fun t => (slitDist_pos (lamT_mem_slit hδ t)).ne')
    exact (continuous_const.add continuous_abs).rpow_const
      (fun t => Or.inl (ne_of_gt (by positivity : (0:ℝ) < 1 + |t|)))
  have hpt : ∀ t ∈ {t : ℝ | 1 < |t|},
      (1 + |t|) ^ (-(5/2) : ℝ) / slitDist (1 / 4) (lamT δ t) ≤ (1 + t ^ 2)⁻¹ / (2 * δ) := by
    intro t ht
    have ht' : 1 < |t| := ht
    rw [slitDist_lamT hδ, if_pos (by linarith)]
    have h1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hA : (1 + |t|) ^ (-(5/2) : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
      have h2 : (1 + |t|) ^ (2 : ℝ) ≤ (1 + |t|) ^ (5/2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      rw [Real.rpow_two] at h2
      have h3 : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
        nlinarith [sq_abs t, abs_nonneg t]
      exact inv_anti₀ (by positivity) (le_trans h3 h2)
    exact div_le_div₀ (by positivity) hA (by positivity) (by nlinarith)
  have hFi : IntegrableOn
      (fun t : ℝ => (1 + |t|) ^ (-(5/2) : ℝ) / slitDist (1 / 4) (lamT δ t)) {t | 1 < |t|} := by
    refine hh.integrableOn.mono' hFc.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem hS fun t ht => ?_
    have hd := slitDist_pos (lamT_mem_slit hδ t)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt t ht
  refine ⟨hFi, ?_⟩
  calc ∫ t in {t : ℝ | 1 < |t|}, (1 + |t|) ^ (-(5/2) : ℝ) / slitDist (1 / 4) (lamT δ t)
      ≤ ∫ t in {t : ℝ | 1 < |t|}, (1 + t ^ 2)⁻¹ / (2 * δ) :=
        setIntegral_mono_on hFi hh.integrableOn hS hpt
    _ = (Real.pi / 2) / (2 * δ) := by
        rw [integral_div, integral_far_inv_one_add_sq]
    _ ≤ 1 / δ := by
        rw [div_le_div_iff₀ (by positivity) hδ]
        nlinarith [Real.pi_le_four]

end DISoft.SR
