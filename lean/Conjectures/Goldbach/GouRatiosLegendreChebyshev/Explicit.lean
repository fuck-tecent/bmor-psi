import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.ZetaBounds
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.Zeta.DirichletSeriesPerron

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

/-! ### Points on a vertical line -/

lemma expl_line_re (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp

lemma expl_line_im (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp

lemma expl_line_add_one_re (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * I + 1).re = σ + 1 := by simp

lemma expl_line_add_one_im (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * I + 1).im = t := by simp

lemma expl_line_ne_zero {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : (σ : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rw [expl_line_re, Complex.zero_re] at h'
  linarith

lemma expl_line_add_one_ne_zero {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (σ : ℂ) + (t : ℂ) * I + 1 ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rw [expl_line_add_one_re, Complex.zero_re] at h'
  linarith

lemma expl_line_ne_one {σ : ℝ} (hσ : σ ≠ 1) (t : ℝ) : (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
  intro h
  have h' := congrArg Complex.re h
  rw [expl_line_re, Complex.one_re] at h'
  exact hσ h'

lemma expl_rieszDenom_one (s : ℂ) : GLRAnt.DirichletSeries.rieszDenom 1 s = s * (s + 1) := by
  simp [GLRAnt.DirichletSeries.rieszDenom, Finset.prod_range_succ]

lemma expl_rieszDenom_two (s : ℂ) :
    GLRAnt.DirichletSeries.rieszDenom 2 s = s * (s + 1) * (s + 2) := by
  simp [GLRAnt.DirichletSeries.rieszDenom, Finset.prod_range_succ]

lemma expl_cpow_continuous {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    Continuous fun t : ℝ => (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I + 1) := by
  refine Continuous.const_cpow (by fun_prop) (Or.inl ?_)
  exact Complex.ofReal_ne_zero.mpr hx.ne'

lemma expl_norm_cpow {x : ℝ} (hx : 0 < x) (σ t : ℝ) :
    ‖(x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I + 1)‖ = x ^ (σ + 1) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, expl_line_add_one_re]

lemma expl_norm_denom_ge {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    σ ^ 2 + t ^ 2 ≤ ‖((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1)‖ := by
  have h := GLRAnt.DirichletSeries.norm_rieszDenom_ge (k := 1) le_rfl hσ t
  rwa [expl_rieszDenom_one] at h

/-- The decay estimate making the integrand on the critical strip integrable. -/
lemma expl_sqrt_div_le {d : ℝ} (hd : 1 / 2 < d) (t : ℝ) :
    (1 + |t|) ^ (1 / 2 : ℝ) / (d ^ 2 + t ^ 2) ≤ 8 * (1 + |t|) ^ (-(3 / 2) : ℝ) := by
  have hu : 0 < 1 + |t| := by positivity
  have hden : 0 < d ^ 2 + t ^ 2 := by positivity
  have hsplit : (1 + |t|) ^ (1 / 2 : ℝ) = (1 + |t|) ^ (-(3 / 2) : ℝ) * (1 + |t|) ^ 2 := by
    rw [← Real.rpow_natCast (1 + |t|) 2, ← Real.rpow_add hu]
    norm_num
  have hd2 : 1 / 4 < d ^ 2 := by nlinarith
  have hsq : (1 + |t|) ^ 2 ≤ 8 * (d ^ 2 + t ^ 2) := by
    nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]
  have hp : 0 ≤ (1 + |t|) ^ (-(3 / 2) : ℝ) := by positivity
  rw [hsplit, div_le_iff₀ hden]
  nlinarith [mul_le_mul_of_nonneg_left hsq hp]

/-! ### Integrability on the line `Re s = d` -/

theorem explicitIntegrand_integrable (hRH : RiemannHypothesis) {d x : ℝ} (hd : 1 / 2 < d)
    (hd1 : d < 1) (hx : 0 < x) : Integrable (explicitIntegrand d x) := by
  have hd0 : 0 < d := by linarith
  obtain ⟨C, hC, hZ⟩ := Zl_line_bound hRH hd hd1 (ε := 1 / 2) (by norm_num)
  have hne : ∀ t : ℝ, ((d : ℂ) + (t : ℂ) * I) * ((d : ℂ) + (t : ℂ) * I + 1) ≠ 0 := fun t =>
    mul_ne_zero (expl_line_ne_zero hd0 t) (expl_line_add_one_ne_zero hd0 t)
  have hcont : Continuous (explicitIntegrand d x) := by
    have h : Continuous fun t : ℝ =>
        Zl ((d : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((d : ℂ) + (t : ℂ) * I + 1) /
          (((d : ℂ) + (t : ℂ) * I) * ((d : ℂ) + (t : ℂ) * I + 1)) :=
      ((Zl_line_continuous hRH hd hd1).mul (expl_cpow_continuous hx d)).div (by fun_prop) hne
    exact h
  have hint : Integrable fun t : ℝ => (C * x ^ (d + 1) * 8) * (1 + ‖t‖) ^ (-(3 / 2) : ℝ) :=
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2)
      (by rw [Module.finrank_self]; norm_num)).const_mul _
  refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have hge := expl_norm_denom_ge hd0 t
  have hpos : 0 < d ^ 2 + t ^ 2 := by positivity
  have hxp : 0 ≤ x ^ (d + 1) := by positivity
  have hu : 0 < 1 + |t| := by positivity
  unfold explicitIntegrand
  rw [norm_div, norm_mul, expl_norm_cpow hx, Real.norm_eq_abs]
  calc ‖Zl ((d : ℂ) + (t : ℂ) * I)‖ * x ^ (d + 1) /
        ‖((d : ℂ) + (t : ℂ) * I) * ((d : ℂ) + (t : ℂ) * I + 1)‖
      ≤ (C * (1 + |t|) ^ (1 / 2 : ℝ)) * x ^ (d + 1) / (d ^ 2 + t ^ 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hZ t) hxp) hpos hge
    _ = C * x ^ (d + 1) * ((1 + |t|) ^ (1 / 2 : ℝ) / (d ^ 2 + t ^ 2)) := by ring
    _ ≤ C * x ^ (d + 1) * (8 * (1 + |t|) ^ (-(3 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left (expl_sqrt_div_le hd t) (by positivity)
    _ = C * x ^ (d + 1) * 8 * (1 + |t|) ^ (-(3 / 2) : ℝ) := by ring

theorem poleIntegrand_integrable {d x : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) (hx : 0 < x) :
    Integrable (poleIntegrand d x) := by
  have hd0 : 0 < d := by linarith
  have hne1 : ∀ t : ℝ, (d : ℂ) + (t : ℂ) * I - 1 ≠ 0 := fun t =>
    sub_ne_zero.mpr (expl_line_ne_one hd1.ne t)
  have hne : ∀ t : ℝ, ((d : ℂ) + (t : ℂ) * I - 1) * ((d : ℂ) + (t : ℂ) * I) *
      ((d : ℂ) + (t : ℂ) * I + 1) ≠ 0 := fun t =>
    mul_ne_zero (mul_ne_zero (hne1 t) (expl_line_ne_zero hd0 t)) (expl_line_add_one_ne_zero hd0 t)
  have hcont : Continuous (poleIntegrand d x) := by
    have h : Continuous fun t : ℝ =>
        (x : ℂ) ^ ((d : ℂ) + (t : ℂ) * I + 1) /
          (((d : ℂ) + (t : ℂ) * I - 1) * ((d : ℂ) + (t : ℂ) * I) *
            ((d : ℂ) + (t : ℂ) * I + 1)) :=
      (expl_cpow_continuous hx d).div (by fun_prop) hne
    exact h
  refine ((GLRAnt.DirichletSeries.integrable_inv_sq_add hd0).const_mul
    (x ^ (d + 1) / (1 - d))).mono' hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have hge := expl_norm_denom_ge hd0 t
  have hpos : 0 < d ^ 2 + t ^ 2 := by positivity
  have hxp : 0 ≤ x ^ (d + 1) := by positivity
  have h1d : 0 < 1 - d := by linarith
  have hge1 : 1 - d ≤ ‖(d : ℂ) + (t : ℂ) * I - 1‖ := by
    have h := Complex.abs_re_le_norm ((d : ℂ) + (t : ℂ) * I - 1)
    rw [Complex.sub_re, expl_line_re, Complex.one_re] at h
    have h' := neg_abs_le (d - 1)
    linarith
  unfold poleIntegrand
  rw [norm_div, expl_norm_cpow hx, mul_assoc, norm_mul]
  calc x ^ (d + 1) / (‖(d : ℂ) + (t : ℂ) * I - 1‖ *
        ‖((d : ℂ) + (t : ℂ) * I) * ((d : ℂ) + (t : ℂ) * I + 1)‖)
      ≤ x ^ (d + 1) / ((1 - d) * (d ^ 2 + t ^ 2)) :=
        div_le_div_of_nonneg_left hxp (by positivity)
          (mul_le_mul hge1 hge hpos.le (norm_nonneg _))
    _ = x ^ (d + 1) / (1 - d) * (d ^ 2 + t ^ 2)⁻¹ := by
        field_simp

/-! ### A contour shift between two vertical lines -/

/-- If `f` is holomorphic on the closed strip `a ≤ Re s ≤ b`, integrable on both boundary lines,
and `O(1/|Im s|)` uniformly in the strip, then its integrals over the two lines agree. -/
lemma expl_contour_shift {f : ℂ → ℂ} {a b K : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (hia : Integrable fun t : ℝ => f ((a : ℂ) + (t : ℂ) * I))
    (hib : Integrable fun t : ℝ => f ((b : ℂ) + (t : ℂ) * I))
    (hK : ∀ σ τ : ℝ, a ≤ σ → σ ≤ b → 1 ≤ |τ| → ‖f ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ K / |τ|) :
    ∫ t : ℝ, f ((a : ℂ) + (t : ℂ) * I) = ∫ t : ℝ, f ((b : ℂ) + (t : ℂ) * I) := by
  have hta := intervalIntegral_tendsto_integral hia Filter.tendsto_neg_atTop_atBot
    Filter.tendsto_id
  have htb := intervalIntegral_tendsto_integral hib Filter.tendsto_neg_atTop_atBot
    Filter.tendsto_id
  have hdiff := htb.sub hta
  have hzero : Filter.Tendsto (fun T : ℝ => (∫ t in (-T)..T, f ((b : ℂ) + (t : ℂ) * I)) -
      ∫ t in (-T)..T, f ((a : ℂ) + (t : ℂ) * I)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ T : ℝ in Filter.atTop,
        ‖(∫ t in (-T)..T, f ((b : ℂ) + (t : ℂ) * I)) -
          ∫ t in (-T)..T, f ((a : ℂ) + (t : ℂ) * I)‖ ≤ 2 * (K * (b - a)) / T := by
      filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      have hT0 : 0 < T := by linarith
      have H : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc (-T) T) := by
        refine hf.mono fun s hs => ?_
        rw [Complex.mem_reProdIm, Set.uIcc_of_le hab] at hs
        exact hs.1
      have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
        (⟨a, -T⟩ : ℂ) (⟨b, T⟩ : ℂ) H
      dsimp only at hrect
      have hbot : ‖∫ σ in a..b, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ K / T * |b - a| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
        rw [Set.uIoc_of_le hab] at hσ
        have h := hK σ (-T) hσ.1.le hσ.2 (by rw [abs_neg, abs_of_pos hT0]; exact hT)
        rwa [abs_neg, abs_of_pos hT0] at h
      have htop : ‖∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * I)‖ ≤ K / T * |b - a| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
        rw [Set.uIoc_of_le hab] at hσ
        have h := hK σ T hσ.1.le hσ.2 (by rw [abs_of_pos hT0]; exact hT)
        rwa [abs_of_pos hT0] at h
      have heq : I • ((∫ t in (-T)..T, f ((b : ℂ) + (t : ℂ) * I)) -
          ∫ t in (-T)..T, f ((a : ℂ) + (t : ℂ) * I)) =
          (∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * I)) -
            ∫ σ in a..b, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) := by
        rw [smul_sub]
        linear_combination hrect
      have hnorm : ‖(∫ t in (-T)..T, f ((b : ℂ) + (t : ℂ) * I)) -
          ∫ t in (-T)..T, f ((a : ℂ) + (t : ℂ) * I)‖ =
          ‖(∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * I)) -
            ∫ σ in a..b, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ := by
        rw [← heq, norm_smul, Complex.norm_I, one_mul]
      rw [hnorm]
      have habs : |b - a| = b - a := abs_of_nonneg (by linarith)
      rw [habs] at hbot htop
      calc ‖(∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * I)) -
            ∫ σ in a..b, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖
          ≤ ‖∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * I)‖ +
            ‖∫ σ in a..b, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ := norm_sub_le _ _
        _ ≤ K / T * (b - a) + K / T * (b - a) := add_le_add htop hbot
        _ = 2 * (K * (b - a)) / T := by ring
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
    exact tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h0 := tendsto_nhds_unique hdiff hzero
  exact (sub_eq_zero.mp h0).symm

/-! ### The integrand with the pole removed -/

lemma expl_G_differentiableOn (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (fun s : ℂ => Greg s * (x : ℂ) ^ (s + 1) / (s * (s + 1)))
      {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hs' : (1 : ℝ) / 2 < s.re := hs
  have h0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs'
    linarith
  have h1 : s + 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at h'
    linarith
  have hcpow : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ (s + 1)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have hden : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1)) s := by fun_prop
  exact ((Greg_differentiableOn hRH s hs).mul hcpow.differentiableWithinAt).div
    hden.differentiableWithinAt (mul_ne_zero h0 h1)

lemma expl_G_horizontal_bound (hRH : RiemannHypothesis) {d x : ℝ} (hd : 1 / 2 < d)
    (hx : 1 ≤ x) :
    ∃ K : ℝ, ∀ σ τ : ℝ, d ≤ σ → σ ≤ 2 → 1 ≤ |τ| →
      ‖Greg ((σ : ℂ) + (τ : ℂ) * I) * (x : ℂ) ^ ((σ : ℂ) + (τ : ℂ) * I + 1) /
        (((σ : ℂ) + (τ : ℂ) * I) * ((σ : ℂ) + (τ : ℂ) * I + 1))‖ ≤ K / |τ| := by
  obtain ⟨C, hC, hb⟩ := Greg_strip_bound hRH (δ := d - 1 / 2) (ε := 1 / 2) (by linarith)
    (by norm_num)
  refine ⟨2 * C * x ^ 3, fun σ τ h1 h2 h3 => ?_⟩
  have hx0 : 0 < x := by linarith
  have hτ0 : 0 < |τ| := by linarith
  have hG := hb ((σ : ℂ) + (τ : ℂ) * I) (by rw [expl_line_re]; linarith)
    (by rw [expl_line_re]; linarith)
  rw [expl_line_im] at hG
  have hpow : (1 + |τ|) ^ (1 / 2 : ℝ) ≤ 2 * |τ| := by
    calc (1 + |τ|) ^ (1 / 2 : ℝ) ≤ (1 + |τ|) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 1 + |τ| := Real.rpow_one _
      _ ≤ 2 * |τ| := by linarith
  have hnum : ‖(x : ℂ) ^ ((σ : ℂ) + (τ : ℂ) * I + 1)‖ ≤ x ^ 3 := by
    rw [expl_norm_cpow hx0]
    calc x ^ (σ + 1) ≤ x ^ ((3 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
      _ = x ^ 3 := Real.rpow_natCast x 3
  have hden : |τ| * |τ| ≤ ‖((σ : ℂ) + (τ : ℂ) * I) * ((σ : ℂ) + (τ : ℂ) * I + 1)‖ := by
    rw [norm_mul]
    have e1 := Complex.abs_im_le_norm ((σ : ℂ) + (τ : ℂ) * I)
    have e2 := Complex.abs_im_le_norm ((σ : ℂ) + (τ : ℂ) * I + 1)
    rw [expl_line_im] at e1
    rw [expl_line_add_one_im] at e2
    exact mul_le_mul e1 e2 (abs_nonneg _) (norm_nonneg _)
  have hx3 : 0 ≤ x ^ 3 := by positivity
  rw [norm_div, norm_mul]
  calc ‖Greg ((σ : ℂ) + (τ : ℂ) * I)‖ * ‖(x : ℂ) ^ ((σ : ℂ) + (τ : ℂ) * I + 1)‖ /
        ‖((σ : ℂ) + (τ : ℂ) * I) * ((σ : ℂ) + (τ : ℂ) * I + 1)‖
      ≤ (C * (2 * |τ|)) * x ^ 3 / (|τ| * |τ|) :=
        div_le_div₀ (by positivity)
          (mul_le_mul (hG.trans (mul_le_mul_of_nonneg_left hpow hC.le)) hnum (norm_nonneg _)
            (by positivity)) (by positivity) hden
    _ = 2 * C * x ^ 3 / |τ| := by
        field_simp

lemma expl_G_eq {σ x t : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1)
    (hζ : riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0) :
    Greg ((σ : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I + 1) /
        (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1)) =
      -explicitIntegrand σ x t - poleIntegrand σ x t := by
  have hs1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := expl_line_ne_one hσ1 t
  have h0 : (σ : ℂ) + (t : ℂ) * I ≠ 0 := expl_line_ne_zero hσ t
  have h1 : (σ : ℂ) + (t : ℂ) * I + 1 ≠ 0 := expl_line_add_one_ne_zero hσ t
  have hm : (σ : ℂ) + (t : ℂ) * I - 1 ≠ 0 := sub_ne_zero.mpr hs1
  unfold explicitIntegrand poleIntegrand
  rw [Greg_eq hs1 hζ]
  field_simp

/-! ### The two Perron evaluations on the line `Re s = 2` -/

lemma expl_perron_vonMangoldt_integrand (x t : ℝ) :
    LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (((2 : ℝ) : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * I + ((1 : ℕ) : ℂ)) /
      GLRAnt.DirichletSeries.rieszDenom 1 (((2 : ℝ) : ℂ) + (t : ℂ) * I) =
    -explicitIntegrand 2 x t := by
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (by rw [expl_line_re]; norm_num), expl_rieszDenom_one, Nat.cast_one]
  unfold explicitIntegrand Zl
  ring

lemma expl_summable_vonMangoldt :
    LSeriesSummable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) ((2 : ℝ) : ℂ) :=
  ArithmeticFunction.LSeriesSummable_vonMangoldt (by rw [Complex.ofReal_re]; norm_num)

lemma expl_explicitIntegrand_two_integrable {x : ℝ} (hx : 0 < x) :
    Integrable (explicitIntegrand 2 x) := by
  have h := GLRAnt.DirichletSeries.integrable_LSeries_riesz (k := 1) le_rfl hx
    (by norm_num : (0 : ℝ) < 2) expl_summable_vonMangoldt
  have h' : Integrable fun t : ℝ => -explicitIntegrand 2 x t :=
    h.congr (ae_of_all _ fun t => expl_perron_vonMangoldt_integrand x t)
  exact (integrable_neg_iff (f := explicitIntegrand 2 x)).mp h'

lemma expl_perron_vonMangoldt {x : ℝ} (hx : 0 < x) :
    (psi1 x : ℂ) = -((1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, explicitIntegrand 2 x t) := by
  have h := GLRAnt.DirichletSeries.riesz_perron_formula (k := 1) le_rfl hx
    (by norm_num : (0 : ℝ) < 2) expl_summable_vonMangoldt
  rw [integral_congr_ae (ae_of_all _ fun t => expl_perron_vonMangoldt_integrand x t),
    integral_neg, mul_neg] at h
  rw [h]
  unfold psi1
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  simp

lemma expl_summable_delta : LSeriesSummable LSeries.delta ((1 : ℝ) : ℂ) := by
  unfold LSeriesSummable
  have h : LSeries.term LSeries.delta ((1 : ℝ) : ℂ) = fun n : ℕ => if n = 1 then (1 : ℂ) else 0 :=
    funext fun n => LSeries.term_delta _ n
  rw [h]
  exact (hasSum_ite_eq (1 : ℕ) (1 : ℂ)).summable

lemma expl_perron_delta_integrand (x t : ℝ) :
    LSeries LSeries.delta (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ (((1 : ℝ) : ℂ) + (t : ℂ) * I + ((2 : ℕ) : ℂ)) /
      GLRAnt.DirichletSeries.rieszDenom 2 (((1 : ℝ) : ℂ) + (t : ℂ) * I) =
    poleIntegrand 2 x t := by
  have hL : LSeries LSeries.delta (((1 : ℝ) : ℂ) + (t : ℂ) * I) = 1 := by
    rw [LSeries_delta, Pi.one_apply]
  have he : ((1 : ℝ) : ℂ) + (t : ℂ) * I + ((2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) + (t : ℂ) * I + 1 := by
    push_cast
    ring
  have hden : GLRAnt.DirichletSeries.rieszDenom 2 (((1 : ℝ) : ℂ) + (t : ℂ) * I) =
      (((2 : ℝ) : ℂ) + (t : ℂ) * I - 1) * (((2 : ℝ) : ℂ) + (t : ℂ) * I) *
        (((2 : ℝ) : ℂ) + (t : ℂ) * I + 1) := by
    rw [expl_rieszDenom_two]
    push_cast
    ring
  rw [hL, he, hden, one_mul]
  rfl

lemma expl_poleIntegrand_two_integrable {x : ℝ} (hx : 0 < x) :
    Integrable (poleIntegrand 2 x) := by
  have h := GLRAnt.DirichletSeries.integrable_LSeries_riesz (k := 2) (by norm_num) hx
    one_pos expl_summable_delta
  exact h.congr (ae_of_all _ fun t => expl_perron_delta_integrand x t)

lemma expl_perron_delta {x : ℝ} (hx : 1 ≤ x) :
    (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, poleIntegrand 2 x t = (((x - 1) ^ 2 / 2 : ℝ) : ℂ) := by
  have h := GLRAnt.DirichletSeries.riesz_perron_formula (k := 2) (by norm_num)
    (lt_of_lt_of_le one_pos hx) one_pos expl_summable_delta
  rw [integral_congr_ae (ae_of_all _ fun t => expl_perron_delta_integrand x t)] at h
  rw [h]
  have hmem : 1 ∈ Finset.Icc 1 ⌊x⌋₊ := by
    rw [Finset.mem_Icc]
    exact ⟨le_rfl, Nat.le_floor (by exact_mod_cast hx)⟩
  rw [Finset.sum_eq_single_of_mem 1 hmem]
  · simp [LSeries.delta, Nat.factorial]
  · intro n _ hn
    simp [LSeries.delta, hn]

/-! ### The explicit formula -/

/-- The explicit formula for the first Riesz mean of the von Mangoldt function on the
line `Re s = d`, under RH. -/
theorem psi1_formula (hRH : RiemannHypothesis) {d x : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hx : 1 ≤ x) :
    (psi1 x : ℂ) = (((x - 1) ^ 2 / 2 : ℝ) : ℂ) - Jfun d x -
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, explicitIntegrand d x t := by
  have hx0 : 0 < x := by linarith
  have hd0 : 0 < d := by linarith
  have hE2 := expl_explicitIntegrand_two_integrable hx0
  have hP2 := expl_poleIntegrand_two_integrable hx0
  have hEd := explicitIntegrand_integrable hRH hd hd1 hx0
  have hPd := poleIntegrand_integrable hd hd1 hx0
  have hE2n : Integrable fun t : ℝ => -explicitIntegrand 2 x t := hE2.neg
  have hEdn : Integrable fun t : ℝ => -explicitIntegrand d x t := hEd.neg
  have hG2 : ∀ t : ℝ,
      Greg (((2 : ℝ) : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * I + 1) /
        ((((2 : ℝ) : ℂ) + (t : ℂ) * I) * (((2 : ℝ) : ℂ) + (t : ℂ) * I + 1)) =
      -explicitIntegrand 2 x t - poleIntegrand 2 x t := fun t =>
    expl_G_eq (by norm_num) (by norm_num)
      (riemannZeta_ne_zero_of_one_lt_re (by rw [expl_line_re]; norm_num))
  have hGd : ∀ t : ℝ,
      Greg ((d : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((d : ℂ) + (t : ℂ) * I + 1) /
        (((d : ℂ) + (t : ℂ) * I) * ((d : ℂ) + (t : ℂ) * I + 1)) =
      -explicitIntegrand d x t - poleIntegrand d x t := fun t =>
    expl_G_eq hd0 hd1.ne
      (zeta_ne_zero_of_RH hRH (by rw [expl_line_re]; exact hd) (expl_line_ne_one hd1.ne t))
  obtain ⟨K, hK⟩ := expl_G_horizontal_bound hRH hd hx
  have hshift := expl_contour_shift
    (f := fun s : ℂ => Greg s * (x : ℂ) ^ (s + 1) / (s * (s + 1))) (a := d) (b := 2) (K := K)
    (by linarith)
    ((expl_G_differentiableOn hRH hx0).mono fun s hs => by
      have h1 : d ≤ s.re := hs.1
      show (1 : ℝ) / 2 < s.re
      linarith)
    ((hEdn.sub hPd).congr (ae_of_all _ fun t => (hGd t).symm))
    ((hE2n.sub hP2).congr (ae_of_all _ fun t => (hG2 t).symm))
    hK
  rw [integral_congr_ae (ae_of_all _ hGd), integral_congr_ae (ae_of_all _ hG2),
    integral_sub hEdn hPd, integral_sub hE2n hP2, integral_neg, integral_neg] at hshift
  have h1 := expl_perron_vonMangoldt hx0
  have h3 := expl_perron_delta hx
  unfold Jfun
  linear_combination h1 + h3 - (1 / (2 * Real.pi : ℂ)) * hshift

end

end GouLegendre
