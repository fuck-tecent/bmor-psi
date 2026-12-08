import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.KcShiftLem142LargeSieveShortFrequency.Zeta

/-!
Region K3 of the kernel plan: smooth Perron formula on the line Re s = 2 and the shift of the
contour to the line Re s = 3/4.
-/

namespace KcKer

open Complex MeasureTheory GoldbachR581
open scoped ContDiff

/-- coefficient sequence of a character twisted by `n ^ (i v)` -/
noncomputable def twc {q : ℕ} (ξ : DirichletCharacter ℂ q) (v : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ξ (n : ZMod q) * (n : ℂ) ^ (I * (v : ℂ))

theorem twc_term {q : ℕ} (ξ : DirichletCharacter ℂ q) (v : ℝ) (z : ℂ) (n : ℕ) :
    LSeries.term (twc ξ v) z n =
      LSeries.term (fun n : ℕ => ξ (n : ZMod q)) (z - I * (v : ℂ)) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h1 : (n : ℂ) ^ (I * (v : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hn0]; exact Complex.exp_ne_zero _
    have h2 : (n : ℂ) ^ z ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hn0]; exact Complex.exp_ne_zero _
    rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne', twc, if_neg hn.ne',
      Complex.cpow_sub _ _ hn0]
    field_simp

theorem twc_summable {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (v : ℝ) {z : ℂ}
    (hz : 1 < z.re) : LSeriesSummable (twc ξ v) z := by
  have h : LSeriesSummable (fun n : ℕ => ξ (n : ZMod q)) (z - I * (v : ℂ)) :=
    (DirichletCharacter.LSeriesSummable_iff (NeZero.ne q) ξ).mpr (by simpa using hz)
  unfold LSeriesSummable at h ⊢
  have he : LSeries.term (twc ξ v) z =
      LSeries.term (fun n : ℕ => ξ (n : ZMod q)) (z - I * (v : ℂ)) := by
    funext n; exact twc_term ξ v z n
  rw [he]; exact h

theorem twc_LSeries {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (v : ℝ) {z : ℂ}
    (hz : 1 < z.re) : LSeries (twc ξ v) z = ξ.LFunction (z - I * (v : ℂ)) := by
  rw [ξ.LFunction_eq_LSeries (by simpa using hz)]
  unfold LSeries
  exact tsum_congr (fun n => twc_term ξ v z n)

theorem dirichlet_term_exp' {f : ℕ → ℂ} (hf : f 0 = 0) (z : ℂ) (n : ℕ) :
    LSeries.term f z n = f n * Complex.exp (-z * (Real.log (n : ℝ) : ℂ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hf]
  · have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg n)).symm
    rw [LSeries.term_def₀ hf, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), hlog,
      mul_comm (Real.log (n : ℝ) : ℂ) (-z)]

/-- Smooth Perron formula on a vertical line in the half plane of absolute convergence. -/
theorem smooth_sum_eq_rightLine (a : ℕ → ℂ) (ha0 : a 0 = 0) {σ : ℝ}
    (hsum : LSeriesSummable a (σ : ℂ)) {h : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ∑' n : ℕ, a n * (h (Real.log (n : ℝ)) : ℂ) = (↑(2 * Real.pi) : ℂ)⁻¹ *
      ∫ t : ℝ, laplaceTransform h (verticalPoint σ t) * LSeries a (verticalPoint σ t) := by
  let H : ℝ → ℂ := fun t => laplaceTransform h (verticalPoint σ t)
  let F : ℕ → ℝ → ℂ := fun n t => H t * LSeries.term a (verticalPoint σ t) n
  have hintegrable : Integrable H := integrable_laplace_vertical hs hc σ
  have hnorm (n : ℕ) (t : ℝ) : ‖F n t‖ = ‖H t‖ * ‖LSeries.term a (σ : ℂ) n‖ := by
    simp only [F, norm_mul, LSeries.norm_term_eq, verticalPoint_re, Complex.ofReal_re]
  have hF (n : ℕ) : Integrable (F n) := by
    apply (hintegrable.norm.mul_const ‖LSeries.term a (σ : ℂ) n‖).mono'
    · apply hintegrable.aestronglyMeasurable.mul
      apply Continuous.aestronglyMeasurable
      simp_rw [dirichlet_term_exp' ha0]
      unfold verticalPoint
      fun_prop
    · exact Filter.Eventually.of_forall fun t => (hnorm n t).le
  have hDirichlet : Summable fun n => ‖LSeries.term a (σ : ℂ) n‖ := hsum.norm
  have hS : Summable fun n => ∫ t : ℝ, ‖F n t‖ := by
    simp_rw [hnorm, integral_mul_const]
    exact hDirichlet.mul_left _
  calc
    _ = ∑' n : ℕ, (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, F n t := by
      apply tsum_congr
      intro n
      rw [laplace_inversion hs hc σ (Real.log (n : ℝ)), ← mul_assoc, mul_comm (a n), mul_assoc,
        ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      simp only [F, H, dirichlet_term_exp' ha0]
      ring
    _ = (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, ∑' n : ℕ, F n t := by
      rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hF hS]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      simp only [F, tsum_mul_left, H]
      rfl

/-- the smooth twisted character sum -/
noncomputable def Gs {q : ℕ} (ξ : DirichletCharacter ℂ q) (v : ℝ) (h : ℝ → ℝ) : ℂ :=
  ∑' n : ℕ, twc ξ v n * (h (Real.log (n : ℝ)) : ℂ)

theorem Gs_eq_rightLine {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (v : ℝ) {h : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Gs ξ v h = (↑(2 * Real.pi) : ℂ)⁻¹ *
      ∫ t : ℝ, laplaceTransform h (verticalPoint 2 t) *
        ξ.LFunction (verticalPoint 2 t - I * (v : ℂ)) := by
  have hsum : LSeriesSummable (twc ξ v) ((2 : ℝ) : ℂ) :=
    twc_summable ξ v (by simp)
  unfold Gs
  rw [smooth_sum_eq_rightLine (twc ξ v) (by simp [twc]) hsum hs hc]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [twc_LSeries ξ v (by simp)]

/-- integrand of the Perron integral: the Laplace transform times a shifted analytic factor -/
noncomputable def gker (h : ℝ → ℝ) (F : ℂ → ℂ) (v : ℝ) (z : ℂ) : ℂ :=
  laplaceTransform h z * F (z - I * (v : ℂ))

/-- the constant attached to a test function (three derivatives) -/
noncomputable def Ch3 (h : ℝ → ℝ) : ℝ := (∫ u : ℝ, ‖h u‖) + ∫ u : ℝ, ‖iteratedDeriv 3 h u‖

theorem Ch3_nonneg (h : ℝ → ℝ) : 0 ≤ Ch3 h := by
  have h1 : 0 ≤ ∫ u : ℝ, ‖h u‖ := integral_nonneg (fun _ => norm_nonneg _)
  have h2 : 0 ≤ ∫ u : ℝ, ‖iteratedDeriv 3 h u‖ := integral_nonneg (fun _ => norm_nonneg _)
  unfold Ch3
  linarith

theorem two_add_abs_sub_le (y v : ℝ) : 2 + |y - v| ≤ (2 + |v|) * (1 + |y|) := by
  have h1 : |y - v| ≤ |y| + |v| := abs_sub _ _
  nlinarith [abs_nonneg y, abs_nonneg v, mul_nonneg (abs_nonneg v) (abs_nonneg y)]

theorem ratio_le (y : ℝ) : (1 + |y|) / (1 + |y| ^ 3) ≤ 2 * (1 + y ^ 2)⁻¹ := by
  have ht := abs_nonneg y
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  rw [hy2, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ |y| + 1) (sq_nonneg (|y| - 1))]

theorem far_of (x y v : ℝ) (h : x = 3 / 4 ∨ 2 ≤ x ∨ 1 ≤ |y - v|) :
    1 / 4 ≤ ‖verticalPoint x y - I * (v : ℂ) - 1‖ := by
  have hre : (verticalPoint x y - I * (v : ℂ) - 1).re = x - 1 := by simp
  have him : (verticalPoint x y - I * (v : ℂ) - 1).im = y - v := by simp
  have h1 := Complex.abs_re_le_norm (verticalPoint x y - I * (v : ℂ) - 1)
  have h2 := Complex.abs_im_le_norm (verticalPoint x y - I * (v : ℂ) - 1)
  rw [hre] at h1
  rw [him] at h2
  rcases h with h | h | h
  · have : |x - 1| = 1 / 4 := by rw [h]; norm_num [abs_of_neg]
    linarith
  · have : 1 ≤ |x - 1| := by rw [abs_of_nonneg (by linarith)]; linarith
    linarith
  · linarith

theorem gker_bound {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) {a b : ℝ} (hab : tsupport h ⊆ Set.Icc a b)
    (hab' : a ≤ b) (F : ℂ → ℂ) (B κ : ℝ) (hB : 0 ≤ B) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hF : ∀ s : ℂ, 3 / 4 ≤ s.re → 1 / 4 ≤ ‖s - 1‖ → ‖F s‖ ≤ B * (2 + |s.im|) ^ κ)
    (v x y : ℝ) (hx : 3 / 4 ≤ x) (hfar : x = 3 / 4 ∨ 2 ≤ x ∨ 1 ≤ |y - v|) :
    ‖gker h F v (verticalPoint x y)‖ ≤
      Ch3 h * Real.exp (x * b) * (B * (2 + |v|) ^ κ) * (2 * (1 + y ^ 2)⁻¹) := by
  have hre : (verticalPoint x y).re = x := verticalPoint_re x y
  have him : (verticalPoint x y).im = y := verticalPoint_im x y
  have hL := laplaceTransform_contour_bound hs hab 3 (verticalPoint x y)
  rw [hre, him, max_eq_right (mul_le_mul_of_nonneg_left hab' (by linarith))] at hL
  have hsre : (verticalPoint x y - I * (v : ℂ)).re = x := by simp
  have hsim : (verticalPoint x y - I * (v : ℂ)).im = y - v := by simp
  have hFb := hF _ (by rw [hsre]; exact hx) (far_of x y v hfar)
  rw [hsim] at hFb
  have hCh0 : 0 ≤ Ch3 h := Ch3_nonneg h
  have hden : 0 < 1 + |y| ^ 3 := by positivity
  have h1 : ‖laplaceTransform h (verticalPoint x y)‖ ≤
      Ch3 h * Real.exp (x * b) / (1 + |y| ^ 3) := by
    rw [le_div_iff₀ hden]
    unfold Ch3
    linarith [hL]
  have hv2 : 0 < 2 + |v| := by positivity
  have hy1 : 0 < 1 + |y| := by positivity
  have h2 : (2 + |y - v|) ^ κ ≤ (2 + |v|) ^ κ * (1 + |y|) := by
    calc (2 + |y - v|) ^ κ ≤ ((2 + |v|) * (1 + |y|)) ^ κ :=
          Real.rpow_le_rpow (by positivity) (two_add_abs_sub_le y v) hκ0
      _ = (2 + |v|) ^ κ * (1 + |y|) ^ κ := Real.mul_rpow hv2.le hy1.le
      _ ≤ (2 + |v|) ^ κ * (1 + |y|) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hv2.le _)
          calc (1 + |y|) ^ κ ≤ (1 + |y|) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) hκ1
            _ = 1 + |y| := Real.rpow_one _
  have hvk : 0 ≤ (2 + |v|) ^ κ := Real.rpow_nonneg hv2.le _
  have h3 : ‖F (verticalPoint x y - I * (v : ℂ))‖ ≤ B * ((2 + |v|) ^ κ * (1 + |y|)) :=
    hFb.trans (mul_le_mul_of_nonneg_left h2 hB)
  have hexp : 0 < Real.exp (x * b) := Real.exp_pos _
  unfold gker
  rw [norm_mul]
  calc ‖laplaceTransform h (verticalPoint x y)‖ * ‖F (verticalPoint x y - I * (v : ℂ))‖
      ≤ (Ch3 h * Real.exp (x * b) / (1 + |y| ^ 3)) * (B * ((2 + |v|) ^ κ * (1 + |y|))) :=
        mul_le_mul h1 h3 (norm_nonneg _) (by positivity)
    _ = Ch3 h * Real.exp (x * b) * (B * (2 + |v|) ^ κ) * ((1 + |y|) / (1 + |y| ^ 3)) := by
        field_simp
    _ ≤ Ch3 h * Real.exp (x * b) * (B * (2 + |v|) ^ κ) * (2 * (1 + y ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (ratio_le y) (by positivity)

theorem gker_differentiable {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    {F : ℂ → ℂ} (hFd : Differentiable ℂ F) (v : ℝ) : Differentiable ℂ (gker h F v) := by
  have h1 : Differentiable ℂ (laplaceTransform h) := differentiable_laplaceTransform hs.continuous hc
  have h2 : Differentiable ℂ (fun z : ℂ => F (z - I * (v : ℂ))) :=
    hFd.comp (differentiable_id.sub_const _)
  exact h1.mul h2

theorem continuous_verticalPoint (x : ℝ) : Continuous (fun t : ℝ => verticalPoint x t) := by
  unfold verticalPoint
  fun_prop

theorem gker_integrable {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) {a b : ℝ}
    (hab : tsupport h ⊆ Set.Icc a b) (hab' : a ≤ b) {F : ℂ → ℂ} (hFd : Differentiable ℂ F)
    (B κ : ℝ) (hB : 0 ≤ B) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hF : ∀ s : ℂ, 3 / 4 ≤ s.re → 1 / 4 ≤ ‖s - 1‖ → ‖F s‖ ≤ B * (2 + |s.im|) ^ κ)
    (v x : ℝ) (hx : x = 3 / 4 ∨ 2 ≤ x) :
    Integrable (fun t : ℝ => gker h F v (verticalPoint x t)) := by
  have hc : HasCompactSupport h := isCompact_Icc.of_isClosed_subset isClosed_closure hab
  have hx' : 3 / 4 ≤ x := by rcases hx with h | h <;> linarith
  have hcont : Continuous (fun t : ℝ => gker h F v (verticalPoint x t)) :=
    (gker_differentiable hs hc hFd v).continuous.comp (continuous_verticalPoint x)
  refine ((integrable_inv_one_add_sq.const_mul 2).const_mul
    (Ch3 h * Real.exp (x * b) * (B * (2 + |v|) ^ κ))).mono' hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun t => ?_)
  exact gker_bound hs hab hab' F B κ hB hκ0 hκ1 hF v x t hx'
    (by rcases hx with h | h; exact Or.inl h; exact Or.inr (Or.inl h))

/-- Shift of the Perron contour from the line Re s = 2 to the line Re s = 3/4. -/
theorem contour_shift {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) {a b : ℝ}
    (hab : tsupport h ⊆ Set.Icc a b) (hab' : a ≤ b) (hb : 0 ≤ b) {F : ℂ → ℂ}
    (hFd : Differentiable ℂ F) (B κ : ℝ) (hB : 0 ≤ B) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hF : ∀ s : ℂ, 3 / 4 ≤ s.re → 1 / 4 ≤ ‖s - 1‖ → ‖F s‖ ≤ B * (2 + |s.im|) ^ κ) (v : ℝ) :
    ∫ t : ℝ, gker h F v (verticalPoint 2 t) = ∫ t : ℝ, gker h F v (verticalPoint (3 / 4) t) := by
  have hc : HasCompactSupport h := isCompact_Icc.of_isClosed_subset isClosed_closure hab
  have hgd : Differentiable ℂ (gker h F v) := gker_differentiable hs hc hFd v
  have hI2 : Integrable (fun t : ℝ => gker h F v (verticalPoint 2 t)) :=
    gker_integrable hs hab hab' hFd B κ hB hκ0 hκ1 hF v 2 (Or.inr (le_refl _))
  have hI1 : Integrable (fun t : ℝ => gker h F v (verticalPoint (3 / 4) t)) :=
    gker_integrable hs hab hab' hFd B κ hB hκ0 hκ1 hF v (3 / 4) (Or.inl rfl)
  have hrect : ∀ R : ℝ,
      ((∫ x : ℝ in (3 / 4 : ℝ)..2, gker h F v (verticalPoint x (-R))) -
        (∫ x : ℝ in (3 / 4 : ℝ)..2, gker h F v (verticalPoint x R))) +
        I • (∫ y : ℝ in (-R)..R, gker h F v (verticalPoint 2 y)) -
        I • (∫ y : ℝ in (-R)..R, gker h F v (verticalPoint (3 / 4) y)) = 0 := by
    intro R
    exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn (gker h F v)
      (⟨3 / 4, -R⟩ : ℂ) (⟨2, R⟩ : ℂ) hgd.differentiableOn
  set K₂ : ℝ := Ch3 h * Real.exp (2 * b) * (B * (2 + |v|) ^ κ) with hK₂
  have hK₂0 : 0 ≤ K₂ := by
    have := Ch3_nonneg h
    have hv2 : (0 : ℝ) ≤ (2 + |v|) ^ κ := Real.rpow_nonneg (by positivity) _
    rw [hK₂]; positivity
  have hedge : ∀ R : ℝ, |v| + 1 ≤ R → ∀ y : ℝ, (y = R ∨ y = -R) →
      ‖∫ x : ℝ in (3 / 4 : ℝ)..2, gker h F v (verticalPoint x y)‖ ≤
        K₂ * (2 * (1 + R ^ 2)⁻¹) * (5 / 4) := by
    intro R hR y hy
    have hy2 : y ^ 2 = R ^ 2 := by rcases hy with h | h <;> rw [h] <;> ring
    have hyv : 1 ≤ |y - v| := by
      rcases hy with h | h
      · rw [h]
        have : R - v ≤ |R - v| := le_abs_self _
        linarith [le_abs_self v]
      · rw [h]
        have : -(-R - v) ≤ |-R - v| := neg_le_abs _
        linarith [neg_le_abs v]
    have hbd : ∀ x ∈ Set.uIoc (3 / 4 : ℝ) 2, ‖gker h F v (verticalPoint x y)‖ ≤
        K₂ * (2 * (1 + R ^ 2)⁻¹) := by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have h1 := gker_bound hs hab hab' F B κ hB hκ0 hκ1 hF v x y hx.1.le (Or.inr (Or.inr hyv))
      rw [hy2] at h1
      have hexp : Real.exp (x * b) ≤ Real.exp (2 * b) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx.2 hb)
      have hv2 : (0 : ℝ) ≤ B * (2 + |v|) ^ κ :=
        mul_nonneg hB (Real.rpow_nonneg (by positivity) _)
      have hR2 : (0 : ℝ) ≤ 2 * (1 + R ^ 2)⁻¹ := by positivity
      refine h1.trans ?_
      rw [hK₂]
      apply mul_le_mul_of_nonneg_right _ hR2
      apply mul_le_mul_of_nonneg_right _ hv2
      exact mul_le_mul_of_nonneg_left hexp (Ch3_nonneg h)
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have h3 : |(2 : ℝ) - 3 / 4| = 5 / 4 := by norm_num
    rw [h3] at h2
    exact h2
  have hE : Filter.Tendsto (fun R : ℝ =>
      (∫ x : ℝ in (3 / 4 : ℝ)..2, gker h F v (verticalPoint x (-R))) -
        (∫ x : ℝ in (3 / 4 : ℝ)..2, gker h F v (verticalPoint x R))) Filter.atTop (nhds 0) := by
    have hlim0 : Filter.Tendsto (fun R : ℝ => 2 * (K₂ * (2 * (1 + R ^ 2)⁻¹) * (5 / 4)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun R : ℝ => (1 + R ^ 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ)
          (Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
      have h2 := (((h1.const_mul 2).const_mul K₂).mul_const (5 / 4)).const_mul 2
      simpa using h2
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [Filter.eventually_ge_atTop (|v| + 1)] with R hR
    have h1 := hedge R hR (-R) (Or.inr rfl)
    have h2 := hedge R hR R (Or.inl rfl)
    calc ‖(∫ x : ℝ in (3 / 4 : ℝ)..2, gker h F v (verticalPoint x (-R))) -
          (∫ x : ℝ in (3 / 4 : ℝ)..2, gker h F v (verticalPoint x R))‖
        ≤ ‖∫ x : ℝ in (3 / 4 : ℝ)..2, gker h F v (verticalPoint x (-R))‖ +
          ‖∫ x : ℝ in (3 / 4 : ℝ)..2, gker h F v (verticalPoint x R)‖ := norm_sub_le _ _
      _ ≤ 2 * (K₂ * (2 * (1 + R ^ 2)⁻¹) * (5 / 4)) := by linarith
  have hV2 : Filter.Tendsto (fun R : ℝ => ∫ y : ℝ in (-R)..R, gker h F v (verticalPoint 2 y))
      Filter.atTop (nhds (∫ y : ℝ, gker h F v (verticalPoint 2 y))) :=
    intervalIntegral_tendsto_integral hI2 Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hV1 : Filter.Tendsto
      (fun R : ℝ => ∫ y : ℝ in (-R)..R, gker h F v (verticalPoint (3 / 4) y))
      Filter.atTop (nhds (∫ y : ℝ, gker h F v (verticalPoint (3 / 4) y))) :=
    intervalIntegral_tendsto_integral hI1 Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hlim := (hE.add (hV2.const_smul I)).sub (hV1.const_smul I)
  have hzero : (fun R : ℝ =>
      ((∫ x : ℝ in (3 / 4 : ℝ)..2, gker h F v (verticalPoint x (-R))) -
        (∫ x : ℝ in (3 / 4 : ℝ)..2, gker h F v (verticalPoint x R))) +
        I • (∫ y : ℝ in (-R)..R, gker h F v (verticalPoint 2 y)) -
        I • (∫ y : ℝ in (-R)..R, gker h F v (verticalPoint (3 / 4) y))) = fun _ => 0 :=
    funext hrect
  rw [hzero] at hlim
  have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have h4 : I • ((∫ y : ℝ, gker h F v (verticalPoint 2 y)) -
      ∫ y : ℝ, gker h F v (verticalPoint (3 / 4) y)) = 0 := by
    rw [smul_sub]
    simpa using h0
  rcases smul_eq_zero.mp h4 with h5 | h5
  · exact absurd h5 I_ne_zero
  · exact sub_eq_zero.mp h5

/-- Bound for the Perron integral of an analytic factor of polynomial growth. -/
theorem shifted_bound {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) {a b : ℝ}
    (hab : tsupport h ⊆ Set.Icc a b) (hab' : a ≤ b) (hb : 0 ≤ b) {F : ℂ → ℂ}
    (hFd : Differentiable ℂ F) (B κ : ℝ) (hB : 0 ≤ B) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hF : ∀ s : ℂ, 3 / 4 ≤ s.re → 1 / 4 ≤ ‖s - 1‖ → ‖F s‖ ≤ B * (2 + |s.im|) ^ κ) (v : ℝ) :
    ‖(↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, gker h F v (verticalPoint 2 t)‖ ≤
      Ch3 h * Real.exp (3 / 4 * b) * (B * (2 + |v|) ^ κ) := by
  rw [contour_shift hs hab hab' hb hFd B κ hB hκ0 hκ1 hF v]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hK0 : 0 ≤ Ch3 h * Real.exp (3 / 4 * b) * (B * (2 + |v|) ^ κ) := by
    have := Ch3_nonneg h
    have hv2 : (0 : ℝ) ≤ (2 + |v|) ^ κ := Real.rpow_nonneg (by positivity) _
    positivity
  have h1 : ‖∫ t : ℝ, gker h F v (verticalPoint (3 / 4) t)‖ ≤
      ∫ t : ℝ, Ch3 h * Real.exp (3 / 4 * b) * (B * (2 + |v|) ^ κ) * (2 * (1 + t ^ 2)⁻¹) := by
    refine norm_integral_le_of_norm_le
      ((integrable_inv_one_add_sq.const_mul 2).const_mul _) ?_
    refine Filter.Eventually.of_forall (fun t => ?_)
    exact gker_bound hs hab hab' F B κ hB hκ0 hκ1 hF v (3 / 4) t (le_refl _) (Or.inl rfl)
  rw [integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq] at h1
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, gker h F v (verticalPoint (3 / 4) t)‖
      ≤ (2 * Real.pi)⁻¹ * (Ch3 h * Real.exp (3 / 4 * b) * (B * (2 + |v|) ^ κ) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Ch3 h * Real.exp (3 / 4 * b) * (B * (2 + |v|) ^ κ) := by
        field_simp

/-- The polar part of the Perron integral: Fubini and Laplace inversion. -/
theorem pole_term {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) {a b : ℝ}
    (hab : tsupport h ⊆ Set.Icc a b) (ha : 0 < a) (v : ℝ) :
    (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, laplaceTransform h (verticalPoint 2 t) *
      (verticalPoint 2 t - I * (v : ℂ) - 1)⁻¹ = laplaceTransform h (1 + I * (v : ℂ)) := by
  have hc : HasCompactSupport h := isCompact_Icc.of_isClosed_subset isClosed_closure hab
  have hH : Continuous (fun t : ℝ => laplaceTransform h (verticalPoint 2 t)) :=
    (differentiable_laplaceTransform hs.continuous hc).continuous.comp (continuous_verticalPoint 2)
  have hpi : (↑(2 * Real.pi) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * Real.pi := by positivity
    exact_mod_cast this.ne'
  have hAre : ∀ t : ℝ, (verticalPoint 2 t - I * (v : ℂ) - 1).re = 1 := by
    intro t
    simp
    norm_num
  let f : ℝ → ℝ → ℂ := fun t r => laplaceTransform h (verticalPoint 2 t) *
    Complex.exp (-(verticalPoint 2 t - I * (v : ℂ) - 1) * (r : ℂ))
  have hinv : ∀ t : ℝ, (verticalPoint 2 t - I * (v : ℂ) - 1)⁻¹ =
      ∫ r : ℝ in Set.Ioi 0, Complex.exp (-(verticalPoint 2 t - I * (v : ℂ) - 1) * (r : ℂ)) := by
    intro t
    have hneg : (-(verticalPoint 2 t - I * (v : ℂ) - 1)).re < 0 := by
      rw [Complex.neg_re, hAre]; norm_num
    rw [integral_exp_mul_complex_Ioi hneg 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      neg_div_neg_eq, one_div]
  have hnormf : ∀ t r : ℝ, ‖f t r‖ = ‖laplaceTransform h (verticalPoint 2 t)‖ * Real.exp (-r) := by
    intro t r
    have hre : (-(verticalPoint 2 t - I * (v : ℂ) - 1) * (r : ℂ)).re = -r := by
      rw [Complex.mul_re, Complex.neg_re, hAre]
      simp
    simp only [f, norm_mul, Complex.norm_exp, hre]
  have hint : Integrable (Function.uncurry f) (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hdom : Integrable
        (fun p : ℝ × ℝ => ‖laplaceTransform h (verticalPoint 2 p.1)‖ * Real.exp (-p.2))
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      Integrable.mul_prod (integrable_laplace_vertical hs hc 2).norm (integrableOn_exp_neg_Ioi 0)
    have hcf : Continuous (Function.uncurry f) := by
      have h1 : Continuous (fun p : ℝ × ℝ => laplaceTransform h (verticalPoint 2 p.1)) :=
        hH.comp continuous_fst
      have h2 : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (-(verticalPoint 2 p.1 - I * (v : ℂ) - 1) * (p.2 : ℂ))) := by
        unfold verticalPoint
        fun_prop
      exact h1.mul h2
    exact hdom.mono' hcf.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => (hnormf p.1 p.2).le))
  have hinner : ∀ r : ℝ, ∫ t : ℝ, f t r =
      (↑(2 * Real.pi) : ℂ) * ((h r : ℂ) * Complex.exp ((1 + I * (v : ℂ)) * (r : ℂ))) := by
    intro r
    have h1 := laplace_inversion hs hc 2 r
    have h3 : ∫ t : ℝ, laplaceTransform h (verticalPoint 2 t) *
        Complex.exp (-(verticalPoint 2 t) * (r : ℂ)) = (↑(2 * Real.pi) : ℂ) * (h r : ℂ) := by
      rw [h1, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
    have h2 : ∀ t : ℝ, f t r = Complex.exp ((1 + I * (v : ℂ)) * (r : ℂ)) *
        (laplaceTransform h (verticalPoint 2 t) * Complex.exp (-(verticalPoint 2 t) * (r : ℂ))) := by
      intro t
      simp only [f]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      ring
    simp_rw [h2]
    rw [integral_const_mul, h3]
    ring
  calc (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, laplaceTransform h (verticalPoint 2 t) *
        (verticalPoint 2 t - I * (v : ℂ) - 1)⁻¹
      = (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, ∫ r : ℝ in Set.Ioi 0, f t r := by
        congr 1
        apply integral_congr_ae
        filter_upwards with t
        rw [hinv t, ← integral_const_mul]
    _ = (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ r : ℝ in Set.Ioi 0, ∫ t : ℝ, f t r := by
        rw [integral_integral_swap hint]
    _ = (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ r : ℝ in Set.Ioi 0,
          (↑(2 * Real.pi) : ℂ) * ((h r : ℂ) * Complex.exp ((1 + I * (v : ℂ)) * (r : ℂ))) := by
        simp_rw [hinner]
    _ = ∫ r : ℝ in Set.Ioi 0, (h r : ℂ) * Complex.exp ((1 + I * (v : ℂ)) * (r : ℂ)) := by
        rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
    _ = laplaceTransform h (1 + I * (v : ℂ)) := by
        unfold laplaceTransform
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro r hr
        have h0 : h r = 0 := by
          by_contra hne
          have hmem : r ∈ tsupport h := subset_tsupport _ (Function.mem_support.mpr hne)
          have h5 := (hab hmem).1
          have h6 : ¬ (0 < r) := hr
          linarith
        simp [h0]

theorem inv_cube_le (v : ℝ) : (1 + |v| ^ 3)⁻¹ ≤ 2 * (1 + v ^ 2)⁻¹ := by
  have ht := abs_nonneg v
  have hy2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
  rw [hy2, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ |v| + 1) (sq_nonneg (|v| - 1)), sq_nonneg (|v|),
    mul_nonneg ht (sq_nonneg (|v|))]

/-- Decay of the main term in the frequency. -/
theorem main_term_bound {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) {a b : ℝ}
    (hab : tsupport h ⊆ Set.Icc a b) (hab' : a ≤ b) (v : ℝ) :
    ‖laplaceTransform h (1 + I * (v : ℂ))‖ ≤ Ch3 h * Real.exp b * (2 * (1 + v ^ 2)⁻¹) := by
  have hre : (1 + I * (v : ℂ)).re = 1 := by simp
  have him : (1 + I * (v : ℂ)).im = v := by simp
  have hL := laplaceTransform_contour_bound hs hab 3 (1 + I * (v : ℂ))
  rw [hre, him, one_mul, one_mul, max_eq_right hab'] at hL
  have hden : 0 < 1 + |v| ^ 3 := by positivity
  have h1 : ‖laplaceTransform h (1 + I * (v : ℂ))‖ ≤ Ch3 h * Real.exp b * (1 + |v| ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hden]
    unfold Ch3
    linarith [hL]
  have h2 : 0 ≤ Ch3 h * Real.exp b := mul_nonneg (Ch3_nonneg h) (Real.exp_pos _).le
  exact h1.trans (mul_le_mul_of_nonneg_left (inv_cube_le v) h2)

/-- Kernel bound: the smooth twisted character sum is its polar main term up to a power saving,
uniformly in the modulus, the character, the frequency and the test function. -/
theorem kernel_bound (η' : ℝ) (hη' : 0 < η') (hη'1 : η' ≤ 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q) (v : ℝ) (h : ℝ → ℝ), ContDiff ℝ ∞ h →
      ∀ a b : ℝ, tsupport h ⊆ Set.Icc a b → 0 < a → a ≤ b →
        ‖Gs ξ v h - resq ξ * laplaceTransform h (1 + I * (v : ℂ))‖ ≤
          C * Ch3 h * Real.exp (3 / 4 * b) * ((q : ℝ) * (2 + |v|)) ^ η' := by
  obtain ⟨C, hC, hFb⟩ := Freg_bound η' hη'
  refine ⟨C, hC, ?_⟩
  intro q _ ξ v h hs a b hab ha hab'
  have hc : HasCompactSupport h := isCompact_Icc.of_isClosed_subset isClosed_closure hab
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
  have hqp : (0 : ℝ) ≤ (q : ℝ) ^ η' := Real.rpow_nonneg hq0 _
  have hF : ∀ s : ℂ, 3 / 4 ≤ s.re → 1 / 4 ≤ ‖s - 1‖ →
      ‖Freg ξ s‖ ≤ (C * (q : ℝ) ^ η') * (2 + |s.im|) ^ η' := by
    intro s hs1 hs2
    have h1 := hFb q ξ s hs1 hs2
    rw [Real.mul_rpow hq0 (by positivity)] at h1
    linarith
  have hFd : Differentiable ℂ (Freg ξ) := Freg_differentiable ξ
  have hB : 0 ≤ C * (q : ℝ) ^ η' := mul_nonneg hC.le hqp
  have hsb := shifted_bound hs hab hab' (by linarith) hFd (C * (q : ℝ) ^ η') η' hB hη'.le hη'1 hF v
  have hpt := pole_term hs hab ha v
  have hI1 : Integrable (fun t : ℝ => gker h (Freg ξ) v (verticalPoint 2 t)) :=
    gker_integrable hs hab hab' hFd (C * (q : ℝ) ^ η') η' hB hη'.le hη'1 hF v 2 (Or.inr (le_refl _))
  have hAre : ∀ t : ℝ, (verticalPoint 2 t - I * (v : ℂ) - 1).re = 1 := by
    intro t
    simp
    norm_num
  have hAne : ∀ t : ℝ, verticalPoint 2 t - I * (v : ℂ) - 1 ≠ 0 := by
    intro t h0
    have := hAre t
    rw [h0] at this
    simp at this
  have hI2 : Integrable (fun t : ℝ => laplaceTransform h (verticalPoint 2 t) *
      (verticalPoint 2 t - I * (v : ℂ) - 1)⁻¹) := by
    have hH : Continuous (fun t : ℝ => laplaceTransform h (verticalPoint 2 t)) :=
      (differentiable_laplaceTransform hs.continuous hc).continuous.comp (continuous_verticalPoint 2)
    have hA : Continuous (fun t : ℝ => (verticalPoint 2 t - I * (v : ℂ) - 1)⁻¹) :=
      (((continuous_verticalPoint 2).sub continuous_const).sub continuous_const).inv₀ hAne
    refine (integrable_laplace_vertical hs hc 2).norm.mono' (hH.mul hA).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_mul, norm_inv]
    have h1 : (1 : ℝ) ≤ ‖verticalPoint 2 t - I * (v : ℂ) - 1‖ := by
      have := Complex.abs_re_le_norm (verticalPoint 2 t - I * (v : ℂ) - 1)
      rw [hAre t, abs_one] at this
      exact this
    have h2 : ‖verticalPoint 2 t - I * (v : ℂ) - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    exact mul_le_of_le_one_right (norm_nonneg _) h2
  have hsplit : ∀ t : ℝ, laplaceTransform h (verticalPoint 2 t) *
      ξ.LFunction (verticalPoint 2 t - I * (v : ℂ)) =
      gker h (Freg ξ) v (verticalPoint 2 t) + resq ξ * (laplaceTransform h (verticalPoint 2 t) *
        (verticalPoint 2 t - I * (v : ℂ) - 1)⁻¹) := by
    intro t
    have hne : verticalPoint 2 t - I * (v : ℂ) ≠ 1 := fun h0 => hAne t (by rw [h0, sub_self])
    rw [L_decomp ξ _ hne]
    unfold gker
    rw [div_eq_mul_inv]
    ring
  have hG : Gs ξ v h - resq ξ * laplaceTransform h (1 + I * (v : ℂ)) =
      (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, gker h (Freg ξ) v (verticalPoint 2 t) := by
    rw [Gs_eq_rightLine ξ v hs hc, ← hpt]
    simp_rw [hsplit]
    rw [integral_add hI1 (hI2.const_mul _), integral_const_mul]
    ring
  rw [hG]
  refine hsb.trans (le_of_eq ?_)
  rw [Real.mul_rpow hq0 (by positivity)]
  ring

end KcKer
