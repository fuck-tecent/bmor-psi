import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Basic

/-! Block H-B, Step 5 of Section 4 (paper p. 28): the double integral of the frequency density
against two Dirichlet polynomials.  With `σ = τ₁ + τ₂` and the bound of Lemma 4.1, the inequality
`|ab| ≤ (|a|² + |b|²)/2` and Tonelli reduce it to the weighted mean values
`I(σ) = ∫ (1 + |2τ - σ|/T₂)^(-4) |P(τ)|² dτ`, used with one bound for `|σ| ≤ x` and a weaker one
for all `σ`. -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

lemma wt_two_mul {T : ℝ} (hT : 0 < T) (s τ : ℝ) :
    wt T 0 (2 * τ - s) = wt (T / 2) (s / 2) τ := by
  unfold wt
  congr 2
  rw [sub_zero, show 2 * τ - s = 2 * (τ - s / 2) by ring, abs_mul, abs_two]
  field_simp

lemma wt_le_inv_sq {Λ : ℝ} (hΛ : 0 < Λ) (s : ℝ) :
    wt Λ 0 s ≤ (1 + (s / Λ) ^ 2)⁻¹ := by
  unfold wt
  set u := |s| / Λ with hu
  have hu0 : 0 ≤ u := by positivity
  have hsq : (s / Λ) ^ 2 = u ^ 2 := by rw [hu, div_pow, div_pow, sq_abs]
  rw [sub_zero, ← hu, hsq, Real.rpow_neg (by positivity),
    show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  apply inv_anti₀ (by positivity)
  nlinarith [sq_nonneg u, mul_nonneg hu0 (sq_nonneg u), sq_nonneg (u ^ 2)]

lemma wt_tail {Λ x : ℝ} (hΛ : 0 < Λ) (hx : Λ ≤ x) (s : ℝ) (hs : x < |s|) :
    wt Λ 0 s ≤ 2 * (Λ / x) ^ 2 * (1 + (s / Λ) ^ 2)⁻¹ := by
  unfold wt
  have hx0 : 0 < x := lt_of_lt_of_le hΛ hx
  set u := |s| / Λ with hu
  have hu1 : x / Λ < u := div_lt_div_of_pos_right hs hΛ
  have hxΛ : 1 ≤ x / Λ := (one_le_div hΛ).mpr hx
  have hu0 : 1 < u := lt_of_le_of_lt hxΛ hu1
  have hsq : (s / Λ) ^ 2 = u ^ 2 := by rw [hu, div_pow, div_pow, sq_abs]
  rw [sub_zero, ← hu, hsq, Real.rpow_neg (by positivity),
    show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hΛx : Λ / x = (x / Λ)⁻¹ := by rw [inv_div]
  rw [hΛx]
  set y := x / Λ with hy
  have hy0 : 0 < y := by positivity
  -- (1+u)^4 ≥ u^4 ≥ u^2 y^2 and 1 + u^2 ≤ 2 u^2
  rw [inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv]
  rw [div_div, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (by positivity)]
  have h1 : 1 + u ^ 2 ≤ 2 * u ^ 2 := by nlinarith
  have h2 : y ^ 2 ≤ u ^ 2 := by nlinarith
  have h3 : u ^ 4 ≤ (1 + u) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have h4 : y ^ 2 * (1 + u ^ 2) ≤ 2 * u ^ 4 := by nlinarith
  nlinarith [h3, h4]

lemma integral_inv_one_add_sq_div {Λ : ℝ} (hΛ : 0 < Λ) :
    ∫ s : ℝ, (1 + (s / Λ) ^ 2)⁻¹ = Λ * Real.pi := by
  have := MeasureTheory.Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) Λ
  rw [this, integral_univ_inv_one_add_sq, abs_of_pos hΛ, smul_eq_mul]

lemma integrable_inv_one_add_sq_div {Λ : ℝ} (hΛ : 0 < Λ) :
    Integrable (fun s : ℝ => (1 + (s / Λ) ^ 2)⁻¹) :=
  (integrable_inv_one_add_sq).comp_div hΛ.ne'

/-- The bound for one Dirichlet polynomial: `∫ A(s) I(s) ds`. -/
lemma half_bound {Λ T₂ x Ks Kb : ℝ} (hΛ : 0 < Λ) (hT₂ : 0 < T₂) (hx : Λ ≤ x)
    (hKs : 0 ≤ Ks) (hKb : 0 ≤ Kb) (P : ℝ → ℂ) (hP : Continuous P) (CP : ℝ)
    (hPb : ∀ τ, ‖P τ‖ ≤ CP)
    (hIb : ∀ s, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P τ‖ ^ 2 ≤ Kb)
    (hIs : ∀ s, |s| ≤ x → ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P τ‖ ^ 2 ≤ Ks) :
    ∫⁻ s, ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P τ‖ ^ 2) ≤
      ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
  have hT : 0 < T₂ / 2 := by positivity
  have inner : ∀ s, ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P τ‖ ^ 2) =
      ENNReal.ofReal (wt Λ 0 s) * ENNReal.ofReal (∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P τ‖ ^ 2) := by
    intro s
    have hint := integrable_wt_mul hT (s / 2) P hP CP hPb
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun τ => mul_nonneg (wt_nonneg hT _ _) (by positivity))]
    rw [← lintegral_const_mul _ (by
      apply Measurable.ennreal_ofReal
      apply Continuous.measurable
      have := continuous_wt hT (s / 2)
      fun_prop)]
    refine lintegral_congr fun τ => ?_
    rw [← ENNReal.ofReal_mul (wt_nonneg hΛ _ _), wt_two_mul hT₂, mul_assoc]
  have hpt : ∀ s, ENNReal.ofReal (wt Λ 0 s) *
      ENNReal.ofReal (∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P τ‖ ^ 2) ≤
      ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹) := by
    intro s
    rw [← ENNReal.ofReal_mul (wt_nonneg hΛ _ _)]
    apply ENNReal.ofReal_le_ofReal
    have hw0 := wt_nonneg hΛ 0 s
    have hinv : 0 ≤ (1 + (s / Λ) ^ 2)⁻¹ := by positivity
    by_cases hs : |s| ≤ x
    · have h1 := hIs s hs
      have h2 := wt_le_inv_sq hΛ s
      calc wt Λ 0 s * ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P τ‖ ^ 2 ≤ wt Λ 0 s * Ks :=
            mul_le_mul_of_nonneg_left h1 hw0
        _ ≤ (1 + (s / Λ) ^ 2)⁻¹ * Ks := mul_le_mul_of_nonneg_right h2 hKs
        _ ≤ (Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Λ / x)]) hinv
    · push Not at hs
      have h1 := hIb s
      have h2 := wt_tail hΛ hx s hs
      calc wt Λ 0 s * ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P τ‖ ^ 2 ≤ wt Λ 0 s * Kb :=
            mul_le_mul_of_nonneg_left h1 hw0
        _ ≤ (2 * (Λ / x) ^ 2 * (1 + (s / Λ) ^ 2)⁻¹) * Kb := mul_le_mul_of_nonneg_right h2 hKb
        _ ≤ (Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹ := by
            have : (2 * (Λ / x) ^ 2 * (1 + (s / Λ) ^ 2)⁻¹) * Kb =
                (2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹ := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (by linarith) hinv
  calc ∫⁻ s, ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P τ‖ ^ 2)
      = ∫⁻ s, ENNReal.ofReal (wt Λ 0 s) *
          ENNReal.ofReal (∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P τ‖ ^ 2) := lintegral_congr inner
    _ ≤ ∫⁻ s, ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (∫ s, (Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal
          ((integrable_inv_one_add_sq_div hΛ).const_mul _)
          (Filter.Eventually.of_forall fun s => by
            have : 0 ≤ (1 + (s / Λ) ^ 2)⁻¹ := by positivity
            have : 0 ≤ Ks + 2 * (Λ / x) ^ 2 * Kb := by positivity
            positivity)]
    _ = ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
        rw [integral_const_mul, integral_inv_one_add_sq_div hΛ]

/-- Step 5 of Section 4: `|∫∫ F P₁ P₂| ≤ K₀ (K_s + 2 (Λ/x)² K_b) π Λ` when
`|F(τ₁, τ₂)| ≤ K₀ A(τ₁ + τ₂) B(τ₁ - τ₂)` and both weighted mean values are bounded. -/
theorem fourier_bound (F : ℝ × ℝ → ℂ) (hFc : Continuous F)
    {K₀ Λ T₂ x Ks Kb : ℝ} (hK₀ : 0 ≤ K₀) (hΛ : 0 < Λ) (hT₂ : 0 < T₂) (hx : Λ ≤ x)
    (hKs : 0 ≤ Ks) (hKb : 0 ≤ Kb)
    (hF : ∀ τ₁ τ₂ : ℝ, ‖F (τ₁, τ₂)‖ ≤ K₀ * wt Λ 0 (τ₁ + τ₂) * wt T₂ 0 (τ₁ - τ₂))
    (P₁ P₂ : ℝ → ℂ) (hP₁ : Continuous P₁) (hP₂ : Continuous P₂) (CP : ℝ)
    (hb₁ : ∀ τ, ‖P₁ τ‖ ≤ CP) (hb₂ : ∀ τ, ‖P₂ τ‖ ≤ CP)
    (hI₁b : ∀ s, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₁ τ‖ ^ 2 ≤ Kb)
    (hI₁s : ∀ s, |s| ≤ x → ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₁ τ‖ ^ 2 ≤ Ks)
    (hI₂b : ∀ s, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₂ τ‖ ^ 2 ≤ Kb)
    (hI₂s : ∀ s, |s| ≤ x → ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₂ τ‖ ^ 2 ≤ Ks) :
    ‖∫ p : ℝ × ℝ, F p * P₁ p.1 * P₂ p.2‖ ≤
      K₀ * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
  set R := (Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi) with hR
  have hR0 : 0 ≤ R := by positivity
  set A : ℝ → ℝ := wt Λ 0 with hA
  set B : ℝ → ℝ := wt T₂ 0 with hB
  have hAc : Continuous A := continuous_wt hΛ 0
  have hBc : Continuous B := continuous_wt hT₂ 0
  have hA0 : ∀ s, 0 ≤ A s := wt_nonneg hΛ 0
  have hB0 : ∀ s, 0 ≤ B s := wt_nonneg hT₂ 0
  -- the two majorants
  set g₁ : ℝ × ℝ → ℝ := fun p => A (p.1 + p.2) * B (p.1 - p.2) * ‖P₁ p.1‖ ^ 2 with hg₁
  set g₂ : ℝ × ℝ → ℝ := fun p => A (p.1 + p.2) * B (p.1 - p.2) * ‖P₂ p.2‖ ^ 2 with hg₂
  have hg₁c : Continuous g₁ := by
    simp only [hg₁]; fun_prop
  have hg₂c : Continuous g₂ := by
    simp only [hg₂]; fun_prop
  have hpt : ∀ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ p.1 * P₂ p.2‖ ≤
      ENNReal.ofReal (K₀ / 2) * (ENNReal.ofReal (g₁ p) + ENNReal.ofReal (g₂ p)) := by
    intro p
    obtain ⟨τ₁, τ₂⟩ := p
    have hg10 : 0 ≤ g₁ (τ₁, τ₂) := by simp only [hg₁]; have := hA0 (τ₁ + τ₂); have := hB0 (τ₁ - τ₂); positivity
    have hg20 : 0 ≤ g₂ (τ₁, τ₂) := by simp only [hg₂]; have := hA0 (τ₁ + τ₂); have := hB0 (τ₁ - τ₂); positivity
    rw [← ENNReal.ofReal_add hg10 hg20, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_mul, norm_mul]
    have h1 := hF τ₁ τ₂
    have hAB : 0 ≤ A (τ₁ + τ₂) * B (τ₁ - τ₂) := mul_nonneg (hA0 _) (hB0 _)
    have hamgm : ‖P₁ τ₁‖ * ‖P₂ τ₂‖ ≤ (‖P₁ τ₁‖ ^ 2 + ‖P₂ τ₂‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖P₁ τ₁‖ - ‖P₂ τ₂‖)]
    simp only [hg₁, hg₂]
    calc ‖F (τ₁, τ₂)‖ * ‖P₁ τ₁‖ * ‖P₂ τ₂‖ = ‖F (τ₁, τ₂)‖ * (‖P₁ τ₁‖ * ‖P₂ τ₂‖) := by ring
      _ ≤ (K₀ * A (τ₁ + τ₂) * B (τ₁ - τ₂)) * ((‖P₁ τ₁‖ ^ 2 + ‖P₂ τ₂‖ ^ 2) / 2) :=
          mul_le_mul h1 hamgm (by positivity) (by
            have := hA0 (τ₁ + τ₂); have := hB0 (τ₁ - τ₂); positivity)
      _ = K₀ / 2 * (A (τ₁ + τ₂) * B (τ₁ - τ₂) * ‖P₁ τ₁‖ ^ 2 +
            A (τ₁ + τ₂) * B (τ₁ - τ₂) * ‖P₂ τ₂‖ ^ 2) := by ring
  -- the integral of g₁
  have hI1 : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₁ p) ≤ ENNReal.ofReal R := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (hg₁c.measurable.ennreal_ofReal.aemeasurable)]
    have hsub : ∀ τ₁, ∫⁻ τ₂, ENNReal.ofReal (g₁ (τ₁, τ₂)) =
        ∫⁻ s, ENNReal.ofReal (A s * B (2 * τ₁ - s) * ‖P₁ τ₁‖ ^ 2) := by
      intro τ₁
      rw [← lintegral_add_left_eq_self
        (fun s => ENNReal.ofReal (A s * B (2 * τ₁ - s) * ‖P₁ τ₁‖ ^ 2)) τ₁]
      refine lintegral_congr fun τ₂ => ?_
      simp only [hg₁]
      congr 3
      ring
    simp_rw [hsub]
    rw [lintegral_lintegral_swap (by
      apply Measurable.aemeasurable
      apply Measurable.ennreal_ofReal
      apply Continuous.measurable
      fun_prop)]
    exact half_bound hΛ hT₂ hx hKs hKb P₁ hP₁ CP hb₁ hI₁b hI₁s
  have hI2 : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ p) ≤ ENNReal.ofReal R := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ (hg₂c.measurable.ennreal_ofReal.aemeasurable)]
    have hsub : ∀ τ₂, ∫⁻ τ₁, ENNReal.ofReal (g₂ (τ₁, τ₂)) =
        ∫⁻ s, ENNReal.ofReal (A s * B (2 * τ₂ - s) * ‖P₂ τ₂‖ ^ 2) := by
      intro τ₂
      rw [← lintegral_add_left_eq_self
        (fun s => ENNReal.ofReal (A s * B (2 * τ₂ - s) * ‖P₂ τ₂‖ ^ 2)) τ₂]
      refine lintegral_congr fun τ₁ => ?_
      simp only [hg₂, hB, wt]
      congr 4
      · ring
      · rw [show τ₁ - τ₂ - 0 = -(2 * τ₂ - (τ₂ + τ₁) - 0) by ring, abs_neg]
    simp_rw [hsub]
    rw [lintegral_lintegral_swap (by
      apply Measurable.aemeasurable
      apply Measurable.ennreal_ofReal
      apply Continuous.measurable
      fun_prop)]
    exact half_bound hΛ hT₂ hx hKs hKb P₂ hP₂ CP hb₂ hI₂b hI₂s
  have htot : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ p.1 * P₂ p.2‖ ≤
      ENNReal.ofReal (K₀ * R) := by
    calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ p.1 * P₂ p.2‖
        ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (K₀ / 2) *
            (ENNReal.ofReal (g₁ p) + ENNReal.ofReal (g₂ p)) := lintegral_mono hpt
      _ = ENNReal.ofReal (K₀ / 2) * ((∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₁ p)) +
            ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ p)) := by
          rw [lintegral_const_mul _ (by
            exact (hg₁c.measurable.ennreal_ofReal).add (hg₂c.measurable.ennreal_ofReal)),
            lintegral_add_left (hg₁c.measurable.ennreal_ofReal)]
      _ ≤ ENNReal.ofReal (K₀ / 2) * (ENNReal.ofReal R + ENNReal.ofReal R) := by
          gcongr
      _ = ENNReal.ofReal (K₀ * R) := by
          rw [← ENNReal.ofReal_add hR0 hR0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  calc ‖∫ p : ℝ × ℝ, F p * P₁ p.1 * P₂ p.2‖
      ≤ ENNReal.toReal (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ p.1 * P₂ p.2‖) :=
        norm_integral_le_lintegral_norm _
    _ ≤ K₀ * R := ENNReal.toReal_le_of_le_ofReal (by positivity) htot

end KcShiftTII.HB
