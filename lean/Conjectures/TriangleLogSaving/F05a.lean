import Mathlib

open MeasureTheory
open Finset

private theorem shortChord (u : ℝ) (hu : |u| ≤ Real.pi / 2) :
    4 / Real.pi * |u| ≤ ‖Complex.exp (2 * (u:ℂ) * Complex.I) - 1‖ := by
  have he : Complex.exp (2 * (u:ℂ) * Complex.I) - 1 =
      (2 * (Real.sin u:ℂ) * Complex.I) * Complex.exp ((u:ℂ) * Complex.I) := by
    have hdiff : Complex.exp ((u:ℂ) * Complex.I) - Complex.exp (-(u:ℂ) * Complex.I) =
        2 * (Real.sin u:ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
        Complex.sin_neg, Complex.ofReal_sin]
      ring
    rw [← hdiff, sub_mul, ← Complex.exp_add, ← Complex.exp_add,
      show -(u:ℂ)*Complex.I + u*Complex.I = 0 by ring,
      show (u:ℂ)*Complex.I + u*Complex.I = 2 * u * Complex.I by ring,
      Complex.exp_zero]
  rw [he, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
  have hh : Real.sin |u| ≤ |Real.sin u| := by
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h]
      exact le_abs_self _
    · rw [abs_of_nonpos h, Real.sin_neg]
      exact neg_le_abs _
  rw [show 4 / Real.pi * |u| = 2 * (2 / Real.pi * |u|) by ring]
  linarith [Real.mul_le_sin (abs_nonneg u) hu]

theorem Conjectures.TriangleLogSaving.F05a : (∀ (s : ℝ), 0 < s →
  let H : ℝ := 1 / (4 * s)
  (∀ ξ : ℝ, s ≤ |ξ| ∧ |ξ| ≤ 2 * s →
    2 * H / Real.pi ≤
      ‖∫ t in (0 : ℝ)..H, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))‖) ∧
  (∀ F : ℝ → ℂ,
    (∀ ξ : ℝ, ¬ (s ≤ |ξ| ∧ |ξ| ≤ 2 * s) → F ξ = 0) →
    (∫ ξ : ℝ, ‖F ξ‖ ^ 2) ≤
      (Real.pi / (2 * H)) ^ 2 *
        ∫ ξ : ℝ, ‖F ξ * (∫ t in (0 : ℝ)..H,
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)))‖ ^ 2)) := by
  intro s hs H
  have hH : 0 < H := by unfold H; positivity
  let c := fun ξ : ℝ => -2 * (Real.pi:ℂ) * Complex.I * (ξ:ℂ)
  let K := fun ξ : ℝ => ∫ t in (0:ℝ)..H, Complex.exp (c ξ * (t:ℂ))
  have lo : ∀ ξ : ℝ, s ≤ |ξ| ∧ |ξ| ≤ 2*s → 2 * H / Real.pi ≤ ‖K ξ‖ := by
    intro ξ h
    have hx : 0 < |ξ| := hs.trans_le h.1
    have hp := Real.pi_pos
    have cn : ‖c ξ‖ = 2 * Real.pi * |ξ| := by
      unfold c
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hp, Complex.norm_I, mul_one]
    have cn0 : c ξ ≠ 0 := norm_pos_iff.mp (by rw [cn]; positivity)
    let u := -Real.pi * ξ * H
    have hab : |u| = Real.pi * |ξ| * H := by
      unfold u
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hp, abs_of_pos hH]
    have hu : |u| ≤ Real.pi/2 := by
      rw [hab]
      unfold H
      field_simp
      linarith [h.2]
    have bound := shortChord u hu
    have he : 2 * (u:ℂ) * Complex.I = c ξ * H := by
      unfold c u
      push_cast
      ring
    rw [hab, he] at bound
    unfold K
    rw [integral_exp_mul_complex cn0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      norm_div, cn]
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * |ξ|)).mpr
    apply le_trans _ bound
    field_simp
    linarith
  refine ⟨lo, ?_⟩
  intro F hF
  have kc : Continuous K := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun ξ t : ℝ => Complex.exp (c ξ * t)) (s := fun _ => H)
    · unfold Function.uncurry c
      fun_prop
    · exact continuous_const
  have ku (ξ : ℝ) : ‖K ξ‖ ≤ H := by
    have h : ∀ t ∈ Set.uIoc (0:ℝ) H, ‖Complex.exp (c ξ * t)‖ ≤ 1 := by
      intro t _
      unfold c
      rw [show -2 * (Real.pi:ℂ) * Complex.I * ξ * t =
        ((-2 * Real.pi * ξ * t:ℝ):ℂ) * Complex.I by push_cast; ring]
      exact (Complex.norm_exp_ofReal_mul_I _).le
    simpa [K, abs_of_pos hH] using intervalIntegral.norm_integral_le_of_norm_le_const h
  let A := fun ξ => ‖F ξ‖ ^ 2
  let B := fun ξ => ‖F ξ * K ξ‖ ^ 2
  let D := (Real.pi / (2 * H)) ^ 2
  change (∫ ξ : ℝ, A ξ) ≤ D * ∫ ξ : ℝ, B ξ
  have hd : 0 ≤ D := sq_nonneg _
  by_cases ha : Integrable A
  · have he : B = fun ξ => A ξ * ‖K ξ‖ ^ 2 := by
      ext ξ
      unfold B A
      rw [norm_mul, mul_pow]
    have hb : Integrable B := by
      rw [he]
      apply (ha.mul_const (H^2)).mono'
      · exact ha.aestronglyMeasurable.mul (kc.norm.pow 2).aestronglyMeasurable
      filter_upwards with ξ
      have hA : 0 ≤ A ξ := sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ku ξ) _) hA
    rw [← integral_const_mul]
    apply integral_mono ha (hb.const_mul D)
    intro ξ
    change A ξ ≤ D * B ξ
    rw [he]
    dsimp only
    have hA : 0 ≤ A ξ := sq_nonneg _
    by_cases hm : s ≤ |ξ| ∧ |ξ| ≤ 2*s
    · have hh : 1 ≤ (Real.pi / (2*H)) * ‖K ξ‖ := by
        have h := lo ξ hm
        have := Real.pi_pos
        field_simp at h ⊢
        linarith
      have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hh 2
      rw [one_pow, mul_pow] at h2
      unfold D
      nlinarith [mul_le_mul_of_nonneg_left h2 hA]
    · simp [A, hF ξ hm]
  · rw [integral_undef ha]
    exact mul_nonneg hd (integral_nonneg fun _ => sq_nonneg _)
