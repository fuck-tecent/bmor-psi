import Mathlib


open MeasureTheory Set
open scoped FourierTransform ContDiff

theorem Conjectures.Goldbach.LiuSmoothBmellin : (by
  classical
  exact
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let f := fun (W : ℝ → ℂ) (t : ℝ) => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)
    ∀ W, Good W → (∫ t : ℝ, ‖f W t‖^2) = 2*Real.pi*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2)) := by
  dsimp only
  intro W hW
  obtain ⟨hSmooth, hCompact, hPos⟩ := hW
  let g : ℝ → ℂ := fun x => Real.exp (-(1 / 2 : ℝ) * x) • W (Real.exp (-x))
  have hgSmooth : ContDiff ℝ ∞ g := by
    unfold g
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul
      (hSmooth.comp (Real.contDiff_exp.comp contDiff_id.neg))
  have hgCompact : HasCompactSupport g := by
    have hlog : ContinuousOn (fun x => -Real.log x) (tsupport W) := by
      exact (Real.continuousOn_log.mono fun x hx => ne_of_gt (hPos hx)).neg
    refine HasCompactSupport.of_support_subset_isCompact
      (hCompact.isCompact.image_of_continuousOn hlog) ?_
    intro x hx
    refine ⟨Real.exp (-x), subset_tsupport W ?_, by simp⟩
    intro hz
    exact hx (by simp [g, hz])
  have hMellin (t : ℝ) :
      mellin W ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 𝓕 g (t / (2 * Real.pi)) := by
    rw [mellin_eq_fourier]
    simp [g]
  have hFourier : (∫ t : ℝ, ‖𝓕 g t‖ ^ 2) = ∫ x : ℝ, ‖g x‖ ^ 2 :=
    SchwartzMap.integral_norm_sq_fourier (hgCompact.toSchwartzMap hgSmooth)
  have hNorm : (∫ x : ℝ, ‖g x‖ ^ 2) = ∫ u in Ioi (0 : ℝ), ‖W u‖ ^ 2 := by
    have hImage : Real.exp ∘ Neg.neg '' (univ : Set ℝ) = Ioi 0 := by
      rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ,
        Real.range_exp]
    have hDeriv : ∀ x ∈ (univ : Set ℝ),
        HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) univ x := by
      intro x _
      simpa only [mul_neg_one] using
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt (s := univ)
    have hInj : InjOn (Real.exp ∘ Neg.neg) (univ : Set ℝ) :=
      (Real.exp_injective.comp neg_injective).injOn
    rw [← hImage, integral_image_eq_integral_abs_deriv_smul
      MeasurableSet.univ hDeriv hInj, setIntegral_univ]
    apply integral_congr_ae
    filter_upwards with x
    simp only [g, Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (Real.exp_pos _), mul_pow, smul_eq_mul]
    rw [sq, ← Real.exp_add]
    ring_nf
  simp_rw [hMellin]
  rw [Measure.integral_comp_div (fun t => ‖𝓕 g t‖ ^ 2), abs_of_pos (by positivity),
    smul_eq_mul, hFourier, hNorm]

