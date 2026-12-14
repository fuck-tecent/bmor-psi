import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.FareyArcsDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/- Derived from PaperLib.NumberTheory.Analytic.FareyArcs.Basic at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
-/
section
namespace CircleMethod
theorem four_mul_distInt_le_norm_stdExp_sub_one (β : ℝ) :
    4 * Real.distInt β ≤ ‖stdExp β - 1‖ := by
  set δ : ℝ := β - round β
  have hdist : Real.distInt β = |δ| := Real.distInt_def β
  have hδ_half : |δ| ≤ 1 / 2 := hdist ▸ Real.distInt_le_half β
  have hexp : stdExp β = Complex.exp (Complex.I * ((2 * Real.pi * δ : ℝ) : ℂ)) := by
    rw [← stdExp_sub_intCast β (round β), stdExp_def]
    dsimp [δ]
    push_cast
    ring_nf
  rw [hdist, hexp, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * δ) / 2 = Real.pi * δ by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hsin_abs : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * |δ|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    rcases le_or_gt 0 δ with hδ0 | hδ0
    · have h1 : 0 ≤ Real.sin (Real.pi * δ) := by rwa [abs_of_nonneg hδ0] at hsin_nonneg
      rw [abs_of_nonneg hδ0, abs_of_nonneg h1]
    · have h1 : 0 ≤ Real.sin (Real.pi * (-δ)) := by rwa [abs_of_neg hδ0] at hsin_nonneg
      have hneg : Real.sin (Real.pi * δ) = -Real.sin (Real.pi * (-δ)) := by
        rw [← Real.sin_neg]
        ring_nf
      rw [abs_of_neg hδ0, hneg, abs_neg, abs_of_nonneg h1]
  rw [hsin_abs]
  have hmul := Real.mul_le_sin (x := Real.pi * |δ|) (by positivity) (by nlinarith [Real.pi_pos])
  rw [show 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| by field_simp [Real.pi_ne_zero]] at hmul
  linarith
end CircleMethod
