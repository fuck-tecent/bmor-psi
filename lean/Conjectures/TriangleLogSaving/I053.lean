import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic

open Complex MeasureTheory
open scoped BigOperators Classical

theorem Conjectures.TriangleLogSaving.I053 :
    ∀ (G : ℝ → ℝ) (g : ℝ → ℂ),
      (∀ u : ℝ, 0 ≤ G u) →
      MeasureTheory.Integrable (fun u : ℝ => G u * ‖g u‖ ^ 2) MeasureTheory.volume →
      MeasureTheory.Integrable (fun u : ℝ => (G u : ℂ) * (g u) ^ 2) MeasureTheory.volume →
      let M : ℝ := ∫ u : ℝ, G u * ‖g u‖ ^ 2
      let Q : ℂ := ∫ u : ℝ, (G u : ℂ) * (g u) ^ 2
      let E : ℝ → ℝ := fun φ =>
        ∫ u : ℝ, G u * ((Complex.exp (-Complex.I * (φ : ℂ)) * g u).im) ^ 2
      (∀ φ : ℝ, E φ = (M - (Complex.exp (-2 * Complex.I * (φ : ℂ)) * Q).re) / 2) ∧
      (∀ φ : ℝ, (M - ‖Q‖) / 2 ≤ E φ) ∧
      (∃ φ0 : ℝ, E φ0 = (M - ‖Q‖) / 2) ∧
      (∀ φ : ℝ, E φ = (M - ‖Q‖) / 2 ↔
        (Complex.exp (-2 * Complex.I * (φ : ℂ)) * Q).re = ‖Q‖) := by
  intro G g hG hM hQ
  let M : ℝ := ∫ u : ℝ, G u * ‖g u‖ ^ 2
  let Q : ℂ := ∫ u : ℝ, (G u : ℂ) * (g u) ^ 2
  let E : ℝ → ℝ := fun φ =>
    ∫ u : ℝ, G u * ((Complex.exp (-Complex.I * (φ : ℂ)) * g u).im) ^ 2
  change (∀ φ : ℝ, E φ = (M - (Complex.exp (-2 * Complex.I * (φ : ℂ)) * Q).re) / 2) ∧
      (∀ φ : ℝ, (M - ‖Q‖) / 2 ≤ E φ) ∧
      (∃ φ0 : ℝ, E φ0 = (M - ‖Q‖) / 2) ∧
      (∀ φ : ℝ, E φ = (M - ‖Q‖) / 2 ↔
        (Complex.exp (-2 * Complex.I * (φ : ℂ)) * Q).re = ‖Q‖)
  have hM' : Integrable (fun u : ℝ => G u * ‖g u‖ ^ 2) volume := hM
  have hQ' : Integrable (fun u : ℝ => (G u : ℂ) * (g u) ^ 2) volume := hQ
  have hEeq : ∀ φ : ℝ, E φ =
      (M - (Complex.exp (-2 * Complex.I * (φ : ℂ)) * Q).re) / 2 := by
    intro φ
    let e : ℂ := Complex.exp (-2 * Complex.I * (φ : ℂ))
    let A : ℝ → ℝ := fun u => G u * ‖g u‖ ^ 2
    let B : ℝ → ℝ := fun u => (e * ((G u : ℂ) * (g u) ^ 2)).re
    have hBint : Integrable B volume := by
      have h := (hQ'.const_mul e).re
      simpa [B, e] using h
    have hpoint : ∀ u : ℝ, G u * ((Complex.exp (-Complex.I * (φ : ℂ)) * g u).im) ^ 2 =
        (A u - B u) / 2 := by
      intro u
      let z : ℂ := Complex.exp (-Complex.I * (φ : ℂ)) * g u
      have hznorm : ‖z‖ = ‖g u‖ := by
        dsimp [z]
        rw [Complex.norm_mul]
        have h1 : ‖Complex.exp (-Complex.I * (φ : ℂ))‖ = 1 := by
          have harg : -Complex.I * (φ : ℂ) = Complex.I * ((-φ : ℝ) : ℂ) := by
            push_cast
            ring
          rw [harg, Complex.norm_exp_I_mul_ofReal]
        rw [h1, one_mul]
      have hzsq_full : (Complex.exp (-Complex.I * (φ : ℂ)) * g u) ^ 2 =
          Complex.exp (-2 * Complex.I * (φ : ℂ)) * (g u) ^ 2 := by
        have hexp : (Complex.exp (-Complex.I * (φ : ℂ))) ^ 2 =
            Complex.exp (-2 * Complex.I * (φ : ℂ)) := by
          rw [sq, ← Complex.exp_add]
          congr 1
          ring
        calc (Complex.exp (-Complex.I * (φ : ℂ)) * g u) ^ 2
            = (Complex.exp (-Complex.I * (φ : ℂ))) ^ 2 * (g u) ^ 2 := by ring
          _ = Complex.exp (-2 * Complex.I * (φ : ℂ)) * (g u) ^ 2 := by rw [hexp]
      have hzsq : (z ^ 2).re =
          (Complex.exp (-2 * Complex.I * (φ : ℂ)) * (g u) ^ 2).re := by
        dsimp [z]
        exact congrArg Complex.re hzsq_full
      have himsq : (z.im) ^ 2 = (‖z‖ ^ 2 - (z ^ 2).re) / 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hz2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
          rw [pow_two, Complex.mul_re]
          ring
        rw [hz2]
        ring
      have hBre : B u = (G u * (z ^ 2).re) := by
        dsimp [B, e, z]
        -- (e * (G * g^2)).re = G * (e * g^2).re since G real
        rw [show (Complex.exp (-2 * Complex.I * (φ : ℂ)) * ((G u : ℂ) * (g u) ^ 2)) =
            (G u : ℂ) * (Complex.exp (-2 * Complex.I * (φ : ℂ)) * (g u) ^ 2) by ring]
        rw [Complex.re_ofReal_mul]
        rw [hzsq]
      dsimp [A]
      rw [hBre]
      dsimp [z] at himsq
      rw [himsq, hznorm]
      ring
    have hcongr : (fun u : ℝ => G u * ((Complex.exp (-Complex.I * (φ : ℂ)) * g u).im) ^ 2) =ᵐ[volume]
        (fun u : ℝ => (A u - B u) / 2) := Filter.Eventually.of_forall hpoint
    calc E φ = ∫ u : ℝ, (A u - B u) / 2 := by
          dsimp [E]
          exact integral_congr_ae hcongr
      _ = (∫ u : ℝ, (A u - B u)) / 2 := by rw [integral_div]
      _ = ((∫ u : ℝ, A u) - (∫ u : ℝ, B u)) / 2 := by rw [integral_sub hM' hBint]
      _ = (M - (e * Q).re) / 2 := by
          have hBval : (∫ u : ℝ, B u) = (e * Q).re := by
            dsimp [B]
            have h := integral_re (hQ'.const_mul e)
            rw [integral_const_mul] at h
            simpa [Q] using h
          rw [hBval]
  refine ⟨hEeq, ?_, ?_, ?_⟩
  · intro φ
    rw [hEeq φ]
    have hre : (Complex.exp (-2 * Complex.I * (φ : ℂ)) * Q).re ≤
        ‖Complex.exp (-2 * Complex.I * (φ : ℂ)) * Q‖ := Complex.re_le_norm _
    have hnorm : ‖Complex.exp (-2 * Complex.I * (φ : ℂ)) * Q‖ = ‖Q‖ := by
      rw [Complex.norm_mul]
      have harg : -2 * Complex.I * (φ : ℂ) = Complex.I * ((-2 * φ : ℝ) : ℂ) := by
        push_cast
        ring
      have h1 : ‖Complex.exp (-2 * Complex.I * (φ : ℂ))‖ = 1 := by
        rw [harg, Complex.norm_exp_I_mul_ofReal]
      rw [h1, one_mul]
    rw [hnorm] at hre
    linarith
  · refine ⟨Complex.arg Q / 2, ?_⟩
    rw [hEeq]
    have hφ : -2 * Complex.I * (((Complex.arg Q / 2 : ℝ) : ℂ)) =
        -(Complex.arg Q * Complex.I) := by
      push_cast
      ring
    have hQarg : (Complex.exp (-(Complex.arg Q * Complex.I)) * Q).re = ‖Q‖ := by
      have hQp := Complex.norm_mul_exp_arg_mul_I Q
      have hcomplex : Complex.exp (-(Complex.arg Q * Complex.I)) * Q = (‖Q‖ : ℂ) := by
        calc Complex.exp (-(Complex.arg Q * Complex.I)) * Q
            = Complex.exp (-(Complex.arg Q * Complex.I)) *
                ((‖Q‖ : ℂ) * Complex.exp (Complex.arg Q * Complex.I)) := by rw [hQp]
          _ = (‖Q‖ : ℂ) * (Complex.exp (-(Complex.arg Q * Complex.I)) *
                Complex.exp (Complex.arg Q * Complex.I)) := by ring
          _ = (‖Q‖ : ℂ) * Complex.exp (-(Complex.arg Q * Complex.I) +
                Complex.arg Q * Complex.I) := by rw [← Complex.exp_add]
          _ = (‖Q‖ : ℂ) := by simp
      have hre := congrArg Complex.re hcomplex
      simpa using hre
    rw [hφ]
    rw [hQarg]
  · intro φ
    rw [hEeq φ]
    constructor <;> intro h <;> linarith
