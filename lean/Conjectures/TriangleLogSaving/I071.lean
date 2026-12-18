import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic

open Real

lemma pointwise_ineq (x y w G1 G2 δ : ℝ)
    (hG1 : 0 ≤ G1 ∧ G1 ≤ 1) (hG2 : 0 ≤ G2 ∧ G2 ≤ 1)
    (hw : w = y * Real.cos δ - x * Real.sin δ) :
    Real.sin δ ^ 2 * (G1 * G2 * (x ^ 2 + y ^ 2) - G1 * y ^ 2) ≤
      2 * (G1 * y ^ 2 + G2 * w ^ 2) := by
  have h1 : G1 * G2 * (x ^ 2 + y ^ 2) - G1 * y ^ 2 ≤ G1 * G2 * x ^ 2 := by
    have hnonneg : 0 ≤ G1 * (1 - G2) * y ^ 2 := by
      have h12 : 0 ≤ 1 - G2 := by linarith [hG2.2]
      exact mul_nonneg (mul_nonneg hG1.1 h12) (sq_nonneg y)
    nlinarith
  have h2 : Real.sin δ ^ 2 * (G1 * G2 * (x ^ 2 + y ^ 2) - G1 * y ^ 2) ≤
      G1 * G2 * (Real.sin δ * x) ^ 2 := by
    have hsin : 0 ≤ Real.sin δ ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left h1 hsin
    nlinarith [hmul]
  have hsinx : Real.sin δ * x = y * Real.cos δ - w := by linarith [hw]
  have hsq : (y * Real.cos δ - w) ^ 2 ≤
      2 * y ^ 2 * (Real.cos δ) ^ 2 + 2 * w ^ 2 := by
    nlinarith [sq_nonneg (y * Real.cos δ + w)]
  have hcos2 : (Real.cos δ) ^ 2 ≤ 1 := Real.cos_sq_le_one δ
  have hG1G2w : G1 * G2 * w ^ 2 ≤ G2 * w ^ 2 := by
    have hG1G2 : G1 * G2 ≤ G2 := by nlinarith [hG1.1, hG1.2, hG2.1]
    exact mul_le_mul_of_nonneg_right hG1G2 (sq_nonneg w)
  have hG2c : G2 * (Real.cos δ) ^ 2 ≤ 1 := by
    have h := mul_le_mul hG2.2 hcos2 (sq_nonneg (Real.cos δ)) (by norm_num : (0:ℝ) ≤ 1)
    simpa using h
  have hterm1 : 2 * G1 * G2 * y ^ 2 * (Real.cos δ) ^ 2 ≤ 2 * G1 * y ^ 2 := by
    have hnonneg : 0 ≤ 2 * G1 * y ^ 2 := by
      exact mul_nonneg (mul_nonneg (by norm_num) hG1.1) (sq_nonneg y)
    have hm := mul_le_mul_of_nonneg_left hG2c hnonneg
    nlinarith [hm]
  have hterm2 : 2 * G1 * G2 * w ^ 2 ≤ 2 * G2 * w ^ 2 := by
    nlinarith [hG1G2w]
  calc Real.sin δ ^ 2 * (G1 * G2 * (x ^ 2 + y ^ 2) - G1 * y ^ 2)
      ≤ G1 * G2 * (Real.sin δ * x) ^ 2 := h2
    _ = G1 * G2 * (y * Real.cos δ - w) ^ 2 := by rw [hsinx]
    _ ≤ G1 * G2 * (2 * y ^ 2 * (Real.cos δ) ^ 2 + 2 * w ^ 2) := by
        exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hG1.1 hG2.1)
    _ = 2 * G1 * G2 * y ^ 2 * (Real.cos δ) ^ 2 + 2 * G1 * G2 * w ^ 2 := by ring
    _ ≤ 2 * G1 * y ^ 2 + 2 * G2 * w ^ 2 := by nlinarith [hterm1, hterm2]
    _ = 2 * (G1 * y ^ 2 + G2 * w ^ 2) := by ring

open Complex MeasureTheory
open scoped BigOperators Classical

theorem Conjectures.TriangleLogSaving.I071 :
    ∀ (G1 G2 : ℝ → ℝ) (g : ℝ → ℂ) (φ1 φ2 : ℝ),
      (∀ u : ℝ, 0 ≤ G1 u ∧ G1 u ≤ 1) →
      (∀ u : ℝ, 0 ≤ G2 u ∧ G2 u ≤ 1) →
      MeasureTheory.Integrable (fun u : ℝ => G1 u * G2 u * ‖g u‖ ^ 2) MeasureTheory.volume →
      MeasureTheory.Integrable
        (fun u : ℝ => G1 u * ((Complex.exp (-Complex.I * (φ1 : ℂ)) * g u).im) ^ 2)
        MeasureTheory.volume →
      MeasureTheory.Integrable
        (fun u : ℝ => G2 u * ((Complex.exp (-Complex.I * (φ2 : ℂ)) * g u).im) ^ 2)
        MeasureTheory.volume →
      let O : ℝ := ∫ u : ℝ, G1 u * G2 u * ‖g u‖ ^ 2
      let d1 : ℝ := ∫ u : ℝ, G1 u * ((Complex.exp (-Complex.I * (φ1 : ℂ)) * g u).im) ^ 2
      let d2 : ℝ := ∫ u : ℝ, G2 u * ((Complex.exp (-Complex.I * (φ2 : ℂ)) * g u).im) ^ 2
      (Real.sin (φ2 - φ1)) ^ 2 * (O - d1) ≤ 2 * (d1 + d2) := by
  intro G1 G2 g φ1 φ2 hG1 hG2 hO hd1 hd2
  let δ : ℝ := φ2 - φ1
  let a : ℝ → ℂ := fun u => Complex.exp (-Complex.I * (φ1 : ℂ)) * g u
  let b : ℝ → ℂ := fun u => Complex.exp (-Complex.I * (φ2 : ℂ)) * g u
  let F0 : ℝ → ℝ := fun u => G1 u * G2 u * ‖g u‖ ^ 2
  let F1 : ℝ → ℝ := fun u => G1 u * (a u).im ^ 2
  let F2 : ℝ → ℝ := fun u => G2 u * (b u).im ^ 2
  have hF0 : Integrable F0 volume := by simpa [F0] using hO
  have hF1 : Integrable F1 volume := by simpa [F1, a] using hd1
  have hF2 : Integrable F2 volume := by simpa [F2, b] using hd2
  have hrel : ∀ u, b u = Complex.exp (-Complex.I * (δ : ℂ)) * a u := by
    intro u
    dsimp [a, b, δ]
    have hexp : Complex.exp (-Complex.I * (φ2 : ℂ)) =
        Complex.exp (-Complex.I * ((φ2 - φ1 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (φ1 : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  have hwim : ∀ u, (b u).im = (a u).im * Real.cos δ - (a u).re * Real.sin δ := by
    intro u
    have hδexp : Complex.exp (-Complex.I * (δ : ℂ)) =
        (Real.cos δ : ℂ) - (Real.sin δ : ℂ) * Complex.I := by
      have harg : -Complex.I * (δ : ℂ) = ((-δ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_ofReal_mul_I]
      simp [Real.cos_neg, Real.sin_neg]
      ring
    rw [hrel u, hδexp, Complex.mul_im]
    simp [Complex.mul_im, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    ring
  have hpoint : ∀ u, Real.sin δ ^ 2 * (F0 u - F1 u) ≤ 2 * (F1 u + F2 u) := by
    intro u
    have hnorm : ‖g u‖ ^ 2 = (a u).re ^ 2 + (a u).im ^ 2 := by
      have hnorma : ‖a u‖ = ‖g u‖ := by
        dsimp [a]
        rw [Complex.norm_mul]
        have h1 : ‖Complex.exp (-Complex.I * (φ1 : ℂ))‖ = 1 := by
          have harg : -Complex.I * (φ1 : ℂ) = Complex.I * ((-φ1 : ℝ) : ℂ) := by
            push_cast
            ring
          rw [harg, Complex.norm_exp_I_mul_ofReal]
        rw [h1, one_mul]
      rw [← hnorma, Complex.sq_norm, Complex.normSq_apply]
      ring
    have h := pointwise_ineq (a u).re (a u).im (b u).im (G1 u) (G2 u) δ
      (hG1 u) (hG2 u) (hwim u)
    dsimp [F0, F1, F2]
    rw [hnorm]
    exact h
  have hLint : Integrable (fun u => Real.sin δ ^ 2 * (F0 u - F1 u)) volume :=
    (hF0.sub hF1).const_mul (Real.sin δ ^ 2)
  have hRint : Integrable (fun u => 2 * (F1 u + F2 u)) volume :=
    (hF1.add hF2).const_mul 2
  have hmono := integral_mono hLint hRint hpoint
  have hL : (∫ u : ℝ, Real.sin δ ^ 2 * (F0 u - F1 u)) =
      Real.sin δ ^ 2 * ((∫ u : ℝ, F0 u) - (∫ u : ℝ, F1 u)) := by
    rw [integral_const_mul, integral_sub hF0 hF1]
  have hR : (∫ u : ℝ, 2 * (F1 u + F2 u)) =
      2 * ((∫ u : ℝ, F1 u) + (∫ u : ℝ, F2 u)) := by
    rw [integral_const_mul, integral_add hF1 hF2]
  change Real.sin δ ^ 2 * ((∫ u : ℝ, F0 u) - (∫ u : ℝ, F1 u)) ≤
      2 * ((∫ u : ℝ, F1 u) + (∫ u : ℝ, F2 u))
  rw [← hL, ← hR]
  exact hmono
