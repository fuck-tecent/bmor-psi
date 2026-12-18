import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

open Complex
open scoped BigOperators Classical

theorem Conjectures.TriangleLogSaving.I041 :
    ∀ (a B : ℝ), 0 < B →
      let θ : ℝ → ℝ := fun u => a * u
      let F : ℝ → ℂ := fun u =>
        Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ)) *
          (Complex.exp (Complex.I * (B : ℂ) * (u : ℂ)) + Complex.I / 2)
      let Z : ℝ → ℝ := fun u => 2 * (Complex.exp (Complex.I * (θ u : ℂ)) * F u).re
      (∀ u : ℝ, Z u = 0 ↔ ∃ k : ℤ, u = (Real.pi / 2 + (k : ℝ) * Real.pi) / B) ∧
      (∀ S : Finset ℝ, S.Nonempty → (∀ u ∈ S, Z u = 0) →
        ‖∑ u ∈ S, Complex.exp (Complex.I * ((4 * B : ℝ) : ℂ) * (u : ℂ))‖ = (S.card : ℝ)) := by
  intro a B hB
  let θ : ℝ → ℝ := fun u => a * u
  let F : ℝ → ℂ := fun u =>
    Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ)) *
      (Complex.exp (Complex.I * (B : ℂ) * (u : ℂ)) + Complex.I / 2)
  let Z : ℝ → ℝ := fun u => 2 * (Complex.exp (Complex.I * (θ u : ℂ)) * F u).re
  change (∀ u : ℝ, Z u = 0 ↔ ∃ k : ℤ, u = (Real.pi / 2 + (k : ℝ) * Real.pi) / B) ∧
      (∀ S : Finset ℝ, S.Nonempty → (∀ u ∈ S, Z u = 0) →
        ‖∑ u ∈ S, Complex.exp (Complex.I * ((4 * B : ℝ) : ℂ) * (u : ℂ))‖ = (S.card : ℝ))
  have hBne : B ≠ 0 := ne_of_gt hB
  have hZ : ∀ u : ℝ, Z u = 2 * Real.cos (B * u) := by
    intro u
    have hcancel : Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)) *
        Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have hzero : Complex.I * (a : ℂ) * (u : ℂ) +
          (-Complex.I * (a : ℂ) * (u : ℂ)) = 0 := by ring
      rw [hzero, Complex.exp_zero]
    have hprod : Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)) * F u =
        Complex.exp (Complex.I * (B : ℂ) * (u : ℂ)) + Complex.I / 2 := by
      dsimp [F]
      calc Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)) *
            (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ)) *
              (Complex.exp (Complex.I * (B : ℂ) * (u : ℂ)) + Complex.I / 2))
          = (Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)) *
              Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ))) *
              (Complex.exp (Complex.I * (B : ℂ) * (u : ℂ)) + Complex.I / 2) := by ring
        _ = 1 * (Complex.exp (Complex.I * (B : ℂ) * (u : ℂ)) + Complex.I / 2) := by rw [hcancel]
        _ = Complex.exp (Complex.I * (B : ℂ) * (u : ℂ)) + Complex.I / 2 := by ring
    have hre : (Complex.exp (Complex.I * (B : ℂ) * (u : ℂ)) + Complex.I / 2).re =
        Real.cos (B * u) := by
      have harg : Complex.I * (B : ℂ) * (u : ℂ) = ((B * u : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.add_re, Complex.exp_ofReal_mul_I_re]
      simp
    have harg2 : Complex.I * ((a : ℂ) * (u : ℂ)) = Complex.I * (a : ℂ) * (u : ℂ) := by ring
    dsimp [Z, θ]
    push_cast
    rw [harg2, hprod, hre]
  have hZzero : ∀ u : ℝ, Z u = 0 ↔
      ∃ k : ℤ, u = (Real.pi / 2 + (k : ℝ) * Real.pi) / B := by
    intro u
    rw [hZ]
    constructor
    · intro h
      have hc : Real.cos (B * u) = 0 := by nlinarith
      rw [Real.cos_eq_zero_iff] at hc
      rcases hc with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 : ((2 * (k : ℝ) + 1) * Real.pi) / 2 =
          Real.pi / 2 + (k : ℝ) * Real.pi := by ring
      have hBu : B * u = Real.pi / 2 + (k : ℝ) * Real.pi := by linarith [hk, h1]
      field_simp [hBne]
      linarith [hBu]
    · rintro ⟨k, hk⟩
      rw [hk]
      have hval : B * ((Real.pi / 2 + (k : ℝ) * Real.pi) / B) =
          Real.pi / 2 + (k : ℝ) * Real.pi := by
        field_simp [hBne]
      rw [hval]
      have hcos0 : Real.cos (Real.pi / 2 + (k : ℝ) * Real.pi) = 0 := by
        rw [Real.cos_add_int_mul_pi]
        simp [Real.cos_pi_div_two]
      rw [hcos0]
      ring
  constructor
  · exact hZzero
  · intro S hSnon hS
    have hterm : ∀ u ∈ S,
        Complex.exp (Complex.I * ((4 * B : ℝ) : ℂ) * (u : ℂ)) = 1 := by
      intro u hu
      obtain ⟨k, hk⟩ := (hZzero u).mp (hS u hu)
      have hx : 4 * B * u = (((2 * k + 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
        rw [hk]
        push_cast
        field_simp [hBne]
        ring
      have harg : Complex.I * ((4 * B : ℝ) : ℂ) * (u : ℂ) =
          (((((2 * k + 1 : ℤ) : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
        calc Complex.I * ((4 * B : ℝ) : ℂ) * (u : ℂ)
            = Complex.I * ((4 * B * u : ℝ) : ℂ) := by push_cast; ring
          _ = Complex.I * (((((2 * k + 1 : ℤ) : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) := by rw [hx]
          _ = (((((2 * k + 1 : ℤ) : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by ring
      rw [harg, Complex.exp_ofReal_mul_I]
      have hcos : Real.cos ((((2 * k + 1 : ℤ) : ℝ) * (2 * Real.pi))) = 1 := by
        simpa using Real.cos_int_mul_two_pi (2 * k + 1)
      have hsin : Real.sin ((((2 * k + 1 : ℤ) : ℝ) * (2 * Real.pi))) = 0 := by
        have h := Real.sin_add_int_mul_two_pi 0 (2 * k + 1)
        simpa using h
      rw [hcos, hsin]
      simp
    have hsum : (∑ u ∈ S, Complex.exp (Complex.I * ((4 * B : ℝ) : ℂ) * (u : ℂ))) =
        (S.card : ℂ) := by
      rw [Finset.sum_congr rfl hterm]
      simp
    rw [hsum]
    simp
