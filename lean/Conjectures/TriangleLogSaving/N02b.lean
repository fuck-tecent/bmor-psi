import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

theorem Conjectures.TriangleLogSaving.N02b : (∀ u : ℝ, (∫ t in (-1/2 : ℝ)..(1/2 : ℝ), Complex.exp (-2 * Complex.I * u * t)) =
 ((if u = 0 then (1 : ℝ) else Real.sin u / u) : ℂ)) := by
  intro u
  by_cases hu : u=0
  · subst u
    norm_num
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have hc : (-2*Complex.I*(u : ℂ)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) huC
  have hp : (-2*Complex.I*(u : ℂ))*((1/2 : ℝ) : ℂ) = (- (u : ℂ))*Complex.I := by
    push_cast
    ring
  have hm : (-2*Complex.I*(u : ℂ))*((-1/2 : ℝ) : ℂ) = (u : ℂ)*Complex.I := by
    push_cast
    ring
  rw [integral_exp_mul_complex hc,hp,hm,if_neg hu]
  push_cast
  rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  field_simp [huC,Complex.I_ne_zero] <;> ring
