import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors

/- Adapted from the AnalyticNumberTheory project by lixiang90, AnalyticNumberTheory.ExponentialSums.LinearAndWeyl. Apache License 2.0. -/

noncomputable section

open Complex Finset Polynomial

open scoped BigOperators

namespace Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

section AdditiveCharacterAndDistance

def e (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * (α : ℂ) * Complex.I)

theorem e_add (α β : ℝ) : e (α + β) = e α * e β := by
  simp only [e, Complex.ofReal_add]
  rw [← Complex.exp_add]
  congr 1
  ring

def distToInt (α : ℝ) : ℝ :=
  |α - round α|

theorem distToInt_nonneg (α : ℝ) : 0 ≤ distToInt α :=
  abs_nonneg _

theorem distToInt_le_half (α : ℝ) : distToInt α ≤ 1 / 2 :=
  abs_sub_round α

theorem distToInt_le_abs_sub_int (α : ℝ) (n : ℤ) : distToInt α ≤ |α - n| :=
  round_le α n

@[simp] theorem distToInt_neg (α : ℝ) : distToInt (-α) = distToInt α := by
  apply le_antisymm
  · calc distToInt (-α) ≤ |-α - (-round α : ℤ)| := distToInt_le_abs_sub_int (-α) (-round α)
      _ = |-(α - round α)| := by push_cast; ring_nf
      _ = distToInt α := abs_neg _
  · calc distToInt α ≤ |α - (-round (-α) : ℤ)| := distToInt_le_abs_sub_int α (-round (-α))
      _ = |-(-α - round (-α))| := by push_cast; ring_nf
      _ = distToInt (-α) := abs_neg _

theorem abs_sin_pi_mul_eq_sin_pi_distToInt (α : ℝ) :
    |Real.sin (Real.pi * α)| = Real.sin (Real.pi * distToInt α) := by
  have hsplit : Real.pi * α = Real.pi * (α - round α) + (round α : ℤ) * Real.pi := by ring
  rw [hsplit, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hbd : |Real.pi * (α - round α)| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc Real.pi * |α - round α| ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left (distToInt_le_half α) Real.pi_pos.le
      _ ≤ Real.pi := by linarith [Real.pi_pos]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hbd, abs_mul, abs_of_pos Real.pi_pos]
  rfl

theorem norm_one_sub_e (α : ℝ) : ‖1 - e α‖ = 2 * Real.sin (Real.pi * distToInt α) := by
  have hsq : ‖1 - e α‖ ^ 2 = (2 * |Real.sin (Real.pi * α)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hexp : e α = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
      simp only [e]; congr 1; push_cast; ring
    rw [hexp]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hcos : Real.cos (2 * Real.pi * α) = 1 - 2 * Real.sin (Real.pi * α) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * α)
      rw [show 2 * (Real.pi * α) = 2 * Real.pi * α by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * α)
      linarith
    have hsc0 := Real.sin_sq_add_cos_sq (2 * Real.pi * α)
    calc (1 - Real.cos (2 * Real.pi * α)) * (1 - Real.cos (2 * Real.pi * α)) +
          -Real.sin (2 * Real.pi * α) * -Real.sin (2 * Real.pi * α)
        = 2 - 2 * Real.cos (2 * Real.pi * α) := by linarith [hsc0]
      _ = 4 * Real.sin (Real.pi * α) ^ 2 := by rw [hcos]; ring
      _ = (2 * |Real.sin (Real.pi * α)|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
  have h1 : 0 ≤ ‖1 - e α‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (Real.pi * α)| := by positivity
  have hnorm : ‖1 - e α‖ = 2 * |Real.sin (Real.pi * α)| := by nlinarith
  rw [hnorm, abs_sin_pi_mul_eq_sin_pi_distToInt]

end AdditiveCharacterAndDistance

section LinearExponentialSums

end LinearExponentialSums

section DivisorBounds

end DivisorBounds

section WeylDifferencing

end WeylDifferencing

section WeylInequality

end WeylInequality

end Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums
