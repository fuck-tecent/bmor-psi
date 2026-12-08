import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace DualSmaleHkk

noncomputable def hkkPolynomial (n : ℕ) (a : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, (((n : ℂ) - j) / n) * a ^ j

noncomputable def boundaryDefect : ℕ → ℝ → ℝ
  | 1, _ => 0
  | 2, x => (3 : ℝ) / 2 * x
  | 3, x => x * (8 / 9 + 8 / 3 * x)
  | 4, x => x * (5 / 8 + 5 * x^2)
  | 5, x => x * (2596 / 6075 + (48 / 5) * (x - 2 / 9)^2 * (x + 1 / 9))
  | 6, x => (7 / 18 : ℝ) * x * (2*x - 1)^2 * (12*x^2 + 4*x + 1)
  | _, _ => 0

theorem hkk_boundary_normSq (n : ℕ) (a : ℂ) (hn : 1 ≤ n) (hn' : n ≤ 6)
    (hc : a.im ^ 2 = 2 * a.re - a.re ^ 2) :
    Complex.normSq (hkkPolynomial n a) = 1 + boundaryDefect n a.re := by
  change (hkkPolynomial n a).re * (hkkPolynomial n a).re +
    (hkkPolynomial n a).im * (hkkPolynomial n a).im = 1 + boundaryDefect n a.re
  let x := a.re
  let y := a.im
  change y ^ 2 = 2 * x - x ^ 2 at hc
  interval_cases n
  · have hre : (hkkPolynomial 1 a).re = (1 : ℝ) / 1 := by
      simp only [hkkPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
        Complex.add_re, Complex.zero_re, Complex.mul_re,
        Complex.one_re, Complex.one_im, pow_zero]
      norm_num [x, y, Complex.div_re, Complex.div_im]

    have him : (hkkPolynomial 1 a).im = 0 := by
      simp only [hkkPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
        Complex.add_im, Complex.zero_im, Complex.mul_im,
        Complex.one_re, Complex.one_im, pow_zero]
      norm_num [x, y, Complex.div_re, Complex.div_im]

    have hpol : ((1 : ℝ) / 1) * ((1 : ℝ) / 1) + (0) * (0) =
        1 + (0) := by
      linear_combination (0) * hc
    rw [hre, him, hpol]
    rfl
  · have hre : (hkkPolynomial 2 a).re = (1 : ℝ) / 1 + (1 : ℝ) / 2 * x := by
      simp only [hkkPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
        Complex.add_re, Complex.zero_re, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, pow_succ, pow_zero]
      norm_num [x, y, Complex.div_re, Complex.div_im]

    have him : (hkkPolynomial 2 a).im = (1 : ℝ) / 2 * y := by
      simp only [hkkPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
        Complex.add_im, Complex.zero_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, pow_succ, pow_zero]
      norm_num [x, y, Complex.div_re, Complex.div_im]

    have hpol : ((1 : ℝ) / 1 + (1 : ℝ) / 2 * x) * ((1 : ℝ) / 1 + (1 : ℝ) / 2 * x) + ((1 : ℝ) / 2 * y) * ((1 : ℝ) / 2 * y) =
        1 + ((3 : ℝ) / 2 * x) := by
      linear_combination ((1 : ℝ) / 4) * hc
    rw [hre, him, hpol]
    rfl
  · have hre : (hkkPolynomial 3 a).re = (1 : ℝ) / 1 + (-1 : ℝ) / 3 * y^2 + (2 : ℝ) / 3 * x + (1 : ℝ) / 3 * x^2 := by
      simp only [hkkPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
        Complex.add_re, Complex.zero_re, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, pow_succ, pow_zero]
      norm_num [x, y, Complex.div_re, Complex.div_im]
      ring
    have him : (hkkPolynomial 3 a).im = (2 : ℝ) / 3 * y + (2 : ℝ) / 3 * x * y := by
      simp only [hkkPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
        Complex.add_im, Complex.zero_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, pow_succ, pow_zero]
      norm_num [x, y, Complex.div_re, Complex.div_im]
      ring
    have hpol : ((1 : ℝ) / 1 + (-1 : ℝ) / 3 * y^2 + (2 : ℝ) / 3 * x + (1 : ℝ) / 3 * x^2) * ((1 : ℝ) / 1 + (-1 : ℝ) / 3 * y^2 + (2 : ℝ) / 3 * x + (1 : ℝ) / 3 * x^2) + ((2 : ℝ) / 3 * y + (2 : ℝ) / 3 * x * y) * ((2 : ℝ) / 3 * y + (2 : ℝ) / 3 * x * y) =
        1 + (x * (8 / 9 + 8 / 3 * x)) := by
      linear_combination ((-2 : ℝ) / 9 + (1 : ℝ) / 9 * y^2 + (2 : ℝ) / 3 * x + (1 : ℝ) / 9 * x^2) * hc
    rw [hre, him, hpol]
    rfl
  · have hre : (hkkPolynomial 4 a).re = (1 : ℝ) / 1 + (-1 : ℝ) / 2 * y^2 + (3 : ℝ) / 4 * x + (-3 : ℝ) / 4 * x * y^2 + (1 : ℝ) / 2 * x^2 + (1 : ℝ) / 4 * x^3 := by
      simp only [hkkPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
        Complex.add_re, Complex.zero_re, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, pow_succ, pow_zero]
      norm_num [x, y, Complex.div_re, Complex.div_im]
      ring
    have him : (hkkPolynomial 4 a).im = (3 : ℝ) / 4 * y + (-1 : ℝ) / 4 * y^3 + (1 : ℝ) / 1 * x * y + (3 : ℝ) / 4 * x^2 * y := by
      simp only [hkkPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
        Complex.add_im, Complex.zero_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, pow_succ, pow_zero]
      norm_num [x, y, Complex.div_re, Complex.div_im]
      ring
    have hpol : ((1 : ℝ) / 1 + (-1 : ℝ) / 2 * y^2 + (3 : ℝ) / 4 * x + (-3 : ℝ) / 4 * x * y^2 + (1 : ℝ) / 2 * x^2 + (1 : ℝ) / 4 * x^3) * ((1 : ℝ) / 1 + (-1 : ℝ) / 2 * y^2 + (3 : ℝ) / 4 * x + (-3 : ℝ) / 4 * x * y^2 + (1 : ℝ) / 2 * x^2 + (1 : ℝ) / 4 * x^3) + ((3 : ℝ) / 4 * y + (-1 : ℝ) / 4 * y^3 + (1 : ℝ) / 1 * x * y + (3 : ℝ) / 4 * x^2 * y) * ((3 : ℝ) / 4 * y + (-1 : ℝ) / 4 * y^3 + (1 : ℝ) / 1 * x * y + (3 : ℝ) / 4 * x^2 * y) =
        1 + (x * (5 / 8 + 5 * x^2)) := by
      linear_combination ((-7 : ℝ) / 16 + (-1 : ℝ) / 8 * y^2 + (1 : ℝ) / 16 * y^4 + (-1 : ℝ) / 1 * x + (3 : ℝ) / 8 * x * y^2 + (11 : ℝ) / 8 * x^2 + (1 : ℝ) / 8 * x^2 * y^2 + (3 : ℝ) / 8 * x^3 + (1 : ℝ) / 16 * x^4) * hc
    rw [hre, him, hpol]
    rfl
  · have hre : (hkkPolynomial 5 a).re = (1 : ℝ) / 1 + (-3 : ℝ) / 5 * y^2 + (1 : ℝ) / 5 * y^4 + (4 : ℝ) / 5 * x + (-6 : ℝ) / 5 * x * y^2 + (3 : ℝ) / 5 * x^2 + (-6 : ℝ) / 5 * x^2 * y^2 + (2 : ℝ) / 5 * x^3 + (1 : ℝ) / 5 * x^4 := by
      simp only [hkkPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
        Complex.add_re, Complex.zero_re, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, pow_succ, pow_zero]
      norm_num [x, y, Complex.div_re, Complex.div_im]
      ring
    have him : (hkkPolynomial 5 a).im = (4 : ℝ) / 5 * y + (-2 : ℝ) / 5 * y^3 + (6 : ℝ) / 5 * x * y + (-4 : ℝ) / 5 * x * y^3 + (6 : ℝ) / 5 * x^2 * y + (4 : ℝ) / 5 * x^3 * y := by
      simp only [hkkPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
        Complex.add_im, Complex.zero_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, pow_succ, pow_zero]
      norm_num [x, y, Complex.div_re, Complex.div_im]
      ring
    have hpol : ((1 : ℝ) / 1 + (-3 : ℝ) / 5 * y^2 + (1 : ℝ) / 5 * y^4 + (4 : ℝ) / 5 * x + (-6 : ℝ) / 5 * x * y^2 + (3 : ℝ) / 5 * x^2 + (-6 : ℝ) / 5 * x^2 * y^2 + (2 : ℝ) / 5 * x^3 + (1 : ℝ) / 5 * x^4) * ((1 : ℝ) / 1 + (-3 : ℝ) / 5 * y^2 + (1 : ℝ) / 5 * y^4 + (4 : ℝ) / 5 * x + (-6 : ℝ) / 5 * x * y^2 + (3 : ℝ) / 5 * x^2 + (-6 : ℝ) / 5 * x^2 * y^2 + (2 : ℝ) / 5 * x^3 + (1 : ℝ) / 5 * x^4) + ((4 : ℝ) / 5 * y + (-2 : ℝ) / 5 * y^3 + (6 : ℝ) / 5 * x * y + (-4 : ℝ) / 5 * x * y^3 + (6 : ℝ) / 5 * x^2 * y + (4 : ℝ) / 5 * x^3 * y) * ((4 : ℝ) / 5 * y + (-2 : ℝ) / 5 * y^3 + (6 : ℝ) / 5 * x * y + (-4 : ℝ) / 5 * x * y^3 + (6 : ℝ) / 5 * x^2 * y + (4 : ℝ) / 5 * x^3 * y) =
        1 + (x * (2596 / 6075 + (48 / 5) * (x - 2 / 9)^2 * (x + 1 / 9))) := by
      linear_combination ((-14 : ℝ) / 25 + (3 : ℝ) / 25 * y^2 + (-2 : ℝ) / 25 * y^4 + (1 : ℝ) / 25 * y^6 + (-6 : ℝ) / 5 * x + (-16 : ℝ) / 25 * x * y^2 + (6 : ℝ) / 25 * x * y^4 + (-77 : ℝ) / 25 * x^2 + (4 : ℝ) / 5 * x^2 * y^2 + (3 : ℝ) / 25 * x^2 * y^4 + (64 : ℝ) / 25 * x^3 + (12 : ℝ) / 25 * x^3 * y^2 + (22 : ℝ) / 25 * x^4 + (3 : ℝ) / 25 * x^4 * y^2 + (6 : ℝ) / 25 * x^5 + (1 : ℝ) / 25 * x^6) * hc
    rw [hre, him, hpol]
    rfl
  · have hre : (hkkPolynomial 6 a).re = (1 : ℝ) / 1 + (-2 : ℝ) / 3 * y^2 + (1 : ℝ) / 3 * y^4 + (5 : ℝ) / 6 * x + (-3 : ℝ) / 2 * x * y^2 + (5 : ℝ) / 6 * x * y^4 + (2 : ℝ) / 3 * x^2 + (-2 : ℝ) / 1 * x^2 * y^2 + (1 : ℝ) / 2 * x^3 + (-5 : ℝ) / 3 * x^3 * y^2 + (1 : ℝ) / 3 * x^4 + (1 : ℝ) / 6 * x^5 := by
      simp only [hkkPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
        Complex.add_re, Complex.zero_re, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, pow_succ, pow_zero]
      norm_num [x, y, Complex.div_re, Complex.div_im]
      ring
    have him : (hkkPolynomial 6 a).im = (5 : ℝ) / 6 * y + (-1 : ℝ) / 2 * y^3 + (1 : ℝ) / 6 * y^5 + (4 : ℝ) / 3 * x * y + (-4 : ℝ) / 3 * x * y^3 + (3 : ℝ) / 2 * x^2 * y + (-5 : ℝ) / 3 * x^2 * y^3 + (4 : ℝ) / 3 * x^3 * y + (5 : ℝ) / 6 * x^4 * y := by
      simp only [hkkPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
        Complex.add_im, Complex.zero_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, pow_succ, pow_zero]
      norm_num [x, y, Complex.div_re, Complex.div_im]
      ring
    have hpol : ((1 : ℝ) / 1 + (-2 : ℝ) / 3 * y^2 + (1 : ℝ) / 3 * y^4 + (5 : ℝ) / 6 * x + (-3 : ℝ) / 2 * x * y^2 + (5 : ℝ) / 6 * x * y^4 + (2 : ℝ) / 3 * x^2 + (-2 : ℝ) / 1 * x^2 * y^2 + (1 : ℝ) / 2 * x^3 + (-5 : ℝ) / 3 * x^3 * y^2 + (1 : ℝ) / 3 * x^4 + (1 : ℝ) / 6 * x^5) * ((1 : ℝ) / 1 + (-2 : ℝ) / 3 * y^2 + (1 : ℝ) / 3 * y^4 + (5 : ℝ) / 6 * x + (-3 : ℝ) / 2 * x * y^2 + (5 : ℝ) / 6 * x * y^4 + (2 : ℝ) / 3 * x^2 + (-2 : ℝ) / 1 * x^2 * y^2 + (1 : ℝ) / 2 * x^3 + (-5 : ℝ) / 3 * x^3 * y^2 + (1 : ℝ) / 3 * x^4 + (1 : ℝ) / 6 * x^5) + ((5 : ℝ) / 6 * y + (-1 : ℝ) / 2 * y^3 + (1 : ℝ) / 6 * y^5 + (4 : ℝ) / 3 * x * y + (-4 : ℝ) / 3 * x * y^3 + (3 : ℝ) / 2 * x^2 * y + (-5 : ℝ) / 3 * x^2 * y^3 + (4 : ℝ) / 3 * x^3 * y + (5 : ℝ) / 6 * x^4 * y) * ((5 : ℝ) / 6 * y + (-1 : ℝ) / 2 * y^3 + (1 : ℝ) / 6 * y^5 + (4 : ℝ) / 3 * x * y + (-4 : ℝ) / 3 * x * y^3 + (3 : ℝ) / 2 * x^2 * y + (-5 : ℝ) / 3 * x^2 * y^3 + (4 : ℝ) / 3 * x^3 * y + (5 : ℝ) / 6 * x^4 * y) =
        1 + ((7 / 18 : ℝ) * x * (2*x - 1)^2 * (12*x^2 + 4*x + 1)) := by
      linear_combination ((-23 : ℝ) / 36 + (5 : ℝ) / 18 * y^2 + (1 : ℝ) / 12 * y^4 + (-1 : ℝ) / 18 * y^6 + (1 : ℝ) / 36 * y^8 + (-4 : ℝ) / 3 * x + (5 : ℝ) / 6 * x * y^2 + (-4 : ℝ) / 9 * x * y^4 + (1 : ℝ) / 6 * x * y^6 + (-31 : ℝ) / 18 * x^2 + (-37 : ℝ) / 18 * x^2 * y^2 + (1 : ℝ) / 2 * x^2 * y^4 + (1 : ℝ) / 9 * x^2 * y^6 + (-145 : ℝ) / 18 * x^3 + (4 : ℝ) / 3 * x^3 * y^2 + (1 : ℝ) / 2 * x^3 * y^4 + (163 : ℝ) / 36 * x^4 + (7 : ℝ) / 6 * x^4 * y^2 + (1 : ℝ) / 6 * x^4 * y^4 + (16 : ℝ) / 9 * x^5 + (1 : ℝ) / 2 * x^5 * y^2 + (11 : ℝ) / 18 * x^6 + (1 : ℝ) / 9 * x^6 * y^2 + (1 : ℝ) / 6 * x^7 + (1 : ℝ) / 36 * x^8) * hc
    rw [hre, him, hpol]
    rfl

end DualSmaleHkk
