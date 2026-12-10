import Mathlib

/-!
# Calculus of the Poincare seed in coordinates

For `m : ℕ`, `s : ℂ` and `y > 0` the seed of Selberg's Poincare series is
  `p_s(x, y) = y ^ s * e(m (x + i y))`, `e(w) = exp(2 pi i w)`
(`soft_route/gap_and_operator.md`, section 0). This file proves

* the first and second derivatives in `x` and in `y` (`HasDerivAt` statements):
  `d_x p = 2 pi i m p`, `d_x^2 p = (2 pi i m)^2 p`,
  `d_y p = (s / y - 2 pi m) p`, `d_y^2 p = (-s / y^2 + (s / y - 2 pi m)^2) p`;
* Lemma 4.1 (seed identity): `-y^2 (d_x^2 p + d_y^2 p) = s (1 - s) p_s + 4 pi m s p_(s+1)`;
* Lemma 2.4 (a) (size): `|p_s| = y^(Re s) exp(-2 pi m y)` and
  `y (|d_x p| + |d_y p|) <= (|s| + 4 pi m y) y^(Re s) exp(-2 pi m y)`.
-/

open Complex Real

namespace DISoft

noncomputable section

/-- The exponential factor `e(m (x + i y)) = exp(2 pi i m (x + i y))`. -/
def seedE (m : ℕ) (x y : ℝ) : ℂ := Complex.exp (2 * π * I * m * (x + y * I))

/-- The seed `p_s(x, y) = y ^ s * e(m (x + i y))`. -/
def seed (m : ℕ) (s : ℂ) (x y : ℝ) : ℂ := (y : ℂ) ^ s * seedE m x y

/-- The coefficient of the `y`-derivative: `d_y p_s = seedYCoeff * p_s`. -/
def seedYCoeff (m : ℕ) (s : ℂ) (y : ℝ) : ℂ := s / (y : ℂ) - 2 * π * m

lemma hasDerivAt_seedE_x (m : ℕ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => seedE m t y) (2 * π * I * m * seedE m x y) x := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * π * I * m * ((t : ℂ) + y * I))
      (2 * π * I * m * ((1 : ℝ) : ℂ)) x :=
    ((hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * I)).const_mul (2 * π * I * (m : ℂ))
  have h2 := h1.cexp
  unfold seedE
  convert h2 using 1
  push_cast
  ring

lemma hasDerivAt_seedE_y (m : ℕ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => seedE m x t) (-(2 * π * m) * seedE m x y) y := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * π * I * m * ((x : ℂ) + (t : ℂ) * I))
      (2 * π * I * m * (((1 : ℝ) : ℂ) * I)) y :=
    (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)).const_mul
      (2 * π * I * (m : ℂ))
  have h2 := h1.cexp
  unfold seedE
  convert h2 using 1
  push_cast
  have : I * I = -1 := I_mul_I
  linear_combination (-(2 * (π : ℂ) * m) * Complex.exp (2 * π * I * m * (x + y * I))) * this

lemma hasDerivAt_ofReal_cpow (s : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s / (y : ℂ) * (y : ℂ) ^ s) y := by
  have h := ((Complex.hasStrictDerivAt_cpow_const (c := s)
    (Complex.ofReal_mem_slitPlane.2 hy)).hasDerivAt).comp_ofReal
  convert h using 1
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  rw [Complex.cpow_sub _ _ hy0, Complex.cpow_one]
  field_simp

/-- First `x`-derivative. -/
lemma hasDerivAt_seed_x (m : ℕ) (s : ℂ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => seed m s t y) (2 * π * I * m * seed m s x y) x := by
  have := (hasDerivAt_seedE_x m x y).const_mul ((y : ℂ) ^ s)
  unfold seed
  convert this using 1
  ring

/-- Second `x`-derivative. -/
lemma hasDerivAt_seed_xx (m : ℕ) (s : ℂ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * π * I * m * seed m s t y)
      ((2 * π * I * m) ^ 2 * seed m s x y) x := by
  have := (hasDerivAt_seed_x m s x y).const_mul (2 * π * I * (m : ℂ))
  convert this using 1
  ring

/-- First `y`-derivative. -/
lemma hasDerivAt_seed_y (m : ℕ) (s : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => seed m s x t) (seedYCoeff m s y * seed m s x y) y := by
  have := (hasDerivAt_ofReal_cpow s hy).mul (hasDerivAt_seedE_y m x y)
  unfold seed seedYCoeff
  convert this using 1
  ring

lemma hasDerivAt_seedYCoeff (m : ℕ) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => seedYCoeff m s t) (-s / (y : ℂ) ^ 2) y := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  have h := ((hasDerivAt_inv hy0).comp_ofReal).const_mul s
  have h2 := h.sub_const (2 * π * (m : ℂ))
  unfold seedYCoeff
  convert h2 using 1
  · funext t
    rw [div_eq_mul_inv]
  · ring

/-- Second `y`-derivative. -/
lemma hasDerivAt_seed_yy (m : ℕ) (s : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => seedYCoeff m s t * seed m s x t)
      ((-s / (y : ℂ) ^ 2 + seedYCoeff m s y ^ 2) * seed m s x y) y := by
  have := (hasDerivAt_seedYCoeff m s hy).mul (hasDerivAt_seed_y m s x hy)
  convert this using 1
  ring

/-- Lemma 4.1 (seed identity), with the second derivatives given by
`hasDerivAt_seed_xx` and `hasDerivAt_seed_yy`:
`-y^2 (p_xx + p_yy) = s (1 - s) p_s + 4 pi m s y^(s+1) e(m z)`. -/
theorem seed_identity (m : ℕ) (s : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    -(y : ℂ) ^ 2 * ((2 * π * I * m) ^ 2 * seed m s x y
        + (-s / (y : ℂ) ^ 2 + seedYCoeff m s y ^ 2) * seed m s x y)
      = s * (1 - s) * seed m s x y + 4 * π * m * s * ((y : ℂ) ^ (s + 1) * seedE m x y) := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  rw [Complex.cpow_add _ _ hy0, Complex.cpow_one]
  unfold seed seedYCoeff
  have hI : I ^ 2 = -1 := I_sq
  field_simp
  linear_combination (-(4 : ℂ) * π ^ 2 * m ^ 2 * (y : ℂ) ^ 2 * (y : ℂ) ^ s * seedE m x y) * hI

/-- Lemma 4.1 in the operator form: with `p_xx`, `p_yy` the second derivatives
(characterised by `HasDerivAt` of the first derivatives). -/
theorem seed_identity' (m : ℕ) (s : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) (pxx pyy : ℂ)
    (hxx : HasDerivAt (fun t : ℝ => 2 * π * I * m * seed m s t y) pxx x)
    (hyy : HasDerivAt (fun t : ℝ => seedYCoeff m s t * seed m s x t) pyy y) :
    -(y : ℂ) ^ 2 * (pxx + pyy)
      = s * (1 - s) * seed m s x y + 4 * π * m * s * ((y : ℂ) ^ (s + 1) * seedE m x y) := by
  rw [hxx.unique (hasDerivAt_seed_xx m s x y), hyy.unique (hasDerivAt_seed_yy m s x hy)]
  exact seed_identity m s x hy

lemma norm_seedE (m : ℕ) (x y : ℝ) : ‖seedE m x y‖ = Real.exp (-(2 * π * m * y)) := by
  unfold seedE
  rw [Complex.norm_exp]
  congr 1
  have : (2 * π * I * m * (x + y * I) : ℂ) = (-(2 * π * m * y) : ℝ) + (2 * π * m * x : ℝ) * I := by
    push_cast
    have hI : I * I = -1 := I_mul_I
    linear_combination (2 * (π : ℂ) * m * y) * hI
  rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]
  ring

/-- Size of the seed: `|p_s| = y^(Re s) exp(-2 pi m y)`. -/
theorem norm_seed (m : ℕ) (s : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖seed m s x y‖ = y ^ s.re * Real.exp (-(2 * π * m * y)) := by
  unfold seed
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, norm_seedE]

/-- Norm of the `x`-derivative: `|d_x p| = 2 pi m |p|`. -/
theorem norm_seed_x (m : ℕ) (s : ℂ) (x y : ℝ) :
    ‖2 * π * I * m * seed m s x y‖ = 2 * π * m * ‖seed m s x y‖ := by
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I]
  simp [abs_of_pos Real.pi_pos]

/-- Gradient bound (Lemma 2.4 (a)): `y (|d_x p| + |d_y p|) <= (|s| + 4 pi m y) |p|`. -/
theorem grad_seed_bound (m : ℕ) (s : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    y * (‖2 * π * I * m * seed m s x y‖ + ‖seedYCoeff m s y * seed m s x y‖)
      ≤ (‖s‖ + 4 * π * m * y) * (y ^ s.re * Real.exp (-(2 * π * m * y))) := by
  rw [← norm_seed m s x hy, norm_seed_x, norm_mul]
  have hc : ‖seedYCoeff m s y‖ ≤ ‖s‖ / y + 2 * π * m := by
    unfold seedYCoeff
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hy.le]
    gcongr
    have : (2 * π * m : ℂ) = ((2 * π * m : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hp := norm_nonneg (seed m s x y)
  have h1 : y * (‖s‖ / y + 2 * π * m) = ‖s‖ + 2 * π * m * y := by
    field_simp
  calc y * (2 * π * m * ‖seed m s x y‖ + ‖seedYCoeff m s y‖ * ‖seed m s x y‖)
      ≤ y * (2 * π * m * ‖seed m s x y‖ + (‖s‖ / y + 2 * π * m) * ‖seed m s x y‖) := by
        gcongr
    _ = (‖s‖ + 4 * π * m * y) * ‖seed m s x y‖ := by
        rw [show y * (2 * π * m * ‖seed m s x y‖ + (‖s‖ / y + 2 * π * m) * ‖seed m s x y‖)
          = (y * (‖s‖ / y + 2 * π * m)) * ‖seed m s x y‖ + 2 * π * m * y * ‖seed m s x y‖ by ring,
          h1]
        ring

end

end DISoft
