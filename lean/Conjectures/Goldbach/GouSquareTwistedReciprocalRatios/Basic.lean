import Mathlib

noncomputable section

namespace GoldbachSquareRatios

def invZeta (s : ℂ) : ℂ := if s = 1 then 0 else (riemannZeta s)⁻¹

def argument (z : ℂ) (t : ℝ) : ℂ := (1 / 2 : ℂ) + z + (t : ℂ) * Complex.I

def phase (k l : ℕ) (x : ℝ) : ℂ :=
  ((l : ℂ) / k) ^ (2 * Complex.I * (x : ℂ))

def integrand (k l : ℕ) (a b : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  phase k l x * invZeta (argument z (a + x)) * invZeta (argument z (b - x))

def diagonal (s : ℂ) : ℂ := riemannZeta (1 + s) / riemannZeta (2 + 2 * s)

def center (a b : ℝ) (z : ℂ) : ℂ := 2 * z + ((a + b : ℝ) : ℂ) * Complex.I

def integralError (U : ℝ) (k l : ℕ) (a b : ℝ) (z : ℂ) : ℂ :=
  (∫ x in (0 : ℝ)..U, integrand k l a b z x) -
    (if k = l then (U : ℂ) * diagonal (center a b z) else 0)

theorem argument_re (z : ℂ) (t : ℝ) : (argument z t).re = 1 / 2 + z.re := by
  simp [argument]

theorem argument_im (z : ℂ) (t : ℝ) : (argument z t).im = z.im + t := by
  simp [argument]

theorem center_re (a b : ℝ) (z : ℂ) : (center a b z).re = 2 * z.re := by
  simp [center, Complex.mul_re]

end GoldbachSquareRatios
