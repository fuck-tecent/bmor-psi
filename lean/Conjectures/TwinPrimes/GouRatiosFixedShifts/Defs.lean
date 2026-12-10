import Mathlib

/- Adapted from Conjectures.Goldbach.GouRatiosLegendreChebyshev.Defs in Goldbach-Proofs, revision a072e191a. -/

/-!
Shared definitions for the proof of the consecutive-squares Chebyshev asymptotic
from the zeta ratios estimate (Gou, Wang, Xu, Theorem 1.3, equation (1.5)).
-/

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

/-- The Euler product kernel of the ratios main terms. -/
def Aker (a b c d : ℂ) : ℂ := ∏' p : ℕ, if Nat.Prime p then
    ((1 - (p : ℂ) ^ (-1 - (c + d))) *
        (1 - (p : ℂ) ^ (-1 - (b + c)) - (p : ℂ) ^ (-1 - (a + d)) + (p : ℂ) ^ (-1 - (c + d)))) /
      ((1 - (p : ℂ) ^ (-1 - (b + c))) * (1 - (p : ℂ) ^ (-1 - (a + d)))) else 1

open Classical in
/-- Reciprocal of zeta, set to zero at the pole. -/
def izf (s : ℂ) : ℂ := if s = 1 then 0 else (riemannZeta s)⁻¹

/-- The ratios main-term kernel. -/
def Yker (a b c d : ℂ) : ℂ := riemannZeta (1 + a + b) * riemannZeta (1 + c + d) *
    izf (1 + a + d) * izf (1 + b + c) * Aker a b c d

/-- The factor in the functional equation `zeta s = chi s * zeta (1 - s)`. -/
def chi (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (s - 1 / 2) * Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)

/-- The ratios hypothesis of the frozen statement, with the local definitions named. -/
def RC (ω : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C Q₀ : ℝ, 0 < C ∧ 2 ≤ Q₀ ∧
    ∀ Q : ℝ, Q₀ ≤ Q → ∀ a b u v : ℂ, 1 / Real.log Q ≤ a.re → a.re ≤ 1 / 16 →
      1 / Real.log Q ≤ b.re → b.re ≤ 1 / 16 → max |a.im| |b.im| ≤ Q ^ (1 / 2 : ℝ) →
      ‖u‖ ≤ min (1 / 100) (min (a.re / 2) (b.re / 2)) →
      ‖v‖ ≤ min (1 / 100) (min (a.re / 2) (b.re / 2)) →
      IntervalIntegrable (fun x : ℝ =>
        riemannZeta (1 / 2 + (a + u) + (x : ℂ) * Complex.I) *
            riemannZeta (1 / 2 + (b + v) + ((-x : ℝ) : ℂ) * Complex.I) /
          (riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I) *
            riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * Complex.I))) MeasureTheory.volume 0 Q ∧
      ‖(∫ x in (0 : ℝ)..Q,
            riemannZeta (1 / 2 + (a + u) + (x : ℂ) * Complex.I) *
                riemannZeta (1 / 2 + (b + v) + ((-x : ℝ) : ℂ) * Complex.I) /
              (riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I) *
                riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * Complex.I))) -
          (Q : ℂ) * Yker (a + u) (b + v) a b -
          Yker (-b - v) (-a - u) a b *
            (∫ x in (0 : ℝ)..Q, chi (1 / 2 + a + u + (x : ℂ) * Complex.I) *
              chi (1 / 2 + b + v - (x : ℂ) * Complex.I))‖ ≤ C * Q ^ (1 - ω + ε)

/-- Logarithmic derivative of the Riemann zeta function. -/
def Zl (s : ℂ) : ℂ := deriv riemannZeta s / riemannZeta s

/-- The diagonal main-term coefficient: `sum Lambda(n)^2 n^(-1-z)` continued. -/
def Pfun (z : ℂ) : ℂ := deriv Zl (1 + z) -
  ∑' p : ℕ, if Nat.Prime p then
    ((Real.log p : ℂ) * (p : ℂ) ^ (-1 - z) / (1 - (p : ℂ) ^ (-1 - z))) ^ 2 else 0

/-- The swapped main-term coefficient. -/
def Cfun (z : ℂ) : ℂ := riemannZeta (1 - z) * riemannZeta (1 + z) * Aker (-z) 0 0 z

/-- The power form of the integrated functional-equation factors. -/
def Wfun (H₁ H₂ : ℝ) (z : ℂ) : ℂ := ∫ x in H₁..H₂, ((x / (2 * Real.pi) : ℝ) : ℂ) ^ (-z)

/-- The combined main term on a block. -/
def Kmain (H₁ H₂ : ℝ) (z : ℂ) : ℂ :=
  ((H₂ - H₁ : ℝ) : ℂ) * Pfun z + Cfun z * Wfun H₁ H₂ z

/-- Block transform of the logarithmic derivative on the line `Re s = d`. -/
def Bfun (d H₁ H₂ τ : ℝ) : ℂ :=
  ∫ t in H₁..H₂, Zl ((d : ℂ) + (t : ℂ) * I) * Complex.exp (I * (t : ℂ) * (τ : ℂ))

/-- First Riesz mean of the von Mangoldt function. -/
def psi1 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - n)

/-- The integrand of the explicit formula on the line `Re s = d`. -/
def explicitIntegrand (d x t : ℝ) : ℂ :=
  Zl ((d : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((d : ℂ) + (t : ℂ) * I + 1) /
    (((d : ℂ) + (t : ℂ) * I) * ((d : ℂ) + (t : ℂ) * I + 1))

/-- The integrand of the pole correction. -/
def poleIntegrand (d x t : ℝ) : ℂ :=
  (x : ℂ) ^ ((d : ℂ) + (t : ℂ) * I + 1) /
    (((d : ℂ) + (t : ℂ) * I - 1) * ((d : ℂ) + (t : ℂ) * I) * ((d : ℂ) + (t : ℂ) * I + 1))

/-- The pole correction term (not evaluated; it is small after second differences). -/
def Jfun (d x : ℝ) : ℂ := (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, poleIntegrand d x t

/-- Real version of the test function `phi_M`: a triangle convolved with a Gaussian. -/
def phiR (M s : ℝ) : ℝ :=
  (1 / (Real.sqrt Real.pi * M)) *
    ∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M, Real.exp (-(s + y - y') ^ 2)

/-- Entire extension of `phiR`. -/
def phiM (M : ℝ) (s : ℂ) : ℂ :=
  (1 / ((Real.sqrt Real.pi : ℂ) * (M : ℂ))) *
    ∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M, Complex.exp (-(s + (y : ℂ) - (y' : ℂ)) ^ 2)

/-- The nonnegative window whose Fourier transform is `2 pi phi_M`. -/
def PhiK (M v : ℝ) : ℝ :=
  (1 / M) * ‖∫ y in (0 : ℝ)..M, Complex.exp (I * (v : ℂ) * (y : ℂ))‖ ^ 2 * Real.exp (-v ^ 2 / 4)

end

end GouLegendre
