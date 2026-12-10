import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.Defs

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

/-- First difference of the explicit integrand in the `x` variable. -/
def d1E (d b Θ t : ℝ) : ℂ := explicitIntegrand d (b + Θ) t - explicitIntegrand d b t

/-- Second difference of the explicit integrand (trapezoid weight). -/
def d2E (d a₁ b₁ Θ t : ℝ) : ℂ :=
  explicitIntegrand d (b₁ + Θ) t - explicitIntegrand d b₁ t -
    explicitIntegrand d (a₁ + Θ) t + explicitIntegrand d a₁ t

/-- Second difference of the first Riesz mean. -/
def D2psi (a₁ b₁ Θ : ℝ) : ℝ := psi1 (b₁ + Θ) - psi1 b₁ - psi1 (a₁ + Θ) + psi1 a₁

/-- Second difference of the pole correction. -/
def D2J (d a₁ b₁ Θ : ℝ) : ℂ := Jfun d (b₁ + Θ) - Jfun d b₁ - Jfun d (a₁ + Θ) + Jfun d a₁

theorem d2E_eq_d1E (d a₁ b₁ Θ t : ℝ) : d2E d a₁ b₁ Θ t = d1E d b₁ Θ t - d1E d a₁ Θ t := by
  unfold d2E d1E
  ring

end

end GouLegendre
