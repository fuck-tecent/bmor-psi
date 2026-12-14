import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLConditionalDerivativeAnalyticContinuation
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLWeakStripDifferenceBound (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

open Complex Set

namespace DirichletLWeakStripDifferenceBound

variable {q : ℕ} [NeZero q]

theorem integral_deriv_LFunction_eq_sub
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (σ₁ σ₂ t : ℝ) :
    (∫ σ in σ₁..σ₂, deriv χ.LFunction (σ + t * I)) =
      χ.LFunction (σ₂ + t * I) - χ.LFunction (σ₁ + t * I) := by
  have diff : ∀ σ : ℝ, DifferentiableAt ℂ χ.LFunction (σ + t * I) := by
    intro σ
    exact χ.differentiable_LFunction hχ (σ + t * I)
  apply intervalIntegral.integral_deriv_eq_sub'
  · exact deriv_fun_re diff
  · intro σ _
    exact (diff σ).restrictScalars ℝ |>.comp σ
      (DifferentiableAt.add_const (c := t * I) (differentiableAt_ofReal σ))
  · have hderiv : Continuous (deriv χ.LFunction) :=
      ((χ.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ).deriv.continuous
    exact hderiv.continuousOn.comp
      (continuous_ofReal.continuousOn.add continuousOn_const) (mapsTo_image _ _)

end DirichletLWeakStripDifferenceBound
