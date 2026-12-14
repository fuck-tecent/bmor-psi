import Mathlib.NumberTheory.LSeries.HardyZ
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.RiemannZeta
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.SuccPred.Int
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.Lemmas
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.SumCoeff

/- Derived from PaperLib.NumberTheory.CriticalLineMoments.Defs at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Authors: The PaperLib contributors
-/
section
open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped Interval
namespace RiemannZeta
noncomputable def zetaMeanSq (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
theorem zetaMeanSq_def (T : ℝ) :
    zetaMeanSq T =
      ∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
  rfl
noncomputable def hardyLittlewoodMain (T : ℝ) : ℝ :=
  T * Real.log T + (2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)) * T
theorem hardyLittlewoodMain_def (T : ℝ) :
    hardyLittlewoodMain T =
      T * Real.log T + (2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)) * T :=
  rfl
theorem continuous_riemannZeta_half_add_mul_I :
    Continuous fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hne : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  exact (differentiableAt_riemannZeta hne).continuousAt.comp
    (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * Complex.I) (by fun_prop)
theorem continuous_norm_riemannZeta_half_add_mul_I_sq :
    Continuous fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
  (continuous_riemannZeta_half_add_mul_I.norm).pow 2
theorem hasDerivAt_zetaMeanSq (T : ℝ) :
    HasDerivAt zetaMeanSq (‖riemannZeta ((1 / 2 : ℂ) + (T : ℂ) * Complex.I)‖ ^ 2) T := by
  change HasDerivAt
    (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
    (‖riemannZeta ((1 / 2 : ℂ) + (T : ℂ) * Complex.I)‖ ^ 2) T
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_norm_riemannZeta_half_add_mul_I_sq.intervalIntegrable 0 T)
    continuous_norm_riemannZeta_half_add_mul_I_sq.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_norm_riemannZeta_half_add_mul_I_sq.continuousAt
theorem continuous_zetaMeanSq : Continuous zetaMeanSq :=
  continuous_iff_continuousAt.mpr fun T ↦ (hasDerivAt_zetaMeanSq T).continuousAt
end RiemannZeta
