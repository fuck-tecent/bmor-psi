import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.NumberTheory.LSeries.HardyZ
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsTransforms
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsSummationEulerMaclaurin
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.DirichletSeriesVerticalOrder

/- Adapted from AnalyticNumberTheory.RiemannZeta.AsymptoticsAndMeans, lixiang90 and contributors, Apache 2.0. -/
open Complex Real Filter MeasureTheory Set Asymptotics
open scoped Topology Nat ComplexConjugate
open AnalyticNumberTheory.AnalyticTools
open AnalyticNumberTheory.AnalyticTools.Summation
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.RiemannZeta

section Helpers

end Helpers

section HurwitzEulerMaclaurin

end HurwitzEulerMaclaurin

section ApproximateDirichletPolynomial

end ApproximateDirichletPolynomial

section MeanSquareCriticalHalfPlane

lemma continuous_riemannZeta_half :
    Continuous fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hne1 : ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
  have hlin : Continuous fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hz : ContinuousAt riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    (differentiableAt_riemannZeta hne1).continuousAt
  exact hz.comp_of_eq (hlin.continuousAt (x := t)) rfl

end MeanSquareCriticalHalfPlane

end AnalyticNumberTheory.RiemannZeta
