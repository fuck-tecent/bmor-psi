import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.RiemannZetaFourthMomentDyadicAsymptotic
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.DivisorProblemsDivisorSquareAsymptotic
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsDyadicAsymptotics

/- Adapted from AnalyticNumberTheory.RiemannZeta.FourthMomentAsymptotic, lixiang90 and contributors, Apache 2.0. -/
open Complex Real Filter MeasureTheory
open scoped Topology Asymptotics
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.DivisorProblems

namespace AnalyticNumberTheory.RiemannZeta

theorem fourthMoment_riemannZeta_dyadic_tendsto :
    Tendsto (fun T : ℝ => (∫ t in T..2*T, ‖riemannZeta ((1/2:ℂ)+t*I)‖^4) /
      (T*(Real.log T)^4)) atTop (𝓝 (1/(2*π^2))) := by
  have H := fourthMoment_dyadic_tendsto_of_diagonal (κ := 1/(4*π^2)) (by positivity) tendsto_divisor_square_harmonic
  convert H using 2
  ring

theorem fourthMoment_riemannZeta_tendsto :
    Tendsto (fun T : ℝ => (∫ t in (1:ℝ)..T, ‖riemannZeta ((1/2:ℂ)+t*I)‖^4) /
      (T*(Real.log T)^4)) atTop (𝓝 (1/(2*π^2))) :=
  integral_from_one_of_dyadic_asymptotic (f := fun t : ℝ => ‖riemannZeta ((1/2:ℂ)+t*I)‖^4)
    (continuous_riemannZeta_half.norm.pow 4) 4 fourthMoment_riemannZeta_dyadic_tendsto

theorem fourthMoment_riemannZeta_equivalent :
    Asymptotics.IsEquivalent atTop (fun T : ℝ => ∫ t in (1:ℝ)..T, ‖riemannZeta ((1/2:ℂ)+t*I)‖^4)
      (fun T : ℝ => T*(Real.log T)^4/(2*π^2)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have h := fourthMoment_riemannZeta_tendsto.mul_const (2*π^2)
  rw [one_div_mul_cancel (show 2*π^2 ≠ 0 by positivity)] at h
  exact h.congr (fun T => by simp only [Pi.div_apply,div_eq_mul_inv,mul_inv_rev,inv_inv]; ring)

end AnalyticNumberTheory.RiemannZeta
