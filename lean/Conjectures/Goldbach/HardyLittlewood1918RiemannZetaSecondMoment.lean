import Mathlib
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.Wrapper
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.RiemannZeta.CriticalSecondMomentError

theorem Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment : (letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ T : ℝ, 2 ≤ T →
        |MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) T))
            (fun t : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
          T * (Real.log (T / (2 * Real.pi)) + 2 * γ - 1)| ≤
          C * (T ^ (((1 : ℝ) / 2) + ε))) := by
  exact HardyLittlewoodWrapper.from_core
    AnalyticNumberTheory.RiemannZeta.riemannZeta_critical_second_moment_sharp
