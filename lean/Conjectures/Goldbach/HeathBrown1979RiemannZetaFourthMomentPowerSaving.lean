import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.Assembly

theorem Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving : (letI := Classical.propDecidable;
    ∃ a3 a2 a1 a0 : ℝ,
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ T : ℝ, 2 ≤ T →
            |MeasureTheory.integral
                (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) T))
                (fun t : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4) -
              T * ((1 / (2 * Real.pi ^ 2)) * (Real.log T) ^ 4 +
                a3 * (Real.log T) ^ 3 + a2 * (Real.log T) ^ 2 +
                a1 * Real.log T + a0)| ≤
              C * T ^ (((7 : ℝ) / 8) + ε)) :=
  HeathBrown1979.main_heath_brown_1979
