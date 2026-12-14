import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorWeil

namespace HeathBrown1979

open Real MeasureTheory

noncomputable section

def gaussWin (A B G t : ℝ) : ℝ :=
  (1 / (Real.sqrt Real.pi * G)) * ∫ u in A..B, Real.exp (-((t - u) / G) ^ 2)

theorem shifted_divisor_gauss_window_bound :
    ∃ b2 b1 b0 : ℝ,
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ T : ℝ, 4 ≤ T →
            let G := T ^ ((7 : ℝ) / 8)
            |(∫ t in (T / 4)..(2 * T), gaussWin (T / 2) T G t * offDiagSum t) -
              (∫ t in (T / 4)..(2 * T), gaussWin (T / 2) T G t *
                (b2 * (Real.log t) ^ 2 + b1 * Real.log t + b0))| ≤
              C * T ^ (((7 : ℝ) / 8) + ε) := by
  exact shifted_divisor_gauss_window_of_perShiftWeil shifted_divisor_osc_asymp

theorem single_gauss_offDiag_bound :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ T u : ℝ, 4 ≤ T → T / 4 ≤ u → u ≤ 2 * T →
          let G := T ^ ((7 : ℝ) / 8)
          |∫ t in (T / 8)..(3 * T), Real.exp (-((t - u) / G) ^ 2) * offDiagSum t| ≤
            C * G * T ^ ε := by
  exact single_gauss_offDiag_of_perShiftWeil shifted_divisor_osc_asymp

end

end HeathBrown1979
