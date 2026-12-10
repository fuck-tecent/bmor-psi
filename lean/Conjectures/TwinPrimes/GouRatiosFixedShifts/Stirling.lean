import Mathlib
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Defs
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Zeta.AnalyticToolsGammaStirling
import Conjectures.TwinPrimes.GouRatiosFixedShifts.StirlingAux1
import Conjectures.TwinPrimes.GouRatiosFixedShifts.StirlingAux2
import Conjectures.TwinPrimes.GouRatiosFixedShifts.StirlingAux3

/- Adapted from Conjectures.Goldbach.GouRatiosLegendreChebyshev.Stirling in Goldbach-Proofs, revision a072e191a. -/

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

open StirlingAux

theorem chi_line_continuous {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    Continuous fun x : ℝ => chi ((d : ℂ) + (x : ℂ) * I) :=
  chi_line_continuous_aux hd hd1

theorem chi_pair_continuous {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (r : ℝ) :
    Continuous fun x : ℝ => chi ((d : ℂ) + (x : ℂ) * I) * chi ((d : ℂ) + (r : ℂ) * I - (x : ℂ) * I) :=
  chi_pair_continuous_aux hd hd1 r

/-- Stirling: the integrated product of functional-equation factors is the power form,
up to `O(1 + |r|)`. -/
theorem chi_pair_integral {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) :
    ∃ C : ℝ, 0 < C ∧ ∀ H₁ H₂ r : ℝ, 8 ≤ H₁ → H₁ ≤ H₂ → H₂ ≤ 2 * H₁ → |r| ≤ H₁ ^ (1 / 2 : ℝ) →
      ‖(∫ x in H₁..H₂, chi (((1 / 2 + η : ℝ) : ℂ) + (x : ℂ) * I) *
            chi (((1 / 2 + η : ℝ) : ℂ) + (r : ℂ) * I - (x : ℂ) * I)) -
          Wfun H₁ H₂ (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)‖ ≤ C * (1 + |r|) := by
  refine ⟨400 * Real.exp 9, by positivity, ?_⟩
  intro H₁ H₂ r hH1 hH12 hH2 hr
  have hH0 : 0 < H₁ := by linarith
  have hr2 : |r| ≤ H₁ / 2 := by
    refine hr.trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  have hfc := chi_pair_continuous (d := 1 / 2 + η) (by linarith) (by linarith) r
  have hpc : ContinuousOn (pfunZ (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)) (Set.uIcc H₁ H₂) := by
    intro x hx
    rw [Set.uIcc_of_le hH12] at hx
    exact (pfunZ_hasDerivAt _ (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hW : Wfun H₁ H₂ (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) =
      ∫ x in H₁..H₂, pfunZ (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) x := by
    unfold Wfun
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hH12] at hx
    exact cpow_eq_pfunZ _ (by linarith [hx.1])
  rw [hW, ← intervalIntegral.integral_sub (hfc.intervalIntegrable _ _) hpc.intervalIntegrable]
  exact chi_pair_integral_aux hη hη' hH1 hH12 hH2 hr2

end

end GouLegendre
