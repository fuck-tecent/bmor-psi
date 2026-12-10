import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Support.P12Compat
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SieveSpectralMass
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SieveEulerProduct

/- Absolute total spectral mass; the finite Euler bound is proved, not assumed. -/
noncomputable section
namespace KcNpcShift
open Erdos12Proof
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (m : ι → ℕ) [∀ i, NeZero (m i)]

theorem scaled_spectrum_mass_bound (hm : ∀ i, 1 < m i)
    (hinj : Function.Injective m) (R : ℝ) (hR : 1 < R) :
    (∑ k : ComplexSieveCube m with (spectralDenominator m k : ℝ) < R ^ 2,
      |sieveMass m R * integerSieveCoefficient m R k|) ≤ Real.exp 4 * R ^ 4 := by
  have he := finite_moduli_euler_product_le_exp_four m (fun i => hm i) hinj
  calc
    _ ≤ R ^ 4 * ∏ i, (1 + 4 / (m i : ℝ) ^ 2) :=
      scaled_spectrum_mass_product_bound m hm R hR
    _ ≤ R ^ 4 * Real.exp 4 := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := mul_comm _ _

theorem scaled_spectrum_denominator_mass_bound (hm : ∀ i, 1 < m i)
    (hinj : Function.Injective m) (R : ℝ) (hR : 1 < R) :
    (∑ k : ComplexSieveCube m with (spectralDenominator m k : ℝ) < R ^ 2,
      (spectralDenominator m k : ℝ) *
        |sieveMass m R * integerSieveCoefficient m R k|) ≤ Real.exp 4 * R ^ 6 := by
  have he := finite_moduli_euler_product_le_exp_four m (fun i => hm i) hinj
  calc
    _ ≤ R ^ 6 * ∏ i, (1 + 4 / (m i : ℝ) ^ 2) :=
      scaled_spectrum_denominator_mass_product_bound m hm R hR
    _ ≤ R ^ 6 * Real.exp 4 := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := mul_comm _ _

end KcNpcShift
