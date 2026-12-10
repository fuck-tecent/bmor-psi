import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Support.P12Compat

/- The Selberg weight and spectral identities below specialize the published
Erdos P12 proof (source a7b63611e7b3c6a9f580770c6551546b450dedb81cbce7905763c12032e9e389).
Original authorship and Apache-2.0 provenance are retained; only normalization
by sieveMass is added for the present prime-power comparison. -/
noncomputable section
namespace KcNpcShift

open Erdos12Proof

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (m : ι → ℕ) [∀ i, NeZero (m i)]

def betaWeight (R : ℝ) (n : ℤ) : ℝ :=
  sieveMass m R * integerSieveMajorant m R n

def betaCoefficient (R : ℝ) (k : ComplexSieveCube m) : ℝ :=
  sieveMass m R * integerSieveCoefficient m R k

theorem betaWeight_nonneg (hm : ∀ i, 1 < m i) (R : ℝ) (hR : 1 < R) (n : ℤ) :
    0 ≤ betaWeight m R n :=
  mul_nonneg (sieveMass_pos hm hR).le (integerSieveMajorant_nonneg m R n)

theorem betaWeight_on_survivor (hm : ∀ i, 1 < m i) (R : ℝ) (hR : 1 < R)
    (n : ℤ) (hn : ∀ i, (n : ZMod (m i)) ≠ 0) :
    betaWeight m R n = sieveMass m R := by
  rw [betaWeight, integerSieveMajorant_eq_one m hm R hR n hn, mul_one]

theorem betaCoefficient_zero (hm : ∀ i, 1 < m i) (R : ℝ) (hR : 1 < R) :
    betaCoefficient m R 0 = 1 := by
  rw [betaCoefficient, integerSieveCoefficient_zero m hm R hR]
  exact mul_one_div_cancel (sieveMass_pos hm hR).ne'

theorem betaWeight_expansion (hm : ∀ i, 1 < m i) (R : ℝ) (hR : 0 < R) (n : ℤ) :
    (betaWeight m R n : ℂ) =
      ∑ k : ComplexSieveCube m with (spectralDenominator m k : ℝ) < R ^ 2,
        (betaCoefficient m R k : ℂ) * unitExp (n * sieveFrequency m k) := by
  simp only [betaWeight, betaCoefficient, Complex.ofReal_mul]
  rw [integerSieveMajorant_expansion m hm R hR n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact (mul_assoc _ _ _).symm

end KcNpcShift
