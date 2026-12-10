import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Support.P12Compat

/- Source: Erdos12Proof, public P12 source a7b63611e7b3c6a9f580770c6551546b450dedb81cbce7905763c12032e9e389.
Apache-2.0 source attribution is retained by the infrastructure source notice.
Only positive-mass scaling and exact finite product algebra are added here. -/
noncomputable section
namespace KcNpcShift
open Erdos12Proof

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (m : ι → ℕ) [∀ i, NeZero (m i)]

/-- The original tensor estimate after cancelling the positive sieve mass. -/
theorem scaled_integerSieveCoefficient_tensor_bound
    (hm : ∀ i, 1 < m i) (R : ℝ) (hR : 1 < R)
    (k : ComplexSieveCube m) :
    |sieveMass m R * integerSieveCoefficient m R k| ≤
      (4 : ℝ) ^ (frequencySupport m k).card *
        tensorWeight (fun i => sieveLocalWeight (m i)) (frequencySupport m k) := by
  have hG : 0 < sieveMass m R := sieveMass_pos hm hR
  have hb : |integerSieveCoefficient m R k| ≤
      ((4 : ℝ) ^ (frequencySupport m k).card *
        tensorWeight (fun i => sieveLocalWeight (m i)) (frequencySupport m k)) /
          sieveMass m R := by
    exact normalizedSieveCoefficient_bound (fun i => sieveLocalWeight (m i))
      (fun i => (sieveLocalWeight_pos (hm i)).le)
      (fun i => sieveLocalWeight_le_one (hm i))
      (sieveSupport m R) (sieveSupport_empty hR)
      (sieveSupport_downwardClosed (fun i => (hm i).le) R) (frequencySupport m k)
  calc
    _ = sieveMass m R * |integerSieveCoefficient m R k| := by
      rw [abs_mul, abs_of_pos hG]
    _ = |integerSieveCoefficient m R k| * sieveMass m R := mul_comm _ _
    _ ≤ _ := (le_div_iff₀ hG).mp hb

/-- Exact product form; no primality or reduced-frequency assertion is used. -/
theorem scaled_tensorWeight_eq_product (S : Finset ι) :
    (4 : ℝ) ^ S.card * tensorWeight (fun i => sieveLocalWeight (m i)) S =
      ∏ i ∈ S, (4 / ((m i : ℝ) - 1)) := by
  simp only [tensorWeight, sieveLocalWeight, div_eq_mul_inv, one_mul,
    Finset.prod_mul_distrib, Finset.prod_const]

theorem scaled_integerSieveCoefficient_product_bound
    (hm : ∀ i, 1 < m i) (R : ℝ) (hR : 1 < R)
    (k : ComplexSieveCube m) :
    |sieveMass m R * integerSieveCoefficient m R k| ≤
      ∏ i ∈ frequencySupport m k, (4 / ((m i : ℝ) - 1)) := by
  calc
    _ ≤ (4 : ℝ) ^ (frequencySupport m k).card *
        tensorWeight (fun i => sieveLocalWeight (m i)) (frequencySupport m k) :=
      scaled_integerSieveCoefficient_tensor_bound m hm R hR k
    _ = _ := scaled_tensorWeight_eq_product m (frequencySupport m k)

/-- The published inverse-square-root spectral bound also scales without a mass loss. -/
theorem scaled_integerSieveCoefficient_sqrt_bound
    (hm : ∀ i, 25 ≤ m i) (R : ℝ) (hR : 1 < R)
    (k : ComplexSieveCube m) :
    |sieveMass m R * integerSieveCoefficient m R k| ≤
      1 / Real.sqrt (spectralDenominator m k : ℝ) := by
  have hm1 : ∀ i, 1 < m i := by
    intro i
    have := hm i
    omega
  have hG : 0 < sieveMass m R := sieveMass_pos hm1 hR
  have hb := integerSieveCoefficient_bound m hm R hR k
  calc
    _ = sieveMass m R * |integerSieveCoefficient m R k| := by
      rw [abs_mul, abs_of_pos hG]
    _ ≤ sieveMass m R *
        (1 / (sieveMass m R * Real.sqrt (spectralDenominator m k : ℝ))) :=
      mul_le_mul_of_nonneg_left hb hG.le
    _ = (sieveMass m R * (sieveMass m R)⁻¹) *
        (Real.sqrt (spectralDenominator m k : ℝ))⁻¹ := by
      rw [one_div, mul_inv_rev]
      ring
    _ = _ := by
      rw [mul_inv_cancel₀ hG.ne', one_mul, one_div]

end KcNpcShift
