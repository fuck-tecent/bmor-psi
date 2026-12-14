import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Cost
import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.First
import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Four

namespace LargeBaseDigits
noncomputable section
open Finset Filter Maynard2019PrimesMissingDecimalDigit

theorem finish {C : ℝ} (hc : APControl C) : PrimeStatement := by
  apply sufficient
  intro q m hq hf hm hmq
  let cfg := realProfile hc hq hf hm hmq
  obtain ⟨K,_,hK⟩ := Sieving.eventually_harmanTypeISum_le cfg
  obtain ⟨J,_,hJ⟩ := Sieving.eventually_harmanTypeIISum_le cfg (by norm_num : (0:ℝ) < 1/4000)
  have hx := (tendsto_pow_atTop_atTop_of_one_lt hf.base).eventually (eventually_ge_atTop (2^40))
  have he (k : ℕ) : targetScale q m k = sieveMass q m k / k := average_mass hf.base m k
  constructor
  · apply (sifted_bound_iff hf.base _).mpr
    filter_upwards [eventually_ge_atTop K,hx] with k hk h
    rw [cutoff_eq h,he]
    have hp := sieveMass_pos hf.base hm k
    exact (hK k hk h).trans (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/20000 ≤ 1/4000)
      (by positivity : 0 ≤ sieveMass q m k / k))
  · apply (sifted_bound_iff hf.base _).mpr
    filter_upwards [eventually_ge_atTop J,hx] with k hk h
    rw [cutoff_eq h,he]
    exact hJ k hk h

end
end LargeBaseDigits
