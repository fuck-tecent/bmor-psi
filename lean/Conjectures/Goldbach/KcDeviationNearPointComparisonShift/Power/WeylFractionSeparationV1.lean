import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SourceComparison

namespace KcNpcShift

theorem fraction_nonresonant_lower (q a b : ℕ) (ξ : ℝ) (hb : 0 < b)
    (hξ : ξ = (a : ℝ) / (b : ℝ))
    (hno : ∀ n : ℤ, (q : ℝ) * ξ ≠ (n : ℝ)) :
    (2 : ℝ) / (b : ℝ) ≤ ‖1 - KcNpc.eK ((q : ℝ) * ξ)‖ := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hfrac : ((q * a : ℕ) : ℝ) / (b : ℝ) = (q : ℝ) * ξ := by
    rw [Nat.cast_mul, hξ, mul_div_assoc]
  have hsep : ∀ n : ℤ, 1 / (b : ℝ) ≤ |(q : ℝ) * ξ - (n : ℝ)| := by
    intro n
    have hn : ((q * a : ℕ) : ℝ) / (b : ℝ) - (0 : ℝ) / (1 : ℝ) ≠ (n : ℝ) := by
      simpa only [zero_div, sub_zero, hfrac] using hno n
    have hh := Erdos12Proof.fraction_integer_separation (q * a) 0 b 1 hb (by decide) n hn
    simpa only [Nat.cast_zero, Nat.cast_one, mul_one, zero_div, sub_zero, hfrac] using hh
  have hc := KcNpc.model_eK_sub_one_ge ((q : ℝ) * ξ) (1 / (b : ℝ))
    (by positivity) hsep
  calc
    (2 : ℝ) / (b : ℝ) = 2 * (1 / (b : ℝ)) := by ring
    _ ≤ ‖KcNpc.eK ((q : ℝ) * ξ) - 1‖ := hc
    _ = ‖1 - KcNpc.eK ((q : ℝ) * ξ)‖ := norm_sub_rev _ _

theorem spectral_nonresonant_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)]
    (k : Erdos12Proof.ComplexSieveCube m) (q : ℕ)
    (hnot : Erdos12Proof.unitExp ((q : ℝ) * Erdos12Proof.sieveFrequency m k) ≠ 1) :
    (2 : ℝ) / (Erdos12Proof.spectralDenominator m k : ℝ) ≤
      ‖1 - KcNpc.eK ((q : ℝ) * Erdos12Proof.sieveFrequency m k)‖ := by
  apply fraction_nonresonant_lower q (Erdos12Proof.spectralNumerator m k)
    (Erdos12Proof.spectralDenominator m k) (Erdos12Proof.sieveFrequency m k)
    (Erdos12Proof.spectralDenominator_pos m k) (Erdos12Proof.sieveFrequency_eq_fraction m k)
  intro n hn
  apply hnot
  rw [hn, Erdos12Proof.unitExp_int]

end KcNpcShift
