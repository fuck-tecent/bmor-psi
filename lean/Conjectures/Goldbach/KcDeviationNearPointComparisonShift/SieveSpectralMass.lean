import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Support.P12Compat
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.ScaleCoefficientBounds
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SieveResonance

/- Finite exact spectral mass bounds; the denominator is the original P12 product. -/
noncomputable section
namespace KcNpcShift
open Erdos12Proof

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (m : ι → ℕ) [∀ i, NeZero (m i)]

private theorem support_ratio_eq (k : ComplexSieveCube m) :
    (∏ i ∈ frequencySupport m k, (4 / ((m i : ℝ) - 1))) /
        (spectralDenominator m k : ℝ) ^ 2 =
      ∏ i ∈ frequencySupport m k,
        (4 / (((m i : ℝ) - 1) * (m i : ℝ) ^ 2)) := by
  simp only [spectralDenominator, Nat.cast_prod]
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [div_div]

/-- A full-cube bound, not only a count of the truncated spectrum. -/
theorem scaled_inverse_square_spectral_sum
    (hm : ∀ i, 1 < m i) (R : ℝ) (hR : 1 < R) :
    (∑ k : ComplexSieveCube m,
      |sieveMass m R * integerSieveCoefficient m R k| /
        (spectralDenominator m k : ℝ) ^ 2) ≤
      ∏ i, (1 + 4 / (m i : ℝ) ^ 2) := by
  classical
  let a (i : ι) : ℝ := 4 / (((m i : ℝ) - 1) * (m i : ℝ) ^ 2)
  calc
    _ ≤ ∑ k : ComplexSieveCube m, ∏ i ∈ frequencySupport m k, a i := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ ≤ (∏ i ∈ frequencySupport m k, (4 / ((m i : ℝ) - 1))) /
              (spectralDenominator m k : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right
            (scaled_integerSieveCoefficient_product_bound m hm R hR k) (sq_nonneg _)
        _ = _ := support_ratio_eq m k
    _ = ∏ i, (1 + ((m i : ℝ) - 1) * a i) := by
      simpa using restricted_frequency_product_sum m Finset.univ a
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      have hmi : (1 : ℝ) < m i := by exact_mod_cast hm i
      have hn : (m i : ℝ) - 1 ≠ 0 := by linarith
      have hn0 : (m i : ℝ) ≠ 0 := by linarith
      dsimp [a]
      field_simp [hn, hn0] <;> ring

/-- Total scaled coefficient mass of the actual truncated spectrum. -/
theorem scaled_spectrum_mass_product_bound
    (hm : ∀ i, 1 < m i) (R : ℝ) (hR : 1 < R) :
    (∑ k : ComplexSieveCube m with (spectralDenominator m k : ℝ) < R ^ 2,
      |sieveMass m R * integerSieveCoefficient m R k|) ≤
      R ^ 4 * ∏ i, (1 + 4 / (m i : ℝ) ^ 2) := by
  classical
  let w (k : ComplexSieveCube m) : ℝ :=
    |sieveMass m R * integerSieveCoefficient m R k| /
      (spectralDenominator m k : ℝ) ^ 2
  have hw (k : ComplexSieveCube m) : 0 ≤ w k := by dsimp [w]; positivity
  have hsub :
      (Finset.univ.filter (fun k : ComplexSieveCube m =>
        (spectralDenominator m k : ℝ) < R ^ 2)) ⊆ Finset.univ :=
    fun _ hk => (Finset.mem_filter.mp hk).1
  calc
    _ ≤ ∑ k : ComplexSieveCube m with (spectralDenominator m k : ℝ) < R ^ 2,
        R ^ 4 * w k := by
      apply Finset.sum_le_sum
      intro k hk
      have hb : (spectralDenominator m k : ℝ) < R ^ 2 := (Finset.mem_filter.mp hk).2
      have hb0 : (0 : ℝ) < spectralDenominator m k := by
        exact_mod_cast spectralDenominator_pos m k
      have hb2 : (spectralDenominator m k : ℝ) ^ 2 ≤ R ^ 4 := by
        calc
          _ ≤ (R ^ 2) ^ 2 := pow_le_pow_left₀ hb0.le hb.le 2
          _ = _ := by ring
      calc
        _ = (spectralDenominator m k : ℝ) ^ 2 * w k := by
          dsimp [w]
          field_simp [ne_of_gt hb0] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hb2 (hw k)
    _ = R ^ 4 * (∑ k : ComplexSieveCube m with
        (spectralDenominator m k : ℝ) < R ^ 2, w k) := by rw [Finset.mul_sum]
    _ ≤ R ^ 4 * ∑ k : ComplexSieveCube m, w k := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw k)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (scaled_inverse_square_spectral_sum m hm R hR) (by positivity)

/-- Denominator-weighted total mass, still on the original unshortened spectrum. -/
theorem scaled_spectrum_denominator_mass_product_bound
    (hm : ∀ i, 1 < m i) (R : ℝ) (hR : 1 < R) :
    (∑ k : ComplexSieveCube m with (spectralDenominator m k : ℝ) < R ^ 2,
      (spectralDenominator m k : ℝ) *
        |sieveMass m R * integerSieveCoefficient m R k|) ≤
      R ^ 6 * ∏ i, (1 + 4 / (m i : ℝ) ^ 2) := by
  classical
  let w (k : ComplexSieveCube m) : ℝ :=
    |sieveMass m R * integerSieveCoefficient m R k| /
      (spectralDenominator m k : ℝ) ^ 2
  have hw (k : ComplexSieveCube m) : 0 ≤ w k := by dsimp [w]; positivity
  have hsub :
      (Finset.univ.filter (fun k : ComplexSieveCube m =>
        (spectralDenominator m k : ℝ) < R ^ 2)) ⊆ Finset.univ :=
    fun _ hk => (Finset.mem_filter.mp hk).1
  calc
    _ ≤ ∑ k : ComplexSieveCube m with (spectralDenominator m k : ℝ) < R ^ 2,
        R ^ 6 * w k := by
      apply Finset.sum_le_sum
      intro k hk
      have hb : (spectralDenominator m k : ℝ) < R ^ 2 := (Finset.mem_filter.mp hk).2
      have hb0 : (0 : ℝ) < spectralDenominator m k := by
        exact_mod_cast spectralDenominator_pos m k
      have hb3 : (spectralDenominator m k : ℝ) ^ 3 ≤ R ^ 6 := by
        calc
          _ ≤ (R ^ 2) ^ 3 := pow_le_pow_left₀ hb0.le hb.le 3
          _ = _ := by ring
      calc
        _ = (spectralDenominator m k : ℝ) ^ 3 * w k := by
          dsimp [w]
          field_simp [ne_of_gt hb0] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hb3 (hw k)
    _ = R ^ 6 * (∑ k : ComplexSieveCube m with
        (spectralDenominator m k : ℝ) < R ^ 2, w k) := by rw [Finset.mul_sum]
    _ ≤ R ^ 6 * ∑ k : ComplexSieveCube m, w k := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw k)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (scaled_inverse_square_spectral_sum m hm R hR) (by positivity)

end KcNpcShift
