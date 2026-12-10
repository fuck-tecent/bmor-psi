import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Model.DeviationEvent

/- Quantitative adaptation of the cut-off and divisor calculations in Taskd7633,
lines 7681-7755. Original goldbach-frontier work by Andrew D. Droll and contributors.
Apache-2.0. The old private proofs are copied here under a distinct namespace. -/
namespace Goldbach.GlobalDeviation

open Filter Finset Goldbach.Linnik
open scoped Topology
noncomputable section

set_option maxHeartbeats 4000000 in
private lemma cutoff_power_lower {X : ℕ} (hX : 8 ≤ X) :
    0 < Q₀ X ∧ (X : ℝ) ^ (1 / 12 : ℝ) / 2 ≤ (Q₀ X : ℝ) ^ (1 / 4 : ℝ) := by
  have hX0 : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX3 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      _ = (8 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hX) (by norm_num)
  have hf : (X : ℝ) ^ (1 / 3 : ℝ) < (Q₀ X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hQ : (X : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (Q₀ X : ℝ) := by linarith
  have hQ0 : (0 : ℝ) < (Q₀ X : ℝ) := by linarith
  refine ⟨Nat.cast_pos.mp hQ0, ?_⟩
  have h2pow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  calc
    _ ≤ (X : ℝ) ^ (1 / 12 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2pow
    _ = ((X : ℝ) ^ (1 / 3 : ℝ) / 2) ^ (1 / 4 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hX0.le]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hQ (by norm_num)

set_option maxHeartbeats 4000000 in
private lemma divisors_uniform_power :
    ∃ B : ℝ, 0 < B ∧ ∀ X n : ℕ, 0 < n → n ≤ Y X →
      (n.divisors.card : ℝ) ≤ B * (X : ℝ) ^ (1 / 24 : ℝ) := by
  obtain ⟨A, hA, hdiv⟩ := card_divisors_pow_le 24
  refine ⟨(2 * A) ^ (1 / 24 : ℝ), by positivity, fun X n hn hXY => ?_⟩
  have hX : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hXY
  calc
    (n.divisors.card : ℝ) =
        ((n.divisors.card : ℝ) ^ (24 : ℕ)) ^ (1 / 24 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    _ ≤ ((2 * A) * (X : ℝ)) ^ (1 / 24 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      calc
        _ ≤ A * (n : ℝ) := hdiv n hn.ne'
        _ ≤ A * (2 * (X : ℝ)) := mul_le_mul_of_nonneg_left hX hA.le
        _ = _ := by ring
    _ = _ := Real.mul_rpow (by positivity) (Nat.cast_nonneg _)

theorem series_eq_S {n : ℕ} (hn : 0 < n) (he : Even n) :
    Goldbach.Linnik.series n = S n := by
  rw [Goldbach.Linnik.series, if_pos ⟨hn, he⟩,
    Goldbach.Linnik.localMass_eq_shiftFactor hn.ne']
  rfl

set_option maxHeartbeats 4000000 in
theorem singularTrunc_deviation_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X n : ℕ, 8 ≤ X → 0 < n → n ≤ Y X → Even n →
      |Goldbach.ModelCount.sing (Q₀ X) n - S n| ≤
        K * (X : ℝ) ^ (-(1 / 24 : ℝ)) := by
  obtain ⟨K, hK, htail⟩ := Goldbach.Linnik.singular_uniform_bound Goldbach.lk_twin_of
  obtain ⟨B, hB, hdiv⟩ := divisors_uniform_power
  refine ⟨2 * K * B, by positivity, ?_⟩
  intro X n hX hn hnX he
  have hX0 : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ := cutoff_power_lower hX
  have hRpow : 0 < (Q₀ X : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hQ.1) _
  rw [Goldbach.GeneralTargets.sing_eq_singularTrunc, ← series_eq_S hn he]
  calc
    _ ≤ K * (n.divisors.card : ℝ) / (Q₀ X : ℝ) ^ (1 / 4 : ℝ) :=
      htail n (Q₀ X) hn he hQ.1
    _ ≤ K * (B * (X : ℝ) ^ (1 / 24 : ℝ)) / (Q₀ X : ℝ) ^ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiv X n hn hnX) hK) hRpow.le
    _ ≤ K * (B * (X : ℝ) ^ (1 / 24 : ℝ)) / ((X : ℝ) ^ (1 / 12 : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hQ.2
    _ = (2 * K * B) * (X : ℝ) ^ (-(1 / 24 : ℝ)) := by
      have hratio : (X : ℝ) ^ (1 / 24 : ℝ) / (X : ℝ) ^ (1 / 12 : ℝ) =
          (X : ℝ) ^ (-(1 / 24 : ℝ)) := by
        rw [← Real.rpow_sub hX0]
        norm_num
      rw [← hratio]
      ring

end
end Goldbach.GlobalDeviation
