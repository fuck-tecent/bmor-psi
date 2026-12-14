import Mathlib

open Finset

private theorem ordinary_artanh_bounds {a : ℝ} (positive : 0 < a) (terms : ℕ) :
    let y := 1 / (2 * a + 1)
    let series := ∑ k ∈ range terms, (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1)
    series ≤ Real.log (1 + a⁻¹) ∧
      Real.log (1 + a⁻¹) ≤ series + 2 / (2 * terms + 1) * y ^ (2 * terms + 1) / (1 - y ^ 2) := by
  dsimp only
  set y : ℝ := 1 / (2 * a + 1) with coordinate
  let f (k : ℕ) := (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1)
  have positiveY : 0 < y := by rw [coordinate]; positivity
  have lessOne : y < 1 := by rw [coordinate, div_lt_one (by positivity)]; linarith only [positive]
  have squareBound : y ^ 2 < 1 := by
    nlinarith only [positiveY, lessOne, mul_pos positiveY (sub_pos.mpr lessOne)]
  have sum : HasSum f (Real.log (1 + a⁻¹)) := Real.hasSum_log_one_add_inv positive
  have tail := (hasSum_nat_add_iff' terms).2 sum
  have geometric : HasSum
      (fun k : ℕ => 2 / (2 * terms + 1) * y ^ (2 * terms + 1) * (y ^ 2) ^ k)
      (2 / (2 * terms + 1) * y ^ (2 * terms + 1) / (1 - y ^ 2)) := by
    simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (by positivity) squareBound).mul_left
        (2 / (2 * terms + 1) * y ^ (2 * terms + 1))
  have bound (k : ℕ) :
      f (k + terms) ≤ 2 / (2 * terms + 1) * y ^ (2 * terms + 1) * (y ^ 2) ^ k := by
    have powers : y ^ (2 * (k + terms) + 1) = y ^ (2 * terms + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    have coeff : (2 : ℝ) * (1 / (2 * ((k + terms : ℕ) : ℝ) + 1)) ≤ 2 / (2 * terms + 1) := by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) k]
    unfold f
    rw [powers]
    calc
      _ ≤ (2 / (2 * terms + 1)) * (y ^ (2 * terms + 1) * (y ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_right coeff (by positivity)
      _ = _ := by ring
  change (∑ k ∈ range terms, f k) ≤ _ ∧ _ ≤ (∑ k ∈ range terms, f k) + _
  refine ⟨sum_le_hasSum _ (fun k _ => by unfold f; positivity) sum, ?_⟩
  linarith only [hasSum_le bound tail geometric]

private def ordinaryRationalLogStep (numerator denominator terms : ℕ) : ℚ × ℚ :=
  if numerator = denominator then (0, 0) else
    let y : ℚ := ((numerator : ℚ) - denominator) / (numerator + denominator)
    let series := ∑ k ∈ range terms, (2 : ℚ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1)
    (series, series + 2 / (2 * terms + 1) * y ^ (2 * terms + 1) / (1 - y ^ 2))

private theorem ordinaryRationalLogStep_sound {numerator denominator : ℕ}
    (positive : 0 < denominator) (ordered : denominator ≤ numerator) (terms : ℕ) :
    let interval := ordinaryRationalLogStep numerator denominator terms
    (interval.1 : ℝ) ≤ Real.log ((numerator : ℝ) / denominator) ∧
      Real.log ((numerator : ℝ) / denominator) ≤ (interval.2 : ℝ) := by
  dsimp only
  by_cases same : numerator = denominator
  · subst numerator
    have nonzero : (denominator : ℝ) ≠ 0 := (Nat.cast_pos.mpr positive).ne'
    simp [ordinaryRationalLogStep, div_self nonzero]
  have lower : (denominator : ℝ) < numerator := by
    exact_mod_cast lt_of_le_of_ne ordered (Ne.symm same)
  have denPositive : (0 : ℝ) < denominator := Nat.cast_pos.mpr positive
  have difference : 0 < (numerator : ℝ) - denominator := sub_pos.mpr lower
  let a := (denominator : ℝ) / ((numerator : ℝ) - denominator)
  have aPositive : 0 < a := div_pos denPositive difference
  have coordinate : 1 / (2 * a + 1) =
      ((numerator : ℝ) - denominator) / (numerator + denominator) := by
    dsimp [a]
    have sumPositive : 0 < (numerator : ℝ) + denominator := by positivity
    field_simp [difference.ne', sumPositive.ne']
    ring
  have argument : 1 + a⁻¹ = (numerator : ℝ) / denominator := by
    dsimp [a]
    rw [inv_div]
    field_simp [denPositive.ne']
    ring
  have bound := ordinary_artanh_bounds aPositive terms
  dsimp only at bound
  rw [coordinate, argument] at bound
  simp only [ordinaryRationalLogStep, ite_eq_right same]
  push_cast
  exact bound

private def ordinaryRationalLog (input scale terms : ℕ) : ℚ × ℚ :=
  let logTwo := ordinaryRationalLogStep 2 1 terms
  let remainder := ordinaryRationalLogStep input (2 ^ scale) terms
  ((scale : ℚ) * logTwo.1 + remainder.1, (scale : ℚ) * logTwo.2 + remainder.2)

private theorem ordinaryRationalLog_sound {input scale : ℕ}
    (ordered : 2 ^ scale ≤ input) (terms : ℕ) :
    let interval := ordinaryRationalLog input scale terms
    (interval.1 : ℝ) ≤ Real.log (input : ℝ) ∧ Real.log (input : ℝ) ≤ (interval.2 : ℝ) := by
  dsimp only [ordinaryRationalLog]
  push_cast
  have powPositive : 0 < (2 : ℕ) ^ scale := by positivity
  have logTwo := ordinaryRationalLogStep_sound (by decide : 0 < (1 : ℕ))
    (by decide : 1 ≤ (2 : ℕ)) terms
  norm_num only [Nat.cast_one, Nat.cast_ofNat, div_one] at logTwo
  have logRemainder := ordinaryRationalLogStep_sound powPositive ordered terms
  push_cast at logRemainder
  have identity : Real.log (input : ℝ) =
      (scale : ℝ) * Real.log 2 + Real.log ((input : ℝ) / 2 ^ scale) := by
    rw [Real.log_div (Nat.cast_pos.mpr (powPositive.trans_le ordered)).ne' (by positivity),
      Real.log_pow]
    ring
  rw [identity]
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_left logTwo.1 (Nat.cast_nonneg _)) logRemainder.1
  · exact add_le_add (mul_le_mul_of_nonneg_left logTwo.2 (Nat.cast_nonneg _)) logRemainder.2

theorem Conjectures.Goldbach.PortChenBinaryCutoffLogBound :
    (42.83 : ℝ) < Real.log (4000000000000000000 : ℝ) := by
  have lower := (ordinaryRationalLog_sound (input := 4000000000000000000) (scale := 61)
    (by decide : 2 ^ 61 ≤ (4000000000000000000 : ℕ)) 8).1
  have rounded :
      (4283 / 100 : ℚ) < (ordinaryRationalLog 4000000000000000000 61 8).1 := by
    decide +kernel
  have roundedReal :
      (42.83 : ℝ) < ((ordinaryRationalLog 4000000000000000000 61 8).1 : ℝ) := by
    have exactCast :
        ((4283 / 100 : ℚ) : ℝ) <
          ((ordinaryRationalLog 4000000000000000000 61 8).1 : ℝ) := by
      exact_mod_cast rounded
    have decimal : ((4283 / 100 : ℚ) : ℝ) = (42.83 : ℝ) := by norm_num
    simpa only [decimal] using exactCast
  exact roundedReal.trans_le (by exact_mod_cast lower)
