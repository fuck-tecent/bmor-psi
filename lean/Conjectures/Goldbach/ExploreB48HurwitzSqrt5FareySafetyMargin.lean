import Mathlib

theorem Conjectures.Goldbach.ExploreB48HurwitzSqrt5FareySafetyMargin : (letI := Classical.propDecidable;
let phi : ℝ := (1 + Real.sqrt 5) / 2;
(phi ^ 2 = phi + 1 ∧ phi - phi⁻¹ = 1) ∧
((1 : ℝ) / 20 < (1 : ℝ) / 2 - 1 / Real.sqrt 5) ∧
(∀ (alpha : ℝ) (p : ℤ) (q : ℕ), 1 ≤ q →
  |alpha - (p : ℝ) / (q : ℝ)| ≤ 1 / (Real.sqrt 5 * (q : ℝ) ^ 2) →
  (1 : ℝ) / (20 * (q : ℝ) ^ 2) < (1 : ℝ) / (2 * (q : ℝ) ^ 2) - |alpha - (p : ℝ) / (q : ℝ)|)) := by
  classical
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hgt : (20 / 9 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h20 : (20 : ℝ) < 9 * Real.sqrt 5 := by nlinarith [hgt]
  dsimp only
  constructor
  · constructor
    · nlinarith [h5sq]
    · have h0 : (1 + Real.sqrt 5) / 2 ≠ 0 := by positivity
      field_simp [h0]
      nlinarith [h5sq]
  · constructor
    · have hrec : (1 : ℝ) / Real.sqrt 5 < 9 / 20 := by
        rw [div_lt_iff₀ hs0]
        nlinarith [hgt]
      linarith
    · intro alpha p q hq hx
      have hqR : (0 : ℝ) < (q : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
      have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      have hq2ne : (q : ℝ) ^ 2 ≠ 0 := ne_of_gt hq2
      have hdelta : (1 : ℝ) / (Real.sqrt 5 * (q : ℝ) ^ 2) <
          9 / (20 * (q : ℝ) ^ 2) := by
        have hden1 : 0 < Real.sqrt 5 * (q : ℝ) ^ 2 := mul_pos hs0 hq2
        have hden2 : 0 < 20 * (q : ℝ) ^ 2 := mul_pos (by norm_num) hq2
        rw [div_lt_div_iff₀ hden1 hden2]
        have hmul : 0 < (9 * Real.sqrt 5 - 20) * (q : ℝ) ^ 2 :=
          mul_pos (by linarith) hq2
        nlinarith [hmul]
      have hx9 : |alpha - (p : ℝ) / (q : ℝ)| < 9 / (20 * (q : ℝ) ^ 2) :=
        lt_of_le_of_lt hx hdelta
      have hA : 20 * (q : ℝ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hq2ne
      have hB : 2 * (q : ℝ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hq2ne
      have hEq : (1 : ℝ) / (20 * (q : ℝ) ^ 2) + 9 / (20 * (q : ℝ) ^ 2) =
          1 / (2 * (q : ℝ) ^ 2) := by
        field_simp [hA, hB]
        ring
      have hleft : (1 : ℝ) / (20 * (q : ℝ) ^ 2) +
          |alpha - (p : ℝ) / (q : ℝ)| ≤
          (1 : ℝ) / (20 * (q : ℝ) ^ 2) + 9 / (20 * (q : ℝ) ^ 2) := by
        linarith [hx9]
      rw [lt_sub_iff_add_lt]
      linarith [hleft, hEq]
