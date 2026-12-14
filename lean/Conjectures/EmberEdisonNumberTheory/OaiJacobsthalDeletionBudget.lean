import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiJacobsthalDeletionBudget :
    (∀ Y Z : ℕ, let T : ℕ := Y / (Z + 1) + 1
      ((Y : ℝ) / ((Z : ℝ) + 1) ≤ (T : ℝ) ∧
        (T : ℝ) ≤ (Y : ℝ) / ((Z : ℝ) + 1) + 1) ∧
      ∀ x l : ℝ, 0 < x → 0 < l → l ^ 2 ≤ x →
        (T : ℝ) ≤ 2 * x / l → l / 2 ≤ Real.log (T : ℝ) →
        x * (255 * (1 + (T : ℝ) / Real.log (T : ℝ))) ≤ 1275 * x ^ 2 / l ^ 2) := by
  intro Y Z
  let T : ℕ := Y / (Z + 1) + 1
  change ((Y : ℝ) / ((Z : ℝ) + 1) ≤ (T : ℝ) ∧
    (T : ℝ) ≤ (Y : ℝ) / ((Z : ℝ) + 1) + 1) ∧ _
  constructor
  · constructor
    · have hdiv := Nat.mod_add_div Y (Z + 1)
      have hmod := Nat.mod_lt Y (Nat.succ_pos Z)
      have hn : Y ≤ T * (Z + 1) := by
        dsimp only [T]
        nlinarith
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (Z : ℝ) + 1)).mpr
      exact_mod_cast hn
    · have hdiv : ((Y / (Z + 1) : ℕ) : ℝ) ≤
          (Y : ℝ) / ((Z : ℝ) + 1) := by
        have h := (Nat.cast_div_le (α := ℝ) (m := Y) (n := Z + 1))
        simpa only [Nat.cast_add, Nat.cast_one] using h
      simpa only [T, Nat.cast_add, Nat.cast_one] using add_le_add hdiv (le_refl (1 : ℝ))
  · intro x l hx hl hlx hT hlog
    have hlog0 : 0 < Real.log (T : ℝ) := lt_of_lt_of_le (by positivity) hlog
    have hquot : (T : ℝ) / Real.log (T : ℝ) ≤ 4 * x / l ^ 2 := by
      calc
        _ ≤ (2 * x / l) / Real.log (T : ℝ) := div_le_div_of_nonneg_right hT hlog0.le
        _ ≤ (2 * x / l) / (l / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlog
        _ = _ := by field_simp; ring
    have hx' : x ≤ x ^ 2 / l ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hlx hx.le]
    calc
      _ ≤ x * (255 * (1 + 4 * x / l ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hquot) (by norm_num)) hx.le
      _ = 255 * x + 1020 * (x ^ 2 / l ^ 2) := by ring
      _ ≤ 1275 * (x ^ 2 / l ^ 2) := by linarith only [hx']
      _ = _ := by ring
