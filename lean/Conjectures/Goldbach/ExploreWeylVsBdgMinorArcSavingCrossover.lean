import Mathlib

theorem Conjectures.Goldbach.ExploreWeylVsBdgMinorArcSavingCrossover : (letI := Classical.propDecidable;
((1 : ℝ) / ((2 : ℝ) ^ (2 - 1)) = 1 / ((2 : ℝ) * (2 - 1))) ∧ ((1 : ℝ) / ((3 : ℝ) * (3 - 1)) < 1 / ((2 : ℝ) ^ (3 - 1))) ∧ ((1 : ℝ) / ((5 : ℝ) * (5 - 1)) < 1 / ((2 : ℝ) ^ (5 - 1))) ∧ (∀ k : ℕ, 6 ≤ k → k * (k - 1) < 2 ^ (k - 1) ∧ (1 : ℝ) / ((2 : ℝ) ^ (k - 1)) < 1 / ((k : ℝ) * ((k : ℝ) - 1)))) := by
  have hmain : ∀ k : ℕ, 6 ≤ k → k * (k - 1) < 2 ^ (k - 1) ∧ 2 * k ≤ 2 ^ (k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
        obtain ⟨ih1, ih2⟩ := ih
        have heq : m * (m - 1) + 2 * m = (m + 1) * m := by
          rw [Nat.mul_comm 2 m, ← Nat.mul_add, show (m - 1) + 2 = m + 1 by omega, Nat.mul_comm]
        have hp : 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by
          rw [← two_mul, Nat.mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        have h1 : (m + 1) * m < 2 ^ m := by
          rw [← heq, ← hp]
          exact add_lt_add_of_lt_of_le ih1 ih2
        have h2le : 2 ≤ 2 ^ (m - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ m - 1)
        have h2 : 2 * (m + 1) ≤ 2 ^ m := by
          have he : 2 * (m + 1) = 2 * m + 2 := by ring
          rw [he, ← hp]
          exact Nat.add_le_add ih2 h2le
        exact ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · intro k hk
    have h := hmain k hk
    have hr : (k : ℝ) * ((k : ℝ) - 1) < (2 : ℝ) ^ (k - 1) := by
      have hc : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]
        norm_num
      have hc2 : ((2 ^ (k - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k - 1) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [← hc, ← hc2]
      exact_mod_cast h.1
    constructor
    · exact h.1
    · have hp2 : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
      rw [one_div, one_div]
      have hp1 : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by
        have h6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      exact (inv_lt_inv₀ hp2 hp1).2 hr
