import Mathlib

theorem Conjectures.Goldbach.R32SumfreeThird : (by
    classical
    exact ∀ (n : ℕ) [NeZero n], 3 ≤ n →
      ∀ x y : ZMod n, (n / 3 < x.val ∧ x.val ≤ 2 * n / 3) →
        (n / 3 < y.val ∧ y.val ≤ 2 * n / 3) →
        ¬ (n / 3 < (x + y).val ∧ (x + y).val ≤ 2 * n / 3)) := by
  intro n _ hn x y hx hy hs
  by_cases h : x.val + y.val < n
  · rw [ZMod.val_add_of_lt h] at hs
    omega
  · rw [ZMod.val_add_of_le (Nat.le_of_not_gt h)] at hs
    omega
