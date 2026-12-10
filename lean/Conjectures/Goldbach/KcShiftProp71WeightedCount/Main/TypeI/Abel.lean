import Mathlib

/-!
# Partial summation against a monotone weight (Step 3 of Proposition I.8.3)

If `0 ≤ w ≤ B` is non-decreasing on `(lo, hi]` and all the running sums `Σ_(lo < n ≤ m) c n`
(`lo ≤ m ≤ hi`) are at most `D` in absolute value, then `|Σ_(lo < n ≤ hi) c n w n| ≤ 2 B D`.
-/

namespace KcShiftP71.TypeI

open Finset

/-- Abel's identity on `(lo, hi]`. -/
theorem abel_Ioc (c w : ℕ → ℝ) (lo : ℕ) : ∀ k : ℕ,
    ∑ n ∈ Ioc lo (lo + k), c n * w n =
      (∑ n ∈ Ioc lo (lo + k), c n) * w (lo + k) -
        ∑ m ∈ Ico lo (lo + k), (∑ n ∈ Ioc lo m, c n) * (w (m + 1) - w m) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show lo + (k + 1) = lo + k + 1 by ring]
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), ih]
    ring

theorem abel_bound (c w : ℕ → ℝ) (lo hi : ℕ) (hlh : lo ≤ hi) (B D : ℝ) (hB0 : 0 ≤ B)
    (hw0 : ∀ n, lo < n → n ≤ hi → 0 ≤ w n) (hwB : ∀ n, lo < n → n ≤ hi → w n ≤ B)
    (hmono : ∀ n, lo < n → n < hi → w n ≤ w (n + 1))
    (hD : ∀ m, lo ≤ m → m ≤ hi → |∑ n ∈ Ioc lo m, c n| ≤ D) :
    |∑ n ∈ Ioc lo hi, c n * w n| ≤ 2 * B * D := by
  obtain ⟨k, rfl⟩ : ∃ k, hi = lo + k := ⟨hi - lo, by omega⟩
  rw [abel_Ioc c w lo k]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [add_zero, Finset.Ioc_self, Finset.sum_empty, zero_mul, Finset.Ico_self, sub_zero,
      abs_zero]
    have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD lo le_rfl (by omega))
    positivity
  · have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD lo le_rfl (by omega))
    have hwtop0 := hw0 (lo + k) (by omega) le_rfl
    have hwtopB := hwB (lo + k) (by omega) le_rfl
    have hB : 0 ≤ B := le_trans hwtop0 hwtopB
    -- the boundary term
    have h1 : |(∑ n ∈ Ioc lo (lo + k), c n) * w (lo + k)| ≤ D * B := by
      rw [abs_mul, abs_of_nonneg hwtop0]
      exact mul_le_mul (hD _ (by omega) le_rfl) hwtopB hwtop0 hD0
    -- the variation term: the first summand (m = lo) vanishes, the rest telescope
    have h2 : |∑ m ∈ Ico lo (lo + k), (∑ n ∈ Ioc lo m, c n) * (w (m + 1) - w m)| ≤
        D * (w (lo + k) - w (lo + 1)) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp only [Finset.Ioc_self, Finset.sum_empty, zero_mul, zero_add]
      calc |∑ m ∈ Ico (lo + 1) (lo + k), (∑ n ∈ Ioc lo m, c n) * (w (m + 1) - w m)|
          ≤ ∑ m ∈ Ico (lo + 1) (lo + k), |(∑ n ∈ Ioc lo m, c n) * (w (m + 1) - w m)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Ico (lo + 1) (lo + k), D * (w (m + 1) - w m) := by
            apply Finset.sum_le_sum
            intro m hm
            rw [Finset.mem_Ico] at hm
            have hmo := hmono m (by omega) (by omega)
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hmo)]
            exact mul_le_mul_of_nonneg_right (hD m (by omega) (by omega)) (sub_nonneg.mpr hmo)
        _ = D * (w (lo + k) - w (lo + 1)) := by
            rw [← Finset.mul_sum, Finset.sum_Ico_sub (fun m => w m) (by omega)]
    have hw1 := hw0 (lo + 1) (by omega) (by omega)
    calc |(∑ n ∈ Ioc lo (lo + k), c n) * w (lo + k) -
          ∑ m ∈ Ico lo (lo + k), (∑ n ∈ Ioc lo m, c n) * (w (m + 1) - w m)|
        ≤ |(∑ n ∈ Ioc lo (lo + k), c n) * w (lo + k)| +
          |∑ m ∈ Ico lo (lo + k), (∑ n ∈ Ioc lo m, c n) * (w (m + 1) - w m)| := abs_sub _ _
      _ ≤ D * B + D * (w (lo + k) - w (lo + 1)) := add_le_add h1 h2
      _ ≤ 2 * B * D := by nlinarith

end KcShiftP71.TypeI
