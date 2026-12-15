import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

theorem Conjectures.TriangleLogSaving.N01b : (∀ (k : ℕ) (x y : Fin k → ℝ) (m : Fin k → ℕ) (d T : ℝ), 0 ≤ d →
 (∀ j, |x j - y j| ≤ d) →
 |(∑ j : Fin k, if y j ≤ T then (m j : ℝ) else 0) -
   (∑ j : Fin k, if x j ≤ T then (m j : ℝ) else 0)| ≤
   ∑ j : Fin k, if T-d ≤ x j ∧ x j ≤ T+d then (m j : ℝ) else 0) := by
  intro k x y m d T hd hxy
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin k, |(if y j ≤ T then (m j : ℝ) else 0) -
        (if x j ≤ T then (m j : ℝ) else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have hbound := abs_le.mp (hxy j)
      have hm : (0 : ℝ) ≤ m j := Nat.cast_nonneg _
      by_cases hx : x j ≤ T
      · by_cases hy : y j ≤ T
        · simp only [ite_true, hx, hy, sub_self, abs_zero]
          split_ifs <;> positivity
        · have hwindow : T-d ≤ x j ∧ x j ≤ T+d := by constructor <;> linarith
          simp [hx,hy,hwindow,abs_of_nonneg hm]
      · by_cases hy : y j ≤ T
        · have hwindow : T-d ≤ x j ∧ x j ≤ T+d := by constructor <;> linarith
          simp [hx,hy,hwindow,abs_of_nonneg hm]
        · simp only [hx,hy,ite_false,sub_self,abs_zero]
          split_ifs <;> positivity
