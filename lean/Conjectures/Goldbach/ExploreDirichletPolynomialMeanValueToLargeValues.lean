import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExploreDirichletPolynomialMeanValueToLargeValues : (letI := Classical.propDecidable;
∀ (R : Finset ℕ) (N : ℕ) (T C V : ℝ) (a : ℕ → ℂ) (D : ℕ → ℂ),
  1 ≤ N → 0 ≤ T → 0 ≤ C → 0 < V →
  (∑ r ∈ R, ‖D r‖ ^ 2) ≤ C * (T + (N : ℝ)) * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) →
  ((R.filter (fun r : ℕ => V ≤ ‖D r‖)).card : ℝ) ≤
    (C * (T + (N : ℝ)) / (V ^ 2)) * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)) := by
  classical
  intro R N T C V a D hN hT hC hV hmean
  let S := R.filter (fun r : ℕ => V ≤ ‖D r‖)
  have hsq : 0 < V ^ 2 := sq_pos_of_pos hV
  have hlower : (S.card : ℝ) * V ^ 2 ≤ ∑ r ∈ S, ‖D r‖ ^ 2 := by
    calc
      (S.card : ℝ) * V ^ 2 = ∑ r ∈ S, V ^ 2 := by simp
      _ ≤ ∑ r ∈ S, ‖D r‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro r hr
        have hrV : V ≤ ‖D r‖ := (Finset.mem_filter.mp hr).2
        have hp := mul_nonneg (sub_nonneg.mpr hrV)
          (add_nonneg (norm_nonneg (D r)) hV.le)
        nlinarith
  have hupper : (∑ r ∈ S, ‖D r‖ ^ 2) ≤ ∑ r ∈ R, ‖D r‖ ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro r hr hnot
      exact sq_nonneg _
  have hbound : (S.card : ℝ) * V ^ 2 ≤
      C * (T + (N : ℝ)) * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) :=
    hlower.trans (hupper.trans hmean)
  change (S.card : ℝ) ≤ _
  calc
    (S.card : ℝ) ≤
        (C * (T + (N : ℝ)) * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)) / V ^ 2 :=
      (le_div_iff₀ hsq).2 hbound
    _ = (C * (T + (N : ℝ)) / V ^ 2) *
        (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by ring
