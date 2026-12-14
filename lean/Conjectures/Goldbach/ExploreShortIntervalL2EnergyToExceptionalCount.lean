import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

theorem Conjectures.Goldbach.ExploreShortIntervalL2EnergyToExceptionalCount : (letI := Classical.propDecidable;
∀ (I : Finset ℕ) (R M : ℕ → ℝ) (m₀ E_min : ℝ),
  0 < m₀ → 0 ≤ E_min →
  (∀ n ∈ I, m₀ ≤ M n) →
  (∑ n ∈ I, (R n - M n) ^ 2) ≤ E_min →
  ((I.filter (fun n : ℕ => R n ≤ m₀ / 2)).card : ℝ) ≤ 4 * E_min / (m₀ ^ 2)) := by
  classical
  intro I R M m₀ E_min hm₀ hE hM hsum
  let S := I.filter (fun n : ℕ => R n ≤ m₀ / 2)
  have hpoint : ∀ n ∈ S, m₀ ^ 2 / 4 ≤ (R n - M n) ^ 2 := by
    intro n hn
    have hnI : n ∈ I := (Finset.mem_filter.mp hn).1
    have hnR : R n ≤ m₀ / 2 := (Finset.mem_filter.mp hn).2
    have hnM := hM n hnI
    have hdiff : m₀ / 2 ≤ M n - R n := by linarith
    have hnonneg : 0 ≤ M n - R n := by linarith
    nlinarith [sq_nonneg (M n - R n - m₀ / 2)]
  have hlow : (S.card : ℝ) * (m₀ ^ 2 / 4) ≤ ∑ n ∈ S, (R n - M n) ^ 2 := by
    calc
      (S.card : ℝ) * (m₀ ^ 2 / 4) = ∑ n ∈ S, m₀ ^ 2 / 4 := by simp
      _ ≤ ∑ n ∈ S, (R n - M n) ^ 2 := Finset.sum_le_sum hpoint
  have hsub : (∑ n ∈ S, (R n - M n) ^ 2) ≤ ∑ n ∈ I, (R n - M n) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro n hnI hnS
      exact sq_nonneg (R n - M n)
  have hbound : (S.card : ℝ) * (m₀ ^ 2 / 4) ≤ E_min := le_trans hlow (le_trans hsub hsum)
  have hsq : 0 < m₀ ^ 2 := sq_pos_of_pos hm₀
  change (S.card : ℝ) ≤ 4 * E_min / (m₀ ^ 2)
  apply (le_div_iff₀ hsq).2
  nlinarith
