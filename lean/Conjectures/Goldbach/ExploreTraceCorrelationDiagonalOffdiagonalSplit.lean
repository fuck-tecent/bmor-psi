import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

theorem Conjectures.Goldbach.ExploreTraceCorrelationDiagonalOffdiagonalSplit : (letI := Classical.propDecidable;
∀ (M N : Finset ℕ) (β : ℕ → ℂ) (K : ℕ → ℕ → ℂ) (Δ_off : ℝ),
  0 ≤ Δ_off →
  (∀ m ∈ M, ∀ n ∈ N, ‖K m n‖ ≤ 1) →
  (∀ n₁ ∈ N, ∀ n₂ ∈ N, n₁ ≠ n₂ → ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖ ≤ Δ_off) →
  (∑ n₁ ∈ N, ∑ n₂ ∈ N, ‖β n₁‖ * ‖β n₂‖ * ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖) ≤
    (M.card : ℝ) * (∑ n ∈ N, ‖β n‖ ^ 2) + Δ_off * (∑ n ∈ N, ‖β n‖) ^ 2) := by
  classical
  intro M N β K Δ_off hΔ hK hoff
  have hdiag : ∀ n ∈ N, ‖∑ m ∈ M, K m n * starRingEnd ℂ (K m n)‖ ≤ (M.card : ℝ) := by
    intro n hn
    calc
      ‖∑ m ∈ M, K m n * starRingEnd ℂ (K m n)‖ ≤
          ∑ m ∈ M, ‖K m n * starRingEnd ℂ (K m n)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ M, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [norm_mul]
        have hk := hK m hm n hn
        have hs : ‖starRingEnd ℂ (K m n)‖ = ‖K m n‖ := norm_star _
        rw [hs]
        nlinarith [norm_nonneg (K m n)]
      _ = (M.card : ℝ) := by simp
  have hpoint : ∀ i ∈ N, ∀ j ∈ N,
      ‖β i‖ * ‖β j‖ * ‖∑ m ∈ M, K m i * starRingEnd ℂ (K m j)‖ ≤
        (if j = i then (M.card : ℝ) * ‖β i‖ ^ 2 else 0) + Δ_off * (‖β i‖ * ‖β j‖) := by
    intro i hi j hj
    have hw : 0 ≤ ‖β i‖ * ‖β j‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    by_cases he : j = i
    · subst j
      simp only [ite_true]
      have hb := mul_le_mul_of_nonneg_left (hdiag i hi) hw
      have hd := mul_nonneg hΔ hw
      nlinarith
    · simp only [he, ite_false, zero_add]
      have hb := mul_le_mul_of_nonneg_left (hoff i hi j hj (Ne.symm he)) hw
      nlinarith
  calc
    _ ≤ ∑ i ∈ N, ∑ j ∈ N,
        ((if j = i then (M.card : ℝ) * ‖β i‖ ^ 2 else 0) + Δ_off * (‖β i‖ * ‖β j‖)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact hpoint i hi j hj
    _ = (M.card : ℝ) * (∑ n ∈ N, ‖β n‖ ^ 2) + Δ_off * (∑ n ∈ N, ‖β n‖) ^ 2 := by
      simp only [Finset.sum_add_distrib]
      have hsum : (∑ i ∈ N, ∑ j ∈ N, if j = i then (M.card : ℝ) * ‖β i‖ ^ 2 else 0) =
          (M.card : ℝ) * ∑ i ∈ N, ‖β i‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp [hi]
      rw [hsum]
      congr 1
      simp only [Finset.mul_sum, Finset.sum_mul, pow_two]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
