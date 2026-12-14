import Mathlib

theorem Conjectures.Goldbach.WangNonzeroSmoothCompactWindow : (by
  classical
  exact
    ∃ w : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧
        Function.support w ⊆ Set.Icc (1/2 : ℝ) (5/2) ∧
        (∀ t : ℝ, 0 ≤ w t ∧ w t ≤ 1) ∧ w 1 = 1) := by
  let f : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨⇑f, f.contDiff, ?_, fun t => ⟨f.nonneg, f.le_one⟩,
    f.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))⟩
  rw [f.support_eq]
  intro t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have h := abs_lt.mp ht
  have h1 : f.rOut = 1 / 2 := rfl
  rw [h1] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩
