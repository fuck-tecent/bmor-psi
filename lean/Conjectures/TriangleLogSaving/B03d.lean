import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.TriangleLogSaving.B03d :
∀ (N M : ℝ) (g R : ℝ → ℝ) (m : ℕ) (x w : Fin m → ℝ),
  2 ≤ N → 0 ≤ M →
  (∀ t : ℝ, |g t| ≤ 1) →
  (∀ t ∈ Set.Icc (1 : ℝ) N, |R t| ≤ M) →
  IntervalIntegrable (fun y : ℝ => R y * g (N - y)) MeasureTheory.volume 1 (N - 1) →
  (∀ i : Fin m, 1 ≤ x i ∧ x i ≤ N - 1) →
  (∑ i : Fin m, |w i|) ≤ 3 * N →
  |2 * (∫ y in (1 : ℝ)..(N - 1), R y * g (N - y)) +
    ∑ i : Fin m, w i * R (N - x i)| ≤ 5 * N * M := by
  intro N M g R m x w hN hM hg hR _hint hx hw
  have hi : |∫ y in (1 : ℝ)..(N - 1), R y * g (N - y)| ≤ M * |N - 1 - 1| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [Set.uIoc_of_le (by linarith : 1 ≤ N - 1)] at hy
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hR y ⟨hy.1.le, by linarith [hy.2]⟩) (hg (N - y))
      (abs_nonneg _) hM).trans (mul_one M).le
  rw [abs_of_nonneg (by linarith : 0 ≤ N - 1 - 1)] at hi
  have hs : |∑ i : Fin m, w i * R (N - x i)| ≤ 3 * N * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i : Fin m, |w i| * M := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hR _ ⟨by linarith [(hx i).2],
          by linarith [(hx i).1]⟩) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hw hM
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith
