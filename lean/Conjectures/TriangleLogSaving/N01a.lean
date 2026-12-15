import Mathlib

theorem Conjectures.TriangleLogSaving.N01a : (∀ (k : ℕ) (m v : Fin k → ℝ) (β n : ℝ), (∀ j, 0 ≤ m j) → (∀ j, |v j| ≤ 2) →
 0 ≤ β → 0 < n → 16 * (∑ j, m j)^2 ≤ n →
 0 ≤ 1 - 2 / Real.sqrt n * (∑ j, m j * v j) + β) := by
  intro k m v β n hm hv hβ hn h16
  have hS_nonneg : 0 ≤ ∑ j : Fin k, m j := Finset.sum_nonneg (fun j _ => hm j)
  have hsum_abs : |∑ j : Fin k, m j * v j| ≤ 2 * (∑ j : Fin k, m j) := by
    calc
      |∑ j : Fin k, m j * v j| ≤ ∑ j : Fin k, |m j * v j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin k, m j * 2 := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul, abs_of_nonneg (hm j)]
          have := hv j
          nlinarith [hm j]
      _ = 2 * (∑ j : Fin k, m j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
  have h4S_nonneg : 0 ≤ 4 * (∑ j : Fin k, m j) := by positivity
  have hsq : (4 * (∑ j : Fin k, m j))^2 ≤ n := by nlinarith [h16]
  have h4S_le : 4 * (∑ j : Fin k, m j) ≤ Real.sqrt n := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq h4S_nonneg] at h
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have h2abs : 2 * |∑ j : Fin k, m j * v j| ≤ Real.sqrt n := by
    have h := hsum_abs
    linarith
  have hterm : 2 / Real.sqrt n * (∑ j : Fin k, m j * v j) ≤ 1 := by
    have hsum_le_abs : (∑ j : Fin k, m j * v j) ≤ |∑ j : Fin k, m j * v j| := le_abs_self _
    have hdiv : 2 / Real.sqrt n * |∑ j : Fin k, m j * v j| ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hsqrt_pos]
      exact h2abs
    have hmul : 2 / Real.sqrt n * (∑ j : Fin k, m j * v j) ≤
        2 / Real.sqrt n * |∑ j : Fin k, m j * v j| := by
      apply mul_le_mul_of_nonneg_left hsum_le_abs
      positivity
    exact le_trans hmul hdiv
  linarith
