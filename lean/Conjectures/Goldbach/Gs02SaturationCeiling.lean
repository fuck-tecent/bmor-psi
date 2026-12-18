import Mathlib

theorem Conjectures.Goldbach.Gs02SaturationCeiling : (by
  classical
  exact
    ∀ (S : Finset ℕ) (A B : ℕ → ℝ), S.Nonempty →
      (∀ i ∈ S, 0 < A i ∧ 0 < B i) →
      let F := fun t : ℝ => ∑ i ∈ S, A i * Real.tanh (B i*t)
      ∀ t : ℝ, |F t| < ∑ i ∈ S, A i) := by
  intro S A B hS h F t
  unfold F
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_lt_sum_of_nonempty hS ?_
  intro i hi
  have ha := (h i hi).1
  rw [abs_mul, abs_of_pos ha]
  simpa only [mul_one] using mul_lt_mul_of_pos_left (Real.abs_tanh_lt_one (B i * t)) ha
