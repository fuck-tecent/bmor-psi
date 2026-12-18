import Mathlib

theorem Conjectures.EhMomentFrontier.EhWindowMass : (by
  classical
  exact ∀ (S : Finset ℕ) (H D : ℕ) (z : ℕ → ℝ) (P Q : ℝ),
      (∑ i ∈ S, |z i|) ≤ P → 0 ≤ Q →
      (∀ i ∈ S, (∑ j ∈ S,
        if i+H < j ∧ j ≤ i+D then |z j| else 0) ≤ Q) →
      let window := fun (S : Finset ℕ) (L R : ℕ) (F : ℕ → ℕ → ℝ) =>
      ∑ i ∈ S, ∑ j ∈ S, if i+L < j ∧ j ≤ i+R then F i j else 0
      window S H D (fun i j => z i*z j) ≤ P*Q) := by
  intro S H D z P Q hP hQ hloc window
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hP hQ)
  rw [Finset.sum_mul]
  unfold window
  apply Finset.sum_le_sum
  intro i hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hloc i hi) (abs_nonneg (z i)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  split_ifs
  · simpa only [abs_mul] using le_abs_self (z i * z j)
  · simp
