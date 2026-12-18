import Mathlib

theorem Conjectures.EhMomentFrontier.EhWeightedEnergyReciprocal : (by
  classical
  exact ∀ {α : Type*} [DecidableEq α] (s : Finset α)
    (E φ : α → ℝ) (K R : ℝ),
    0 ≤ K → (∀ i ∈ s, 0 ≤ E i) → (∀ i ∈ s, E i ≤ K) →
    (∀ i ∈ s, 0 < φ i) → (∑ i ∈ s, 1 / φ i) ≤ R →
    (∑ i ∈ s, E i ^ 2 / φ i) ≤ K ^ 2 * R) := by
  classical
  intro α _ s E φ K R hK hE0 hEK hφ hsum
  calc
    ∑ i ∈ s, E i ^ 2 / φ i
        ≤ ∑ i ∈ s, K ^ 2 / φ i := by
          apply Finset.sum_le_sum
          intro i hi
          have hEi0 := hE0 i hi
          have hEiK := hEK i hi
          have hsq : E i ^ 2 ≤ K ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hEiK) (add_nonneg hEi0 hK)]
          exact div_le_div_of_nonneg_right hsq (le_of_lt (hφ i hi))
    _ = K ^ 2 * ∑ i ∈ s, 1 / φ i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ ≤ K ^ 2 * R := by
          exact mul_le_mul_of_nonneg_left hsum (sq_nonneg K)
