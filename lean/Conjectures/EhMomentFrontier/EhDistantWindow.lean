import Mathlib

theorem Conjectures.EhMomentFrontier.EhDistantWindow : (by
  classical
  exact ∀ (S : Finset ℕ) (H R : ℕ) (z : ℕ → ℝ),
      (∀ j ∈ S, j ≤ R) →
      let close := fun (H i j : ℕ) => i ≤ j+H ∧ j ≤ i+H
      let distant := fun (S : Finset ℕ) (H : ℕ) (z : ℕ → ℝ) =>
        ∑ i ∈ S, ∑ j ∈ S, if close H i j then 0 else z i*z j
      let window := fun (S : Finset ℕ) (L R : ℕ) (F : ℕ → ℕ → ℝ) =>
      ∑ i ∈ S, ∑ j ∈ S, if i+L < j ∧ j ≤ i+R then F i j else 0
      distant S H z = 2*window S H R (fun i j => z i*z j)) := by
  intro S H R z hR close distant window
  let f := fun i j : ℕ => if i+H < j ∧ j ≤ i+R then z i*z j else 0
  have hs : (∑ i ∈ S, ∑ j ∈ S, f i j) = ∑ i ∈ S, ∑ j ∈ S, f j i := Finset.sum_comm
  change distant S H z = 2 * ∑ i ∈ S, ∑ j ∈ S, f i j
  rw [two_mul, show (∑ i ∈ S, ∑ j ∈ S, f i j) + (∑ i ∈ S, ∑ j ∈ S, f i j) =
    (∑ i ∈ S, ∑ j ∈ S, f i j) + (∑ i ∈ S, ∑ j ∈ S, f j i) from congrArg _ hs,
    ← Finset.sum_add_distrib]
  unfold distant
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hi' := hR i hi
  have hj' := hR j hj
  unfold f close
  split_ifs <;> first | omega | ring
