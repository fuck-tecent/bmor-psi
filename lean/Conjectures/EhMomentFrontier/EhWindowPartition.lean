import Mathlib

theorem Conjectures.EhMomentFrontier.EhWindowPartition : (by
  classical
  exact ∀ (S : Finset ℕ) {L K R : ℕ}, L ≤ K → K ≤ R → ∀ F : ℕ → ℕ → ℝ,
      let window := fun (S : Finset ℕ) (L R : ℕ) (F : ℕ → ℕ → ℝ) =>
      ∑ i ∈ S, ∑ j ∈ S, if i+L < j ∧ j ≤ i+R then F i j else 0
      window S L R F = window S L K F + window S K R F) := by
  intro S L K R h1 h2 F window
  unfold window
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> first | omega | simp
