import Mathlib

theorem Conjectures.Goldbach.OaiDec12C07HalfSubset : (by
  classical
  exact
    ∀ {X : Type} (wt : X → ℝ) (t : Finset X) {d : ℝ}
        (h : d ≤ ∑ w ∈ t, wt w) (P Q : X → Prop) (hor : ∀ w ∈ t, P w ∨ Q w), (∃ u : Finset X, d/2 ≤ ∑ w ∈ u, wt w ∧ ∀ w ∈ u, P w) ∨
        (∃ u : Finset X, d/2 ≤ ∑ w ∈ u, wt w ∧ ∀ w ∈ u, Q w)) := by
  classical
  intro X wt t d h P Q hor
  let pA : ℝ := ∑ w ∈ t.filter (fun w => P w ∧ 0 < wt w), wt w
  let pB : ℝ := ∑ w ∈ t.filter (fun w => Q w ∧ 0 < wt w), wt w
  have hsum : (∑ w ∈ t, wt w) ≤ pA + pB := by
    dsimp [pA, pB]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w hw
    have hw' := hor w hw
    by_cases hp : 0 < wt w
    · rcases hw' with hP | hQ
      · by_cases hQ : Q w <;> simp [hP, hQ, hp] <;> linarith
      · by_cases hP : P w <;> simp [hP, hQ, hp] <;> linarith
    · have hn : wt w ≤ 0 := le_of_not_gt hp
      rcases hw' with hP | hQ <;> by_cases hQ : Q w <;> by_cases hP : P w <;>
        simp [hP, hQ, hp] <;> linarith
  have hd : d ≤ pA + pB := le_trans h hsum
  by_cases hA : d/2 ≤ pA
  · left
    refine ⟨t.filter (fun w => P w ∧ 0 < wt w), ?_, ?_⟩
    · exact hA
    · intro w hw
      exact (Finset.mem_filter.mp hw).2.1
  · right
    have hAlt : d/2 ≤ pB := by
      by_contra hB
      have hBlt : pB < d/2 := lt_of_not_ge hB
      have hAlt : pA < d/2 := lt_of_not_ge hA
      linarith
    refine ⟨t.filter (fun w => Q w ∧ 0 < wt w), ?_, ?_⟩
    · exact hAlt
    · intro w hw
      exact (Finset.mem_filter.mp hw).2.1