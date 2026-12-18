import Mathlib

theorem Conjectures.Goldbach.Gs08ClosedBand : (by
  classical
  exact
    let H := fun (p : ℕ) (a d t : ℝ) => ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d; ∀ (p : ℕ) (a d : ℝ), IsClosed {t : ℝ | H p a d t}) := by
  intro H p a d
  unfold H
  let S := Set.range ((↑) : ℤ → ℝ)
  have h : {t : ℝ | ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d} =
      {t : ℝ | Metric.infDist ((p:ℝ)*t-a) S ≤ d} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz⟩
      exact (Metric.infDist_le_dist_of_mem (show (z : ℝ) ∈ S from ⟨z, rfl⟩)).trans
        (by rwa [Real.dist_eq])
    · intro ht
      obtain ⟨y, ⟨z, rfl⟩, he⟩ := Real.isClosed_range_intCast.exists_infDist_eq_dist
        (Set.range_nonempty _) ((p:ℝ)*t-a)
      exact ⟨z, by rw [← Real.dist_eq, ← he]; exact ht⟩
  rw [h]
  exact isClosed_le ((Metric.continuous_infDist_pt S).comp
    ((continuous_const.mul continuous_id).sub continuous_const)) continuous_const
