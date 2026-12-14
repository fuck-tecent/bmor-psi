import Conjectures.Goldbach.Hilbert1909WaringProblemGkExistence

theorem Conjectures.Goldbach.Hilbert1909WaringProblem : (letI := Classical.propDecidable;
∀ k : ℕ, k ≥ 1 → ∃ g : ℕ, ∀ n : ℕ,
  ∃ f : Fin g → ℕ, (∑ i : Fin g, (f i) ^ k) = n) := by
  intro k hk
  obtain ⟨g, _, representations⟩ := Conjectures.Goldbach.Hilbert1909WaringProblemGkExistence k hk
  exact ⟨g, representations⟩
