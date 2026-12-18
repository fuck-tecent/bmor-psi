import Conjectures.BenGreen.OrchardDensity.Proof08B

open scoped Finset

theorem Conjectures.BenGreen.OrchardDensity : (by
  classical
  exact
    ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset (ℝ × ℝ), (∀ S : Finset (ℝ × ℝ), S ⊆ A → Collinear ℝ (S : Set (ℝ × ℝ)) → S.card ≤ k) → δ * (A.card : ℝ)^2 ≤ (((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ∃ z ∈ A, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ affineSpan ℝ ({p.1,p.2} : Set (ℝ × ℝ)))).card : ℝ) → ∃ S : Finset (ℝ × ℝ), S ⊆ A ∧ c*A.card ≤ S.card ∧ ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ x ∈ S, MvPolynomial.eval ![x.1,x.2] F = 0) := by
  apply OrchardRoots.Sections.green_of_strong
  intro k hk
  exact OrchardTriple.Complete.strong (by omega) (OrchardTriple.Complete.Cut.all (by omega))
