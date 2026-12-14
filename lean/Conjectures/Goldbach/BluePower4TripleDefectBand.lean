import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions

theorem Conjectures.Goldbach.BluePower4TripleDefectBand : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
          let wt := fun (k : ℕ) (x : Fin 3 → (↥A)) => ∑ i, ((x i : ℕ) : ℤ)^k
          ∀ H : ℕ, 1 ≤ H →
          let triples := (Finset.univ : Finset ((Fin 3 → (↥A)) × (Fin 3 → (↥A))))
          ((triples.filter (fun z => wt 4 z.1 = wt 4 z.2 ∧
            (∀ i j, z.1 i ≠ z.2 j) ∧ (M : ℝ)^(1/8 : ℝ) <
              ((wt 2 z.1 - wt 2 z.2).natAbs : ℝ) ∧ H ≤ ((wt 2 z.1 - wt 2 z.2).natAbs : ℝ) ∧ ((wt 2 z.1 - wt 2 z.2).natAbs : ℝ) < 2*(H:ℝ))).card : ℝ) ≤
            C * (M : ℝ)^(1/8 + ε) * (A.card : ℝ)^3) := by
  classical
  intro ε hε
  have hdeg : 3 ≤ ((Polynomial.X : Polynomial ℤ)^4).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    norm_num
  obtain ⟨C, hC, hbound⟩ :=
    Conjectures.Goldbach.PolynomialTripleCollisions _ hdeg (1/8 + ε) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro M hM A hA
  dsimp only
  intro H _
  have h := hbound M hM A hA
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
  refine le_trans ?_ h
  apply Nat.cast_le.mpr
  -- Every pair in the band is a collision for the quartic.
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hu, heq, _⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hu, heq⟩
