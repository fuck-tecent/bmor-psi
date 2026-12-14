import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions

-- Uses the full collision bound from goldbach-proofs, revision 15638e9f7 (Apache-2.0).

theorem Conjectures.Goldbach.BluePower3TripleDefectBand : (by
  classical
  exact
    ∀ P : Polynomial ℤ, P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
          let wt := fun (x : Fin 3 → (↥A)) => ∑ i, P.eval ((x i : ℕ) : ℤ)
          let lin := fun (x : Fin 3 → (↥A)) => ∑ i, ((x i : ℕ) : ℤ)
          ∀ H : ℕ, 1 ≤ H →
          let triples := (Finset.univ : Finset ((Fin 3 → (↥A)) × (Fin 3 → (↥A))))
          ((triples.filter (fun z => wt z.1 = wt z.2 ∧
            (∀ i j, z.1 i ≠ z.2 j) ∧ (M : ℝ)^(1/4 : ℝ) <
              ((lin z.1 - lin z.2).natAbs : ℝ) ∧ H ≤ ((lin z.1 - lin z.2).natAbs : ℝ) ∧ ((lin z.1 - lin z.2).natAbs : ℝ) < 2*(H:ℝ))).card : ℝ) ≤
            C * (M : ℝ)^(1/4 + ε) * (A.card : ℝ)^3) := by
  classical
  intro P hP ε hε
  obtain ⟨C, hC, hbound⟩ := Conjectures.Goldbach.PolynomialTripleCollisions
    P (le_of_eq hP.symm) (1/4 + ε) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro M hM A hA wt lin H _hH triples
  refine le_trans ?_ (hbound M hM A hA)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩
