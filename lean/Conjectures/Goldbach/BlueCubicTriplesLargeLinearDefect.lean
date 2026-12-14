import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions
import Conjectures.Goldbach.CubicFixedLinearDefect

theorem Conjectures.Goldbach.BlueCubicTriplesLargeLinearDefect : (by
  classical
  exact ∀ P : Polynomial ℤ, P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      let wt := fun (x : Fin 3 → (↥A)) => ∑ i, P.eval ((x i : ℕ) : ℤ)
      let lin := fun (x : Fin 3 → (↥A)) => ∑ i, ((x i : ℕ) : ℤ)
      let triples := (Finset.univ : Finset ((Fin 3 → (↥A)) × (Fin 3 → (↥A))))
      ((triples.filter (fun z => wt z.1 = wt z.2 ∧
        (∀ i j, z.1 i ≠ z.2 j) ∧ (M : ℝ)^(1/4 : ℝ) <
          ((lin z.1 - lin z.2).natAbs : ℝ))).card : ℝ) ≤
        C * (M : ℝ)^(1/4 + ε) * (A.card : ℝ)^3) := by
  /- Restrict the full sixth-moment theorem formalized by @canmeng-fu.
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/15638e9f764de930ec15a9dc857ec208f84beb09
The exponent can be chosen before restricting the collision set. -/
  classical
  intro P hP ε he
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.PolynomialTripleCollisions P hP.ge (1/4+ε) (by positivity)
  refine ⟨C,hC,?_⟩
  intro M hM A hA wt lin triples
  refine le_trans ?_ (h M hM A hA)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  exact (Finset.mem_filter.mp hz).2.1
