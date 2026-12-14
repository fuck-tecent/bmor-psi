import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions

theorem Conjectures.Goldbach.BluePower4TripleDefectDistinctDyadic : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
          let wt := fun (k : ℕ) (x : Fin 3 → (↥A)) => ∑ i, ((x i : ℕ) : ℤ)^k
          ∀ j : ℕ, let H : ℕ := 2^j
          let triples := (Finset.univ : Finset ((Fin 3 → (↥A)) × (Fin 3 → (↥A))))
          ((triples.filter (fun z => wt 4 z.1 = wt 4 z.2 ∧
            (∀ i j, z.1 i ≠ z.2 j) ∧ Function.Injective z.1 ∧ Function.Injective z.2 ∧ (M : ℝ)^(1/8 : ℝ) <
              ((wt 2 z.1 - wt 2 z.2).natAbs : ℝ) ∧ H ≤ ((wt 2 z.1 - wt 2 z.2).natAbs : ℝ) ∧ ((wt 2 z.1 - wt 2 z.2).natAbs : ℝ) < 2*(H:ℝ))).card : ℝ) ≤
            C * (M : ℝ)^(1/8 + ε) * (A.card : ℝ)^3) := by
  /- Restrict the full sixth-moment theorem formalized by @canmeng-fu.
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/15638e9f764de930ec15a9dc857ec208f84beb09
The exponent can be chosen before restricting the collision set. -/
  classical
  intro ε he
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.PolynomialTripleCollisions (Polynomial.X^4) (by simp) (1/8+ε) (by positivity)
  refine ⟨C,hC,?_⟩
  intro M hM A hA wt j H triples
  refine le_trans ?_ (h M hM A hA)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  simpa only [Polynomial.eval_pow,Polynomial.eval_X] using (Finset.mem_filter.mp hz).2.1
