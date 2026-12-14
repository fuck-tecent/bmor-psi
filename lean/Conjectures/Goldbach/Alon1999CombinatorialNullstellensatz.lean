import Mathlib

theorem Conjectures.Goldbach.Alon1999CombinatorialNullstellensatz : (letI := Classical.propDecidable;
∀ (p : ℕ) (hp : Nat.Prime p),
  haveI : Fact (Nat.Prime p) := ⟨hp⟩;
  ∀ (n : ℕ) (f : MvPolynomial (Fin n) (ZMod p)) (t : Fin n →₀ ℕ),
    f.coeff t ≠ 0 →
    f.totalDegree = t.sum (fun _ d => d) →
    ∀ (S : Fin n → Finset (ZMod p)),
      (∀ i : Fin n, t i < (S i).card) →
      ∃ x : Fin n → ZMod p, (∀ i : Fin n, x i ∈ S i) ∧ MvPolynomial.eval x f ≠ 0) := by
  classical
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  intro n f t ht hd S hS
  exact MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero f t ht hd S hS
