import Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp

theorem Conjectures.Goldbach.Gallagher1967LargeSieveCharacterSums : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ (Q N : ℕ) (a : ℕ → ℂ), 1 ≤ Q → 1 ≤ N →
    Finset.sum (Finset.Icc 1 Q) (fun q =>
      Finset.sum ((Finset.Icc 1 q).filter (fun r => Nat.Coprime r q)) (fun r =>
        ‖Finset.sum (Finset.Icc 1 N) (fun n =>
          a n * Complex.exp (2 * Real.pi * Complex.I * ((n * r : ℕ) : ℂ) / (q : ℂ)))‖ ^ 2)) ≤
    C * ((N : ℝ) + (Q : ℝ) ^ 2) * Finset.sum (Finset.Icc 1 N) (fun n => ‖a n‖ ^ 2)) := by
  classical
  refine ⟨1, zero_lt_one, ?_⟩
  intro Q N a hQ hN
  have phase (r n q : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * ((n * r : ℕ) : ℂ) / (q : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (((r * n : ℕ) : ℝ) / (q : ℝ))) := by
    congr 1
    push_cast
    ring
  simp only [phase, one_mul]
  apply (Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp
    N Q hN hQ a).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub hN, Nat.cast_one]
  linarith
