import Conjectures.Goldbach.BuchstabFouradicExceptionalShellGrh.Final

theorem Conjectures.Goldbach.BuchstabFouradicExceptionalShellGrh : (by
  classical
  exact
    let E := fun X : ℝ =>
      (((Finset.range (Nat.floor X + 1)).filter fun n =>
        4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q).card : ℝ)
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      (1 / 2 : ℝ) < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ Y : ℝ, ((4 * 10 ^ 18 : ℕ) : ℝ) ≤ Y →
        E Y - E (Y / 4) ≤ (145 / 100 : ℝ) * Real.sqrt Y * Real.log Y ^ 3) := by
  classical
  intro E h Y hy
  let _ : PrimePairSieve.StripProof := ⟨h⟩
  exact PrimePairSieve.Shell.fouradic_complete hy
