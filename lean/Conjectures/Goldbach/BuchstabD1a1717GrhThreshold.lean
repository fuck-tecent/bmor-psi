import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Final

theorem Conjectures.Goldbach.BuchstabD1a1717GrhThreshold : (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      (1071 / 1000000 : ℝ) * Θ N ≤
        (((Finset.Ico 2 N).filter fun p : ℕ => p.Prime ∧
          ∃ r q : ℕ, q.Prime ∧ (r = 1 ∨ r.Prime) ∧
            (r : ℝ) ≤ (q : ℝ) ^ ((1717 / 1000 : ℝ) - 1) ∧ N - p = r * q).card : ℝ)) := by
  exact Wedge717.of_ordinary Wedge717.ordinary_bound
