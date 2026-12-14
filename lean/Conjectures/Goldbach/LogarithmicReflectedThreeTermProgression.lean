import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.FinalCount

theorem Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression : (by
  classical
  exact
    let H : ℕ → ℕ := fun X => (Nat.log 2 X) ^ (6 : ℕ)
    let ok : ℕ → ℕ → Prop := fun X N =>
      ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ 6 ∣ d ∧ d ≤ H X ∧
        N ≤ 9 * a ∧ 2 * (a + 2 * d) < N ∧
        ∀ i : ℕ, i < 3 → (a + i * d).Prime ∧ (N - (a + i * d)).Prime
    let bad : ℕ → Finset ℕ := fun X =>
      (Finset.Icc X (2 * X)).filter (fun N => Even N ∧ ¬ ok X N)
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ((bad X).card : ℝ) * ((Nat.log 2 X : ℕ) : ℝ) ^ A ≤ C * (X : ℝ)) := by
  exact ShortAP.bad_bound ShortAP.positive
