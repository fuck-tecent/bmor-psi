import Conjectures.Goldbach.Ingham1940ZeroDensityAndPrimeGaps5over8

theorem Conjectures.Goldbach.Hoheisel1930PrimesInShortIntervals : (letI := Classical.propDecidable;
∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ X₀ : ℕ, X₀ ≥ 2 ∧ ∀ X : ℕ, X ≥ X₀ →
  ∃ p : ℕ, Nat.Prime p ∧ (X : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) + (X : ℝ) ^ θ) := by
  classical
  obtain ⟨X₀, h₀, hgap⟩ :=
    Conjectures.Goldbach.Ingham1940ZeroDensityAndPrimeGaps5over8.2
      (1 / 8) (by norm_num)
  refine ⟨5 / 8 + 1 / 8, by norm_num, by norm_num, X₀, h₀, ?_⟩
  intro X hX
  obtain ⟨p, hp, hlt, hle⟩ := hgap X hX
  exact ⟨p, hp, Nat.cast_lt.mpr hlt, hle⟩
