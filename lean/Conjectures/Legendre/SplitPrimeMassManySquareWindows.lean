import Conjectures.Legendre.SplitPrimeMassManySquareWindows.Concentration

theorem Conjectures.Legendre.SplitPrimeMassManySquareWindows : (by
  classical
  exact
    let W := fun n : ℕ => ∑ p ∈ (Finset.Ioc (n^2) (n^2+2*n)).filter
      (fun p => Nat.Prime p ∧ (p % 5=1 ∨ p % 5=4)), Real.log p
    Filter.Tendsto (fun M : ℕ => (∑ n ∈ Finset.Ico M (2*M), W n) / (M : ℝ)^2)
      Filter.atTop (nhds (3/2)) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, ∀ (M : ℕ), M₀ ≤ M →
      c * (M : ℝ) ≤ (((Finset.Ico M (2*M)).filter fun (n : ℕ) => (n : ℝ)/2 ≤ W n).card : ℝ)) := by
  intro W
  exact ⟨SplitFive.mean, SplitFive.many⟩
