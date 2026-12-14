import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ExactCofinalProof

theorem Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a : ¬ (by
  classical
  exact
    let w : ℝ → ℝ := fun x =>
      if (1 / 3 : ℝ) < x ∧ x < 2 / 3 then
        Real.exp (-1 / ((x - 1 / 3) * (2 / 3 - x))) else 0
    let e : ℝ → ℂ := fun x =>
      Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let primeSum : ℕ → ℝ → ℂ := fun N t =>
      ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime),
        (((Real.log (p : ℝ) * w ((p : ℝ) / (N : ℝ))) : ℝ) : ℂ) * e ((p : ℝ) * t)
    let Q : ℕ → ℕ := fun X => ⌊(Real.log (X : ℝ)) ^ (1000 : ℕ)⌋₊
    let largePart : ℕ → Set ℝ := fun X =>
      {t : ℝ | (X : ℝ) ^ (11 / 20 : ℝ) ≤ ‖primeSum X t‖ ∧
        ¬∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q X ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ (Q X : ℝ) / (X : ℝ)}
    let signedPeak : ℕ → ℕ → ℂ := fun X n =>
      intervalIntegral ((largePart X).indicator
        (fun t : ℝ => primeSum X t ^ 2 * e (-(n : ℝ) * t)))
        0 1 MeasureTheory.volume
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ n : ℕ, Even n → 9 * X ≤ 10 * n → 10 * n ≤ 11 * X →
        -(C * (X : ℝ) / (Real.log (X : ℝ)) ^ c) ≤ (signedPeak X n).re) := by
  exact exact_signed_peak_statement_from_cofinal_analytic_witness SignedArcs.exact_frozen_negative_witness
