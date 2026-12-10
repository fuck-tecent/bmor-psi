import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.MainProof

theorem Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi : (letI := Classical.propDecidable;
(∀ (k N₀ : ℕ), 3 ≤ k →
  ∃ (a d : ℕ), N₀ ≤ a ∧ 1 ≤ d ∧
    ∀ j ∈ Finset.range k, (a + j * d).Prime) ∧
(∀ (A : ℕ → Prop),
  (∀ n : ℕ, A n → n.Prime) →
  (∃ δ : ℝ, 0 < δ ∧
    ∀ X₀ : ℕ, ∃ X : ℕ, 2 ≤ X ∧ X₀ ≤ X ∧
      δ * (((Finset.Icc 1 X).filter (fun p : ℕ => p.Prime)).card : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun p : ℕ => A p)).card : ℝ)) →
  ∀ (k N₀ : ℕ), 3 ≤ k →
    ∃ (a d : ℕ), N₀ ≤ a ∧ 1 ≤ d ∧
      ∀ j ∈ Finset.range k, A (a + j * d))) := by
  exact GreenTao.main_uncond
