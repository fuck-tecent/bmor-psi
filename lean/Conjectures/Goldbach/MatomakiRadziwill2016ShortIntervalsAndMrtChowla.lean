import Main
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.MainProof

theorem Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla : (letI := Classical.propDecidable;
(∀ (ε : ℝ), 0 < ε →
  ∃ (H₀ X₀ : ℝ), 2 ≤ H₀ ∧ H₀ ≤ X₀ ∧
    ∀ (X h : ℝ) (mu : ℕ → ℝ),
      X₀ ≤ X → H₀ ≤ h → h ≤ X →
      mu 0 = 0 → mu 1 = 1 →
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → mu (a * b) = mu a * mu b) →
      (∀ p r : ℕ, p.Prime → (r = 1 → mu (p ^ r) = -1) ∧ (2 ≤ r → mu (p ^ r) = 0)) →
      (1 / X) *
        (∑ x ∈ Finset.Icc ⌊X⌋₊ (2 * ⌊X⌋₊ - 1),
          ((1 / h) * |(∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊), mu n)|) ^ 2) ≤ ε) ∧
(∀ (k : ℕ), 1 ≤ k →
  ∃ C_mrt : ℝ, 0 < C_mrt ∧
    ∀ (X H : ℝ) (lam : ℕ → ℝ),
      10 ≤ H → H ≤ X →
      lam 0 = 0 → lam 1 = 1 →
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → lam (a * b) = lam a * lam b) →
      (∀ p : ℕ, p.Prime → lam p = -1) →
      ∑ h ∈ (Finset.univ : Finset (Fin k → Fin ⌊H⌋₊)),
        |∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          Finset.prod (Finset.univ : Finset (Fin k))
            (fun i : Fin k => lam (n + (h i).val + 1))| ≤
      C_mrt * (Real.log (Real.log H) / Real.log H) * (H ^ k) * X)) := by
  exact Mr2016.main_of_grh LFunction_eq_zero_re
