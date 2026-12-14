import Main
import Conjectures.Goldbach.FrontierGrhGoldbachTransfer

/-
SPDX-License-Identifier: Apache-2.0
Uses the archived Goldbach transfer and Dirichlet zero theorem.
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDeepMinorBinaryTransfer :
    (let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
    let E : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let S : ℕ → ℝ → ℂ := fun n t =>
      (Finset.range (n + 1)).sum (fun k => (w k : ℂ) * E ((k : ℝ) * t))
    let Q : ℕ → ℕ := fun n => (Nat.log 2 (n + 2)) ^ 2
    let Q₁ : ℕ → ℕ := fun n => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * Q₁ n * Q n
    let wideArcs : ℕ → Set ℝ := fun n =>
      {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let deepMinor : ℕ → ℂ := fun n => intervalIntegral
      ((wideArcs n)ᶜ.indicator (fun t => (S n t) ^ 2 * E (-(n : ℝ) * t)))
      (0 : ℝ) 1 MeasureTheory.volume
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(ε * (n : ℝ)) ≤ (deepMinor n).re) →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) := by
  dsimp only
  intro hDeep
  exact Conjectures.Goldbach.FrontierGrhGoldbachTransfer LFunction_eq_zero_re hDeep
