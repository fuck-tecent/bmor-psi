import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.WeightedBombieriVinogradov

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
-/

theorem Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov :
    (∀ A : ℝ,
      let count : ℝ → ℕ → ℕ → ℝ := fun y q a =>
        (((Finset.Icc 1 (Nat.floor y)).filter (fun p => p.Prime ∧ Nat.ModEq q p a)).card : ℝ)
      let li : ℝ → ℝ := fun y =>
        intervalIntegral (fun t : ℝ => (Real.log t)⁻¹) 2 y MeasureTheory.volume
      let err : ℝ → ℕ → ℝ := fun x q =>
        sSup {z : ℝ | ∃ y ∈ Set.Icc (2 : ℝ) x, ∃ a : ℕ,
          a.Coprime q ∧ z = |count y q a - li y / (q.totient : ℝ)|}
      ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x Q : ℝ, 2 ≤ x → 1 ≤ Q →
        Q ≤ Real.sqrt x / (Real.log x) ^ B →
        (Finset.Icc 1 (Nat.floor Q)).sum (err x) ≤ C * x / (Real.log x) ^ A) := by
  intro A
  exact LixiangAnalyticNumberTheory.PrimeDistribution.bombieriVinogradov_piAP A
