import Mathlib
import Main
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierHereditaryEnergyThird.Goldbach.EnergyThird

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierHereditaryEnergyThird :
    (by
  classical
  exact ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A : Finset ℕ,
      (∀ n ∈ A, n ∈ Finset.Icc X (2 * X) ∧ Even n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) →
      let tuples := Fintype.piFinset (fun _ : Fin k => A)
      let count := ((tuples ×ˢ tuples).filter
        (fun w => (∑ i, w.1 i) = ∑ i, w.2 i)).card
      (A.card : ℝ) ^ (2*k) * (X : ℝ) ^ (-((1:ℝ)/3 + ε)) ≤ (count : ℝ)) := by
  classical
  intro k hk ε hε
  obtain ⟨X₀, h⟩ := Goldbach.goldbach_energy_third LFunction_eq_zero_re k hk ε hε
  exact ⟨X₀, fun X hX A hA =>
    h X hX A (fun n hn => Finset.mem_filter.mpr (hA n hn))⟩
