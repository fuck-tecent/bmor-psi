import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.Goldbach_LinnikFourUnconditional

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierLinnikFourWeighted :
    (by
  classical
  exact ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    let ℓ : ℕ := ⌊Real.log ((N : ℝ) / (16 * Real.log N ^ 2)) / Real.log 2⌋₊
    let weight := fun n : ℕ =>
      ∑ p ∈ (Finset.Icc 1 (n - 1)).filter (fun p => p.Prime ∧ (n - p).Prime),
        Real.log p * Real.log (n - p : ℕ)
    (N : ℝ) * (ℓ : ℝ)^4 / 200 ≤
      ∑ v : Fin 4 → Fin ℓ, weight (N - ∑ i, 2 ^ ((v i).val + 1))) := by
  classical
  obtain ⟨N₀, h⟩ := (Goldbach.linnik_four_powers_grh_weighted LFunction_eq_zero_re).2
  refine ⟨N₀, fun N hN hEven => ?_⟩
  have hN' := h N hN hEven
  rw [show (5 / 1000 : ℝ) * Goldbach.Linnik.scale N =
      (N : ℝ) * (Goldbach.Linnik.ell N : ℝ)^4 / 200 by
        unfold Goldbach.Linnik.scale
        ring] at hN'
  exact hN'
