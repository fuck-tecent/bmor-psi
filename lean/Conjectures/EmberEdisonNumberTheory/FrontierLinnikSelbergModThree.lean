import Main
import Conjectures.Goldbach.LinnikFourUnconditional

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierLinnikSelbergModThree :
    (by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h r : ℕ,
    0 < h → h < N → Even h → (r = 1 ∨ r = 2) → (r + h) % 3 ≠ 0 →
    let count := ((Finset.Icc 1 N).filter
      (fun k => k % 3 = r ∧ k.Prime ∧ (k+h).Prime ∧ k+h ≤ N)).card
    let C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1
    let S : ℝ := ∏ p ∈ h.primeFactors.filter (fun p => 3 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    (count : ℝ) ≤ (8 + ε) * C₂ * (N : ℝ) / (Real.log N)^2 * S) := by
  classical
  simpa only [Goldbach.PairBound3, Goldbach.Linnik4.jtPairs3, Goldbach.Linnik.C₂,
    Goldbach.Linnik.twinFactor, Goldbach.Linnik4.shiftFactor3, Goldbach.Linnik5.selbergC₁] using
    (Goldbach.lk4_pair_bound3_closed LFunction_eq_zero_re)
