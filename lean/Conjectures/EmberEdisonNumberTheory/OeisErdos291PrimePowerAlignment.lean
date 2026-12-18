import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisErdos291PrimePowerAlignment.Alignment

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://doi.org/10.5802/crmath.282
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos291PrimePowerAlignment : (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℕ) (c : ι → ℝ),
  (∀ i, 2 ≤ p i) → (∀ i, 0 < c i) →
  LinearIndependent ℚ (fun j : Option ι =>
    match j with | none => (1 : ℝ) | some i => Real.log 2 / Real.log (p i)) →
  ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ (q : ℕ) (e : ι → ℕ), N < q ∧
    ∀ i, 0 < e i ∧ |(p i : ℝ) ^ (e i + 1) - c i * (2 : ℝ) ^ q| < η * (c i * (2 : ℝ) ^ q)) := by
  intro ι _ _ p c hp hc hindep
  exact EmberEdison.WuYan.exists_aligned_prime_powers p c hp hc hindep
