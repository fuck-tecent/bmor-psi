import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisErdos291KroneckerApproximation.Approximation

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://doi.org/10.5802/crmath.282
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos291KroneckerApproximation : (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (α θ : ι → ℝ),
  LinearIndependent ℚ (fun j : Option ι =>
    match j with | none => (1 : ℝ) | some i => α i) →
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ (q : ℕ) (z : ι → ℤ), N < q ∧
      ∀ i, |(q : ℝ) * α i - (z i : ℝ) - θ i| < ε) := by
  intro ι _ _ α θ hα ε hε N
  obtain ⟨q, hq, z, hz⟩ := WuYan.exists_simultaneous_approximation hα θ hε N
  exact ⟨q, z, hq, hz⟩
