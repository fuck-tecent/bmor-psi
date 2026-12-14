import Main

/-
SPDX-License-Identifier: Apache-2.0
The interface follows the archived GRH statements by Levent Alpöge and contributors.
https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierGrhBaselineInterface :
    (RiemannHypothesis ∧
    (∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) →
      s ≠ 1 → s.re = 1 / 2) ∧
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0) ∧
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) ∧
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ s : ℂ,
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)) := by
  exact ⟨riemannHypothesis, riemannZeta_eq_zero_re, LFunction_ne_zero_of_half_lt_re,
    LFunction_eq_zero_re, LFunction_eq_zero_re_of_isPrimitive⟩
