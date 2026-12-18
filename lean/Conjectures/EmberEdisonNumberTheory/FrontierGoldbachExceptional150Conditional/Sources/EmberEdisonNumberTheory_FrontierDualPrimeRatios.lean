import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDualPrimeRatios_Goldbach_DualPrimeRatioAlgebra

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDualPrimeRatios :
    (∀ N : ℕ, 3 ≤ N →
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) ↔
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < N ∧ q < N ∧ p.Coprime N ∧ q.Coprime N ∧
          -(q : ZMod N) = (p : ZMod N)) ∨ ∃ p : ℕ, p.Prime ∧ N = 2 * p)) := by
  intro N hN
  letI : NeZero N := ⟨by omega⟩
  rw [Goldbach.DualFamily.goldbach_iff_neg_one_mem_or_double N hN,
    Goldbach.DualFamily.mem_ratioSet_iff]
  simp only [Units.val_neg, Units.val_one, neg_one_mul]
