import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.Defs4 (v0.2.0).
Adapted for Goldbach Proofs.
-/

open scoped Pointwise
namespace Goldbach
def LongProgressionStatement : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : Finset ℤ) (D : ℝ), B.Nonempty → 1 ≤ D →
    (((B - B).card : ℝ)) ≤ D * (B.card : ℝ) →
    ∃ (d : ℤ) (L : ℕ), (L = 0 ∨ d ≠ 0) ∧
      (∀ j : ℤ, |j| ≤ (L : ℤ) → j * d ∈ (B + B) - (B + B)) ∧
      Real.log (B.card : ℝ) ≤ C * (1 + Real.log D) ^ C * (1 + Real.log (2 * (L : ℝ) + 1))
end Goldbach
