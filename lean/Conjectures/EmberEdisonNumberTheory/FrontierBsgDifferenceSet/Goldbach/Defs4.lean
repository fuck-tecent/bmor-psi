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
def BSGStatement : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (A : Finset ℤ) (K : ℝ), A.Nonempty → 2 ≤ K →
    ((A.card : ℝ)) ^ 3 ≤ K * (Finset.addEnergy A A : ℝ) →
    ∃ B : Finset ℤ, B ⊆ A ∧ B.Nonempty ∧
      (A.card : ℝ) ≤ K ^ c * (B.card : ℝ) ∧ (((B - B).card : ℝ)) ≤ K ^ c * (B.card : ℝ)
end Goldbach
