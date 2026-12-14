import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiJacobsthalFinite.Jacobsthal.Conclusions.JacobsthalFinite

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiJacobsthalFinite :
    (∀ k n : ℕ, 0 < n → n.primeFactors.card ≤ k → ∀ a : ℤ,
      ∃ i : ℕ, i < (k + 1) * (k + 1).factorial ∧ (a + i).natAbs.Coprime n) := by
  intro k
  exact OAI.Erdos970.NumberTheoryLean.JacobsthalFinite.factorial_isJacobsthalBound k
