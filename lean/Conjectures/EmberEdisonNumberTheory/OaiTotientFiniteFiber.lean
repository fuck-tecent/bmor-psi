import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiTotientFiniteFiber.TotientFibers.FiniteFiber

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiTotientFiniteFiber :
    ((∀ m n : ℕ, 0 < m → m.totient = n →
       m ≤ n * ∏ p ∈ Finset.Icc 1 (n + 1), p) ∧
      ∀ n : ℕ, Set.Finite {m : ℕ | 0 < m ∧ m.totient = n}) := by
  exact ⟨fun _ _ => OAI.TotientFibers.preimage_le, OAI.TotientFibers.fiber_finite⟩
