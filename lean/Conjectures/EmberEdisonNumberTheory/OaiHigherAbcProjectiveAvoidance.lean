import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcProjectiveAvoidance.Unbounded_HigherAbc_ProjectiveInvariance

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiHigherAbcProjectiveAvoidance :
    (∀ n : ℕ, 2 ≤ n → ∀ P : MvPolynomial (Fin n) ℚ, P ≠ 0 →
      ∃ a : Fin (n + 1) → ℚ,
        (Finset.univ.sum a = 0) ∧ (∀ i, a i ≠ 0) ∧ MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0) := by
  intro n hn P hP
  exact OAI.NumberTheory.Vojta.Unbounded.HigherAbc.avoiding hn hP
