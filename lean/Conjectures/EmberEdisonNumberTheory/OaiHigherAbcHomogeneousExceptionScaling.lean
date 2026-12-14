import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcHomogeneousExceptionScaling.Unbounded_HigherAbc_ProjectiveInvariance

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiHigherAbcHomogeneousExceptionScaling :
    (∀ {n : ℕ} {E : Type} [Field E] [CharZero E] {P : MvPolynomial (Fin n) ℚ} {d : ℕ},
      P.IsHomogeneous d → ∀ (a : Fin (n + 1) → E) {t : E}, t ≠ 0 →
      (MvPolynomial.aeval ((t • a) ∘ Fin.castSucc) P ≠ 0 ↔
        MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0)) := by
  intro n E _ _ P d hP a t ht
  exact OAI.NumberTheory.Vojta.Unbounded.HigherAbc.avoid_smul_iff hP a ht
