import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiJacobsthalIteratedLogFinite
import Conjectures.Erdos.EpsMrtShortExponential
import Conjectures.EmberEdisonNumberTheory.OaiJacobsthalMain.Jacobsthal.Main

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiJacobsthalMain :
    (by
  classical
  exact
    let works := fun (k m : ℕ) => ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      ∃ m : ℕ, works k m ∧ (m : ℝ) ≤ C * (k : ℝ) ^ 2) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      ∃ m : ℕ, works k m ∧
        (m : ℝ) ≤ C * (k : ℝ) ^ 2 / (Real.log (Real.log (3 * (k : ℝ)))) ^ 2)) := by
  intro works
  exact ⟨OAI.Erdos970.Erdos970Final.erdos_970_quadratic,
    OAI.Erdos970.Erdos970Final.erdos_970_iterated_log⟩
