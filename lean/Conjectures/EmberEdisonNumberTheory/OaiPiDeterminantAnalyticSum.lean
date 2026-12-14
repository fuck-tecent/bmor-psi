import Conjectures.EmberEdisonNumberTheory.OaiPiDeterminantAnalyticSum.Analysis_DeterminantAnalyticBound

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiDeterminantAnalyticSum :
    (∀ (Ω : Type) [Fintype Ω] (term : Ω → ℂ) (δ : ℂ)
        (M : ℕ) (H Q E : ℝ), 0 < M → 0 < H → 0 < Q →
      (Fintype.card Ω : ℝ) ≤ Q ^ M →
      δ = Finset.univ.sum term → δ ≠ 0 →
      (∀ x, ‖term x‖ ≤ Real.exp ((M : ℝ) * H * E)) →
      Real.log ‖δ‖ / ((M : ℝ) * H) ≤ E + Real.log Q / H) := by
  intro Ω _ term δ M H Q E hM hH hQ hCount hSum hδ hTerm
  exact OAI.PiExponent.DeterminantAnalyticBound.log_norm_sum_le
    term δ hM hH hQ hCount hSum hδ hTerm
