import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaShortCongruenceRows.Jacobian_RowTransference

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaShortCongruenceRows :
    (∀ {I : Type} [Fintype I] [DecidableEq I] (a : I → ℤ) (t : ℤ) (A E S : ℝ),
      t ≠ 0 → (∀ i, |(a i : ℝ)| ≤ A) → 0 < E → Fintype.card I * E * A < |(t : ℝ)| →
      (∀ b : I → ℤ, (∀ i, |(b i : ℝ)| ≤ E) → dotProduct b a = 0 → b = 0) →
      S ≤ |(t : ℝ)| → (Fintype.card I : ℝ) ^ 3 * |(t : ℝ)| / E < S / 2 →
      ∃ (v : Matrix I I ℤ) (u : I → ℤ) (w : I → I → ℤ), v.det ≠ 0 ∧
        (∀ i j, v i j = u i * a j + t * w i j) ∧ (∀ i j, |(v i j : ℝ)| ≤ S) ∧
        (∀ i, |(u i : ℝ)| ≤ |(t : ℝ)|) ∧ (∀ i j, |(w i j : ℝ)| ≤ 1 + A)) := by
  intro I _ _ a t A E S ht hA hE hsize avoid hS hmargin
  exact OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.exists_short_rows ht hA hE hsize avoid hS hmargin
