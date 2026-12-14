import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcCutoff.SearchArithmetic
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcCutoff.PrimitiveRecursion

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Search.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcCutoff : (by
  classical
  exact
    let threshold := fun p q : ℕ =>
      let e := (64000 * (q + 2 * p) + p - 1) / p
      let s := (2 : ℕ) ^ e
      let k := (2 : ℕ) ^ (s ^ 50)
      (3 : ℕ) ^ ((2 : ℕ) ^ (k ^ 3))
    let cutoff := fun δ : ℝ =>
      let η := δ / (1 + 2 * δ)
      let s := (2 : ℕ) ^ ⌈64000 / η⌉₊
      let k := (2 : ℕ) ^ (s ^ 50)
      (3 : ℕ) ^ ((2 : ℕ) ^ (k ^ 3))
    Primrec₂ threshold ∧
      ∀ p q : ℕ, 0 < p → 0 < q → threshold p q = cutoff ((p : ℝ) / q)) := by
  intro threshold cutoff
  refine ⟨OAI.NumberTheory.ABC.Effective.primrec_threshold, ?_⟩
  exact fun p q hp hq => OAI.NumberTheory.ABC.Effective.threshold_eq hp hq
