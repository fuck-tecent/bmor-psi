import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiShortEgyptianLowerBound.ShortEgyptian.LowerBound

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the OpenAI math release and its contributors.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ShortEgyptian/LowerBound.lean
-/

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.OaiShortEgyptianLowerBound :
    ((∀ a b : ℕ, a < b → ∃ ns : List ℕ,
      ns.Pairwise (· < ·) ∧ (∀ n ∈ ns, 2 ≤ n) ∧
        (ns.map (fun n => (1 : ℚ) / (n : ℚ))).sum = (a : ℚ) / (b : ℚ)) ∧
    (∀ (b : ℕ) (ns : List ℕ), 2 ≤ b →
      ns.Pairwise (· < ·) → (∀ n ∈ ns, 2 ≤ n) →
      (ns.map (fun n => (1 : ℚ) / (n : ℚ))).sum = ((b - 1 : ℕ) : ℚ) / (b : ℚ) →
      Real.log (Real.log (b : ℝ)) ≤ 2 * (ns.length : ℝ))) := by
  refine ⟨OAI.ShortEgyptian.exists_expansion, ?_⟩
  intro b ns hb hs hn he
  exact OAI.ShortEgyptian.loglog_le_twice_length hb ⟨hs, hn, he⟩
