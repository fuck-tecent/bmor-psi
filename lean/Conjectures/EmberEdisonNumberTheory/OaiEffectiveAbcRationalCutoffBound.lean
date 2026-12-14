import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcCutoff.EffectiveStatement
import Conjectures.JoshiAbc.OpenaiEffectiveAbc

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcRationalCutoffBound :
    (Primrec₂ OAI.NumberTheory.ABC.Effective.threshold ∧
    ∀ p q : ℕ, 0 < p → 0 < q →
      ∀ t : OAI.NumberTheory.ABC.Effective.RawTriple, OAI.NumberTheory.ABC.Effective.Admissible t →
        (t.2.2 : ℝ) ≤ (OAI.NumberTheory.ABC.Effective.threshold p q : ℝ) *
          (OAI.NumberTheory.ABC.radical (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + (p : ℝ) / q) ∧
        (OAI.NumberTheory.ABC.Effective.threshold p q ≤ t.2.2 →
          OAI.NumberTheory.ABC.Effective.ratio ((p : ℝ) / q) t < OAI.NumberTheory.ABC.Effective.ratio ((p : ℝ) / q) (1, 1, 2))) := by
  have effective := Conjectures.JoshiAbc.OpenaiEffectiveAbc.2.1
  refine ⟨effective.effective.1, ?_⟩
  rintro p q hp hq ⟨a, b, c⟩ ht
  have hδ : 0 < (p : ℝ) / q := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
  constructor
  · simpa only [effective.threshold_eq p q hp hq] using
      (effective.bound ((p : ℝ) / q) hδ a b c ht.1 ht.2.1 ht.2.2.1 ht.2.2.2)
  · intro hc
    have hcutoff : OAI.NumberTheory.ABC.Effective.cutoff ((p : ℝ) / q) ≤ c := by
      simpa only [effective.threshold_eq p q hp hq] using hc
    exact effective.strict ((p : ℝ) / q) hδ a b c ht hcutoff
