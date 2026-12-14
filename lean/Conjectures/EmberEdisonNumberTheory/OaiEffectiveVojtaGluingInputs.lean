import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingInputs.Jacobian_AugmentedDiscrepancy
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingInputs.Jacobian_GluingSeed
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingInputs.Obstruction_JetAgreement

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingInputs :
    (∀ B K H : ℝ, 10 ^ 10 ≤ B → Real.exp^[20] (B ^ 3) ≤ K → Real.exp^[30] K ≤ H →
      B ≤ K ∧ K ≤ H ∧ ∀ (ℓ s : ℕ), 0 < ℓ → (s : ℝ) ≤ B → ∀ x : ℤ,
        |((x % ((ℓ : ℤ) ^ s) : ℤ) : ℝ)| ≤ Real.exp (B * (Real.log ℓ + H / Real.exp^[30] K))) := by
  intro B K H hB hK hH
  let scale : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H := ⟨hB, hK, hH⟩
  exact ⟨scale.BK, scale.KH, fun ℓ s hℓ hs x => scale.abs_residue hℓ hs x⟩
