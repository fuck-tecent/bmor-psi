import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiLocalEisensteinSexticCharacter.GaussSum_FiniteFourier

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiLocalEisensteinSexticCharacter :
    (by
      letI : NeZero (3 : ℚ) := ⟨by norm_num⟩
      letI : IsCyclotomicExtension ({3} : Set ℕ) ℚ (CyclotomicField 3 ℚ) :=
        CyclotomicField.isCyclotomicExtension 3 ℚ
      exact ∀ (P : Ideal (NumberField.RingOfIntegers (CyclotomicField 3 ℚ))) [P.IsMaximal],
        let O := NumberField.RingOfIntegers (CyclotomicField 3 ℚ)
        let ω : O := (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger
        ω - 1 ∉ P → ringChar (O ⧸ P) ≠ 2 →
          ∃ χ : MulChar (O ⧸ P) O,
            orderOf χ = 6 ∧
            ∀ u : (O ⧸ P)ˣ,
              Ideal.Quotient.mk P (χ (u : O ⧸ P)) =
                (u : O ⧸ P) ^ ((Nat.card (O ⧸ P) - 1) / 6)) := by
  intro P _ _ _ hgood hchar
  change OAI.ActualEisensteinCubic.lambda ∉ P at hgood
  refine ⟨OAI.ActualEisensteinCubic.sexticChar P hgood,
    OAI.ActualEisensteinCubic.sexticChar_order P hgood hchar, ?_⟩
  exact OAI.ActualEisensteinCubic.sexticChar_reduce_unit P hgood hchar
