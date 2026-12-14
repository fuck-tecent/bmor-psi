import Conjectures.EmberEdisonNumberTheory.OaiLocalEisensteinSexticCharacter.GaussSum_FiniteFourier
import Conjectures.EmberEdisonNumberTheory.OaiLocalEisensteinPrimaryCubicGauss.GaussSum_FiniteFourier

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiLocalEisensteinPrimaryCubicGauss :
    (∀ (P : Ideal OAI.ActualEisensteinCubic.O) [P.IsMaximal]
      (hgood : OAI.ActualEisensteinCubic.lambda ∉ P) (p : OAI.ActualEisensteinCubic.O),
      P = Ideal.span {p} → OAI.ActualEisensteinCubic.lambda ^ 2 ∣ p - 1 →
      ∀ (ι : OAI.ActualEisensteinCubic.O →+* ℂ), Function.Injective ι →
      ∀ (ψ : AddChar (OAI.ActualEisensteinCubic.O ⧸ P) ℂ), ψ.IsPrimitive →
      let χ := OAI.ActualEisensteinCubic.cubicChar P hgood
      jacobiSum χ χ = -p ∧ gaussSum (χ.ringHomComp ι) ψ ^ 3 =
        -(ι p) * (Nat.card (OAI.ActualEisensteinCubic.O ⧸ P) : ℂ)) := by
  intro P _ hgood p hP hprimary ι hι ψ hψ
  exact ⟨OAI.ActualEisensteinCubic.cubicJacobi_eq_neg_primary_generator_of_principal
      P hgood p hP hprimary,
    OAI.ActualEisensteinCubic.cubicGauss_cube ι hι P hgood p hP hprimary ψ hψ⟩
