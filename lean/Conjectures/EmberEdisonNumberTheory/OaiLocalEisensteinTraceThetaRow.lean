import Conjectures.EmberEdisonNumberTheory.OaiLocalEisensteinSexticTraceTheta.Arithmetic_EisensteinEmbedding
import Conjectures.EmberEdisonNumberTheory.OaiLocalThetaLinearGauss
import Conjectures.EmberEdisonNumberTheory.OaiLocalThetaLinearGaussNonzero

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiLocalEisensteinTraceThetaRow :
    (by
      classical
      let O := OAI.ActualEisensteinCubic.O
      exact ∀ (p : O) [(Ideal.span {p}).IsMaximal] (hp : p ≠ 0)
          (hgood : OAI.ActualEisensteinCubic.lambda ∉ Ideal.span {p}),
        ringChar (O ⧸ Ideal.span {p}) ≠ 2 →
        let P : Ideal O := Ideal.span {p}
        let F := O ⧸ P
        let χ := OAI.ActualEisensteinCubic.canonicalSextic P hgood
        let ψ := OAI.ConcreteTraceCRT.eisTraceModChar OAI.ShortDraftTrace.breveE
          OAI.ConcreteBreveE.breveE_period_coordinates p hp
        ∀ (σ : Fˣ) (ε x : F),
          let A := (Nat.card F : ℂ)⁻¹ * gaussSum χ (ψ.mulShift (-1)) *
            gaussSum χ⁻¹ ψ * χ ε
          ((Nat.card F : ℂ)⁻¹ *
            (∑ h : Fˣ, (∑ t : F, χ t * ψ (-(h * t))) *
              (χ ^ 2) (σ * h) * ψ ((ε * x) * ((h⁻¹ : Fˣ) : F))) =
              (χ ^ 2) σ * A * χ x) ∧ (ε ≠ 0 → A ≠ 0)) := by
  classical
  intro O p _ hp hgood hchar
  let P : Ideal O := Ideal.span {p}
  let F := O ⧸ P
  let χ := OAI.ActualEisensteinCubic.canonicalSextic P hgood
  let ψ := OAI.ConcreteTraceCRT.eisTraceModChar OAI.ShortDraftTrace.breveE
    OAI.ConcreteBreveE.breveE_period_coordinates p hp
  have hχ : χ ≠ 1 := by
    simpa only [χ, pow_one] using
      (OAI.ActualEisensteinCubic.canonicalSextic_pow_ne_one P hgood hchar
        (j := 1) (by decide) (by decide))
  have hχ₂ : χ ^ 2 ≠ 1 := OAI.ActualEisensteinCubic.canonicalSextic_pow_ne_one
    P hgood hchar (j := 2) (by decide) (by decide)
  have hψ : ψ.IsPrimitive :=
    OAI.PrimitiveTrace.eisTraceModChar_breveE_primitive P p rfl hp
  dsimp only
  intro σ ε x
  rw [Nat.card_eq_fintype_card]
  constructor
  · exact Conjectures.EmberEdisonNumberTheory.OaiLocalThetaLinearGauss F χ ψ σ ε x hχ
  · exact (Conjectures.EmberEdisonNumberTheory.OaiLocalThetaLinearGaussNonzero F χ hχ₂).2 ψ hψ ε
