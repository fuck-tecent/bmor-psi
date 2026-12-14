import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiLocalEisensteinSexticCharacter
import Conjectures.EmberEdisonNumberTheory.OaiLocalThetaLinearGaussNonzero
import Conjectures.EmberEdisonNumberTheory.OaiLocalEisensteinSexticTraceTheta.Arithmetic_EisensteinEmbedding

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiLocalEisensteinSexticTraceTheta :
    (∀ (P : Ideal OAI.ActualEisensteinCubic.O) [P.IsMaximal]
      (hgood : OAI.ActualEisensteinCubic.lambda ∉ P),
      ringChar (OAI.ActualEisensteinCubic.O ⧸ P) ≠ 2 →
      ∀ (p : OAI.ActualEisensteinCubic.O), P = Ideal.span {p} → p ≠ 0 →
        let O := OAI.ActualEisensteinCubic.O
        let w : ℂ := ((-1 : ℂ) + (Real.sqrt 3 : ℝ) * Complex.I) / 2
        ∃ (ι : O →+* ℂ) (ψ : AddChar (O ⧸ P) ℂ),
          ι OAI.ActualEisensteinCubic.omega = w ∧
          (∀ x : O, let z := ι x / (ι p * (1 + 2 * w))
            ψ (Ideal.Quotient.mk P x) = Complex.exp (2 * Real.pi * Complex.I * (z + star z))) ∧
          ψ.IsPrimitive ∧
          let χ := (OAI.ActualEisensteinCubic.sexticChar P hgood).ringHomComp ι
          χ ≠ χ ^ 3 ∧ ∀ ε : O ⧸ P, ε ≠ 0 →
            (Nat.card (O ⧸ P) : ℂ)⁻¹ * gaussSum χ (ψ.mulShift (-1)) * gaussSum χ⁻¹ ψ * χ ε ≠ 0) := by
  intro P _ hgood hchar p hP hp
  subst P
  let ψ := OAI.ConcreteTraceCRT.eisTraceModChar OAI.ShortDraftTrace.breveE
    OAI.ConcreteBreveE.breveE_period_coordinates p hp
  let ι := OAI.ConcreteTraceCRT.eisEmbedding
  have hψ : ψ.IsPrimitive :=
    OAI.PrimitiveTrace.eisTraceModChar_breveE_primitive (Ideal.span {p}) p rfl hp
  refine ⟨ι, ψ, ?_, ?_, hψ, ?_⟩
  · have hgen : OAI.EisensteinEmbedding.pb.gen = OAI.ActualEisensteinCubic.omega := by
      letI : NeZero (3 : ℚ) := ⟨by norm_num⟩
      letI : IsCyclotomicExtension ({3} : Set ℕ) ℚ OAI.EisensteinEmbedding.K :=
        CyclotomicField.isCyclotomicExtension 3 ℚ
      simpa only [OAI.EisensteinEmbedding.pb, OAI.ActualEisensteinCubic.omega] using
        (IsCyclotomicExtension.zeta_spec 3 ℚ OAI.EisensteinEmbedding.K).integralPowerBasis_gen
    rw [← hgen]
    exact OAI.EisensteinEmbedding.embedding_gen _ _
  · intro x
    rfl
  · let χ := OAI.ActualEisensteinCubic.canonicalSextic (Ideal.span {p}) hgood
    have hχ₂ : χ ^ 2 ≠ 1 := OAI.ActualEisensteinCubic.canonicalSextic_pow_ne_one
      (Ideal.span {p}) hgood hchar (by decide) (by decide)
    have hs := Conjectures.EmberEdisonNumberTheory.OaiLocalThetaLinearGaussNonzero
      (OAI.ActualEisensteinCubic.O ⧸ Ideal.span {p}) χ hχ₂
    refine ⟨hs.1, ?_⟩
    intro ε hε
    rw [Nat.card_eq_fintype_card]
    exact hs.2 ψ hψ ε hε
