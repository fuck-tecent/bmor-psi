import Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeThetaContinuation.Hecke_ThetaSeries
import Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeThetaContinuation.Hecke_CharacterAnalytic

theorem Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeThetaContinuation :
    let K := CyclotomicField 3 ℚ
    let O := NumberField.RingOfIntegers K
    letI : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
    let ω : O := (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger
    ∀ (M : Ideal O) (hM : M ≠ ⊥) (χ : MulChar (O ⧸ M) ℂ),
      (∀ u : Oˣ, χ (Ideal.Quotient.mk M (u : O)) = 1) →
      ∃ F : ℂ → ℂ,
        (∀ s : ℂ, 1 < s.re → HasSum
          (fun n : ℤ × ℤ => χ (Ideal.Quotient.mk M ((n.1 : O) + (n.2 : O) * ω)) /
            ((((n.1 : ℝ) ^ 2 - (n.1 : ℝ) * (n.2 : ℝ) + (n.2 : ℝ) ^ 2) : ℝ) : ℂ) ^ s)
          (F s)) ∧
        (∀ s : ℂ, s ≠ 0 → s ≠ 1 → DifferentiableAt ℂ F s) ∧
        (χ ≠ 1 → Differentiable ℂ F) := by
  intro K O ω M hM χ hχ
  let η := OAI.SevenEighths.HeckeFamily.Character.ofResidue M hM χ hχ
  refine ⟨OAI.SevenEighths.HeckeFamily.continuedLattice η, ?_, ?_, ?_⟩
  · intro s hs
    have h := OAI.SevenEighths.HeckeTheta.latticeL_hasSum
      (OAI.SevenEighths.HeckeFamily.coefficients η) hs
    simpa only [OAI.SevenEighths.HeckeFamily.periodicCoeff_eq_elementCoeff,
      OAI.SevenEighths.HeckeFamily.continuedLattice,
      OAI.SevenEighths.HeckeFamily.elementCoeff,
      OAI.SevenEighths.HeckeFamily.coordinateElement,
      OAI.SevenEighths.HeckeFamily.omega, OAI.SevenEighths.EisensteinTheta.normForm,
      η, OAI.SevenEighths.HeckeFamily.Character.ofResidue, ω] using h
  · intro s hs0 hs1
    exact OAI.SevenEighths.HeckeFamily.continuedLattice_differentiableAt η hs0 (Or.inl hs1)
  · intro hχ
    exact OAI.SevenEighths.HeckeCharacterAnalytic.continuedLattice_entire_nonprincipal η hχ
