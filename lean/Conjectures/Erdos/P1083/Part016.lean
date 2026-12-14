import Mathlib
import Conjectures.Erdos.P1083.Part010
import Conjectures.Erdos.P1083.Part015

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.NumberTheory.PiExponent.LocalAlgebra.SplitCoordinateClosedPoint
noncomputable section
namespace OAI
noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution
open scoped IntermediateField
variable (K α β : Type*) [Field K]
variable (Q : Ideal (MvPolynomial (α ⊕ β) K)) [Q.IsPrime]
abbrev SplitLocalRing := Localization.AtPrime Q
abbrev SplitResidue := Q.ResidueField
abbrev SplitCoefficientField := FractionRing (MvPolynomial β K)
def splitLocalBeta (j : β) : SplitLocalRing K α β Q :=
  algebraMap (MvPolynomial (α ⊕ β) K) (SplitLocalRing K α β Q) (MvPolynomial.X (Sum.inr j))
def splitResidueBeta (j : β) : SplitResidue K α β Q :=
  IsLocalRing.residue (SplitLocalRing K α β Q) (splitLocalBeta K α β Q j)
variable (hB : IsTranscendenceBasis K (splitResidueBeta K α β Q))
abbrev splitCoefficientResidueAlgebra :
    Algebra (SplitCoefficientField K β) (SplitResidue K α β Q) :=
  (((IntermediateField.adjoin K (Set.range (splitResidueBeta K α β Q))).val.toRingHom).comp
    (rationalResidueEquiv (splitLocalBeta K α β Q) hB.1).toRingHom).toAlgebra
theorem splitResidue_algebraic :
    letI := splitCoefficientResidueAlgebra K α β Q hB
    Algebra.IsAlgebraic (SplitCoefficientField K β) (SplitResidue K α β Q) := by
  let := splitCoefficientResidueAlgebra K α β Q hB
  have h := hB.isAlgebraic_field
  exact (Algebra.isAlgebraic_ringHom_iff_of_comp_eq
    (rationalResidueEquiv (splitLocalBeta K α β Q) hB.1)
    (RingEquiv.refl (SplitResidue K α β Q)) (by rfl)).mp h
def closedPointEvaluation :
    letI := splitCoefficientResidueAlgebra K α β Q hB
    MvPolynomial α (SplitCoefficientField K β) →ₐ[SplitCoefficientField K β]
      SplitResidue K α β Q :=
  letI := splitCoefficientResidueAlgebra K α β Q hB
  MvPolynomial.aeval (fun i =>
    algebraMap (MvPolynomial (α ⊕ β) K) (SplitResidue K α β Q) (MvPolynomial.X (Sum.inl i)))
abbrev closedPointEvaluationRingHom :
    MvPolynomial α (SplitCoefficientField K β) →+* SplitResidue K α β Q :=
  letI := splitCoefficientResidueAlgebra K α β Q hB
  (closedPointEvaluation K α β Q hB).toRingHom
theorem closedPointEvaluation_kernel_maximal :
    (RingHom.ker (closedPointEvaluationRingHom K α β Q hB)).IsMaximal := by
  let := splitCoefficientResidueAlgebra K α β Q hB
  let := splitResidue_algebraic K α β Q hB
  exact algebraic_field_kernel_isMaximal (closedPointEvaluation K α β Q hB)
theorem closedPointEvaluation_coefficient (f : MvPolynomial β K) :
    closedPointEvaluation K α β Q hB
      (MvPolynomial.C (algebraMap (MvPolynomial β K) (SplitCoefficientField K β) f)) =
      MvPolynomial.aeval (splitResidueBeta K α β Q) f := by
  let := splitCoefficientResidueAlgebra K α β Q hB
  rw [closedPointEvaluation, MvPolynomial.aeval_C]
  change ((rationalResidueEquiv (splitLocalBeta K α β Q) hB.1
    (algebraMap (MvPolynomial β K) (SplitCoefficientField K β) f)) :
      SplitResidue K α β Q) = _
  exact rationalResidueEquiv_polynomial (splitLocalBeta K α β Q) hB.1 f
end PiExponentJets.PolynomialLocalResidueResolution
end
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.SplitClosedPointCompatibility
noncomputable section
namespace OAI
noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution
variable (K α β : Type*) [Field K]
variable (Q : Ideal (MvPolynomial (α ⊕ β) K)) [Q.IsPrime]
variable (hB : IsTranscendenceBasis K (splitResidueBeta K α β Q))
theorem closedPointEvaluation_original :
    ((closedPointEvaluationRingHom K α β Q hB).comp
      (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom).comp
      (algebraMap (MvPolynomial (α ⊕ β) K)
        (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β)) =
      algebraMap (MvPolynomial (α ⊕ β) K) (SplitResidue K α β Q) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change closedPointEvaluation K α β Q hB
      (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β
        (algebraMap (MvPolynomial (α ⊕ β) K)
          (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β)
          (MvPolynomial.C a))) = _
    have h := closedPointEvaluation_coefficient K α β Q hB (MvPolynomial.C a)
    rw [← PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv_coefficient] at h
    simpa only [RingHom.comp_apply, MvPolynomial.rename_C, MvPolynomial.aeval_C,
      IsScalarTower.algebraMap_apply K (MvPolynomial (α ⊕ β) K) (SplitResidue K α β Q),
      MvPolynomial.algebraMap_eq] using h
  · intro i
    cases i with
    | inl i =>
      let := splitCoefficientResidueAlgebra K α β Q hB
      change closedPointEvaluation K α β Q hB
        (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β
          (algebraMap (MvPolynomial (α ⊕ β) K)
            (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β)
            (MvPolynomial.X (Sum.inl i)))) = _
      rw [PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv_X_inl,
        closedPointEvaluation, MvPolynomial.aeval_X]
    | inr j =>
      let := splitCoefficientResidueAlgebra K α β Q hB
      change closedPointEvaluation K α β Q hB
        (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β
          (algebraMap (MvPolynomial (α ⊕ β) K)
            (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β)
            (MvPolynomial.X (Sum.inr j)))) = _
      rw [PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv_X_inr,
        closedPointEvaluation_coefficient, MvPolynomial.aeval_X]
      rfl
include hB in
theorem coefficientLocalization_extendedPrime_maximal :
    (Q.map (algebraMap (MvPolynomial (α ⊕ β) K)
      (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β))).IsMaximal := by
  have hker := extended_kernel_eq
    (PiExponentSiegelAux.W09.coefficientDenominators K α β)
    (algebraMap (MvPolynomial (α ⊕ β) K) (SplitResidue K α β Q))
    ((closedPointEvaluationRingHom K α β Q hB).comp
      (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom)
    (closedPointEvaluation_original K α β Q hB)
  rw [Ideal.ker_algebraMap_residueField] at hker
  rw [hker]
  change ((RingHom.ker (closedPointEvaluationRingHom K α β Q hB)).comap
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom).IsMaximal
  let := closedPointEvaluation_kernel_maximal K α β Q hB
  exact Ideal.comap_isMaximal_of_surjective _
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).surjective
theorem coefficientClosedPoint_comap :
    (RingHom.ker ((closedPointEvaluationRingHom K α β Q hB).comp
      (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom)).comap
      (algebraMap (MvPolynomial (α ⊕ β) K)
        (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β)) = Q := by
  ext f
  change closedPointEvaluation K α β Q hB
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β
      (algebraMap _ (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β) f)) = 0 ↔ f ∈ Q
  have h := RingHom.congr_fun (closedPointEvaluation_original K α β Q hB) f
  change closedPointEvaluation K α β Q hB
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β
      (algebraMap _ (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β) f)) =
        algebraMap (MvPolynomial (α ⊕ β) K) (SplitResidue K α β Q) f at h
  rw [h]
  exact Ideal.algebraMap_residueField_eq_zero
end PiExponentJets.PolynomialLocalResidueResolution
end
end OAI
end

-- DistinctDistances.TrackB.MBFibersAux
noncomputable section
namespace DistinctDistances.TrackB.MBFibersAux
open LinearMap (BilinForm)
variable {n : ℕ}
noncomputable def skewPair (n : ℕ) (i j : Fin n) : BilinForm ℂ (Fin n → ℂ) :=
  LinearMap.BilinForm.linMulLin (LinearMap.proj i) (LinearMap.proj j) -
    LinearMap.BilinForm.linMulLin (LinearMap.proj j) (LinearMap.proj i)
theorem skewPair_isAlt (n : ℕ) (i j : Fin n) : (skewPair n i j).IsAlt := by
  intro x
  simp only [skewPair, LinearMap.sub_apply, LinearMap.BilinForm.linMulLin_apply,
    LinearMap.proj_apply]
  ring
theorem skewPair_apply (n : ℕ) (i j k l : Fin n) :
    skewPair n i j (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ) =
      (if i = k then (1 : ℂ) else 0) * (if j = l then (1 : ℂ) else 0) -
        (if j = k then (1 : ℂ) else 0) * (if i = l then (1 : ℂ) else 0) := by
  simp only [skewPair, LinearMap.sub_apply, LinearMap.BilinForm.linMulLin_apply,
    LinearMap.proj_apply, Pi.single_apply]
noncomputable def skewElt (n : ℕ) (p : {x : Fin n × Fin n // x.1 < x.2}) :
    ↥(DistinctDistances.TrackB.alternatingForms (U := Fin n → ℂ)) :=
  ⟨skewPair n p.1.1 p.1.2, skewPair_isAlt n _ _⟩
set_option maxHeartbeats 1000000 in
theorem skewElt_eval (n : ℕ) (p q : {x : Fin n × Fin n // x.1 < x.2}) :
    skewPair n p.1.1 p.1.2 (Pi.single q.1.1 1 : Fin n → ℂ)
      (Pi.single q.1.2 1 : Fin n → ℂ) = (if p = q then (1 : ℂ) else 0) := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  obtain ⟨⟨k, l⟩, hkl⟩ := q
  dsimp only at hij hkl ⊢
  rw [skewPair_apply]
  have hsecond : (if j = k then (1 : ℂ) else 0) * (if i = l then (1 : ℂ) else 0) = 0 := by
    by_cases hjk : j = k
    · by_cases hil : i = l
      · subst hjk
        subst hil
        exact False.elim (lt_asymm hkl hij)
      · simp [hil]
    · simp [hjk]
  rw [hsecond, sub_zero]
  have hiff : (⟨(i, j), hij⟩ : {x : Fin n × Fin n // x.1 < x.2}) =
      (⟨(k, l), hkl⟩ : {x : Fin n × Fin n // x.1 < x.2}) ↔ (i = k ∧ j = l) := by
    constructor
    · intro h
      have hval : (i, j) = (k, l) := congrArg Subtype.val h
      simpa using hval
    · rintro ⟨rfl, rfl⟩
      rfl
  by_cases hconj : i = k ∧ j = l
  · have hpq : (⟨(i, j), hij⟩ : {x : Fin n × Fin n // x.1 < x.2}) =
        (⟨(k, l), hkl⟩ : {x : Fin n × Fin n // x.1 < x.2}) := hiff.mpr hconj
    obtain ⟨rfl, rfl⟩ := hconj
    simp [hpq]
  · have hpq : ¬ (⟨(i, j), hij⟩ : {x : Fin n × Fin n // x.1 < x.2}) =
        (⟨(k, l), hkl⟩ : {x : Fin n × Fin n // x.1 < x.2}) := fun h => hconj (hiff.mp h)
    simp only [hpq, ite_false]
    by_cases hik : i = k
    · have hjl : j ≠ l := fun hjl => hconj ⟨hik, hjl⟩
      simp [hik, hjl]
    · simp [hik]
noncomputable def skewEval (n : ℕ) (q : {x : Fin n × Fin n // x.1 < x.2}) :
    Module.Dual ℂ ↥(DistinctDistances.TrackB.alternatingForms (U := Fin n → ℂ)) where
  toFun := fun D => D.1 (Pi.single q.1.1 1 : Fin n → ℂ) (Pi.single q.1.2 1 : Fin n → ℂ)
  map_add' := by
    intro a b
    rfl
  map_smul' := by
    intro a b
    rfl
theorem skewElt_dual (n : ℕ) (p q : {x : Fin n × Fin n // x.1 < x.2}) :
    skewEval n q (skewElt n p) = (if q = p then (1 : ℂ) else 0) := by
  simp only [skewEval, skewElt]
  have h := skewElt_eval n p q
  by_cases heq : q = p
  · subst heq
    simp [h]
  · simp [heq, Ne.symm heq] at h ⊢
    exact h
theorem skewElt_linearIndependent (n : ℕ) :
    LinearIndependent ℂ (skewElt n) := by
  apply LinearIndependent.of_pairwise_dual_eq_zero_one (skewElt n) (skewEval n)
  · intro i j hij
    simp only [skewElt_dual]
    simp [hij]
  · intro i
    simp [skewElt_dual]
set_option maxHeartbeats 1000000 in
theorem skewElt_span (n : ℕ) :
    Submodule.span ℂ (Set.range (skewElt n)) = ⊤ := by
  classical
  rw [Submodule.eq_top_iff']
  intro D
  let c : {x : Fin n × Fin n // x.1 < x.2} → ℂ := fun p =>
    D.1 (Pi.single p.1.1 1 : Fin n → ℂ) (Pi.single p.1.2 1 : Fin n → ℂ)
  let S : ↥(DistinctDistances.TrackB.alternatingForms (U := Fin n → ℂ)) :=
    ∑ p : {x : Fin n × Fin n // x.1 < x.2}, c p • skewElt n p
  have hS_mem : S ∈ Submodule.span ℂ (Set.range (skewElt n)) := by
    apply Submodule.sum_mem
    intro p _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨p, rfl⟩
  have hDS : D = S := by
    apply Subtype.ext
    apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℂ (Fin n))
    intro k l
    have hbasis : ∀ m : Fin n, Pi.basisFun ℂ (Fin n) m = (Pi.single m 1 : Fin n → ℂ) := by
      intro m
      simp [Pi.basisFun_apply]
    rw [hbasis k, hbasis l]
    have hval : (S : BilinForm ℂ (Fin n → ℂ)) =
        ∑ p : {x : Fin n × Fin n // x.1 < x.2},
          c p • (((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ))) := by
      simp [S]
    have heval : ∀ k l : Fin n, (S : BilinForm ℂ (Fin n → ℂ))
        (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ) =
        ∑ p : {x : Fin n × Fin n // x.1 < x.2},
          c p * ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
          (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ)) := by
      intro k l
      rw [hval]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [heval]
    show D.1 (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ) = _
    have hc_def : ∀ p : {x : Fin n × Fin n // x.1 < x.2}, c p =
        D.1 (Pi.single p.1.1 1 : Fin n → ℂ) (Pi.single p.1.2 1 : Fin n → ℂ) := fun p => rfl
    by_cases hkl : k = l
    · subst hkl
      have hD0 : D.1 (Pi.single k 1 : Fin n → ℂ) (Pi.single k 1 : Fin n → ℂ) = 0 :=
        D.2 _
      rw [hD0]
      symm
      apply Finset.sum_eq_zero
      intro p _
      have hBp0 : ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
          (Pi.single k 1 : Fin n → ℂ) (Pi.single k 1 : Fin n → ℂ)) = 0 := by
        have h : skewPair n p.1.1 p.1.2
            (Pi.single k 1 : Fin n → ℂ) (Pi.single k 1 : Fin n → ℂ) = 0 :=
          (skewPair_isAlt n p.1.1 p.1.2) _
        have hcoe : ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
            (Pi.single k 1 : Fin n → ℂ) (Pi.single k 1 : Fin n → ℂ)) =
            skewPair n p.1.1 p.1.2
              (Pi.single k 1 : Fin n → ℂ) (Pi.single k 1 : Fin n → ℂ) := rfl
        rw [hcoe]
        exact h
      simp only [hBp0, mul_zero]
    · by_cases hlt : k < l
      · let q : {x : Fin n × Fin n // x.1 < x.2} := ⟨(k, l), hlt⟩
        have hsum : (∑ p : {x : Fin n × Fin n // x.1 < x.2},
            D.1 (Pi.single p.1.1 1 : Fin n → ℂ)
            (Pi.single p.1.2 1 : Fin n → ℂ) *
            ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
              (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ))) =
            D.1 (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ) := by
          have hkr : ∀ p : {x : Fin n × Fin n // x.1 < x.2},
              D.1 (Pi.single p.1.1 1 : Fin n → ℂ)
                (Pi.single p.1.2 1 : Fin n → ℂ) *
              ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
                (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ)) =
              (if p = q then D.1 (Pi.single k 1 : Fin n → ℂ)
                (Pi.single l 1 : Fin n → ℂ) else 0) := by
            intro p
            have hB : ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
                (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ)) =
                (if p = q then (1 : ℂ) else 0) := by
              have h := skewElt_eval n p q
              have hq1 : (q : {x : Fin n × Fin n // x.1 < x.2}).1.1 = k := rfl
              have hq2 : (q : {x : Fin n × Fin n // x.1 < x.2}).1.2 = l := rfl
              rw [hq1, hq2] at h
              exact h
            rw [hB]
            by_cases hpq : p = q
            · subst hpq
              simp [q]
            · simp [hpq]
          simp only [hkr]
          simp
        have hmatch : (∑ p : {x : Fin n × Fin n // x.1 < x.2},
            c p * ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
              (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ))) =
            (∑ p : {x : Fin n × Fin n // x.1 < x.2},
            D.1 (Pi.single p.1.1 1 : Fin n → ℂ)
            (Pi.single p.1.2 1 : Fin n → ℂ) *
            ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
              (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ))) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [hc_def]
        rw [hmatch]
        exact hsum.symm
      · have hgt : l < k := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hkl)
        let q : {x : Fin n × Fin n // x.1 < x.2} := ⟨(l, k), hgt⟩
        have hDswap : D.1 (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ) =
            - D.1 (Pi.single l 1 : Fin n → ℂ) (Pi.single k 1 : Fin n → ℂ) := by
          have h := D.2.neg_eq (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ)
          calc
            D.1 _ _ = - - D.1 _ _ := (neg_neg _).symm
            _ = - D.1 _ _ := by rw [h]
        have hBswap : ∀ p : {x : Fin n × Fin n // x.1 < x.2},
            ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
              (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ)) =
            - ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
              (Pi.single l 1 : Fin n → ℂ) (Pi.single k 1 : Fin n → ℂ)) := by
          intro p
          have h := (skewPair_isAlt n p.1.1 p.1.2).neg_eq
            (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ)
          have hcoe : ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
              (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ)) =
              skewPair n p.1.1 p.1.2
                (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ) := rfl
          have hcoe2 : ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
              (Pi.single l 1 : Fin n → ℂ) (Pi.single k 1 : Fin n → ℂ)) =
              skewPair n p.1.1 p.1.2
                (Pi.single l 1 : Fin n → ℂ) (Pi.single k 1 : Fin n → ℂ) := rfl
          rw [hcoe, hcoe2]
          calc
            skewPair n p.1.1 p.1.2 _ _ = - - skewPair n p.1.1 p.1.2 _ _ := (neg_neg _).symm
            _ = - skewPair n p.1.1 p.1.2 _ _ := by rw [h]
        have hsum : (∑ p : {x : Fin n × Fin n // x.1 < x.2},
            D.1 (Pi.single p.1.1 1 : Fin n → ℂ)
            (Pi.single p.1.2 1 : Fin n → ℂ) *
            ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
              (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ))) =
            D.1 (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ) := by
          rw [hDswap]
          have hkr : ∀ p : {x : Fin n × Fin n // x.1 < x.2},
              D.1 (Pi.single p.1.1 1 : Fin n → ℂ)
                (Pi.single p.1.2 1 : Fin n → ℂ) *
              (- ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
                (Pi.single l 1 : Fin n → ℂ) (Pi.single k 1 : Fin n → ℂ))) =
              (if p = q then - D.1 (Pi.single l 1 : Fin n → ℂ)
                (Pi.single k 1 : Fin n → ℂ) else 0) := by
            intro p
            have hB : ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
                (Pi.single l 1 : Fin n → ℂ) (Pi.single k 1 : Fin n → ℂ)) =
                (if p = q then (1 : ℂ) else 0) := by
              have h := skewElt_eval n p q
              have hq1 : (q : {x : Fin n × Fin n // x.1 < x.2}).1.1 = l := rfl
              have hq2 : (q : {x : Fin n × Fin n // x.1 < x.2}).1.2 = k := rfl
              rw [hq1, hq2] at h
              have hcoe : ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
                  (Pi.single l 1 : Fin n → ℂ) (Pi.single k 1 : Fin n → ℂ)) =
                  skewPair n p.1.1 p.1.2
                    (Pi.single l 1 : Fin n → ℂ) (Pi.single k 1 : Fin n → ℂ) := rfl
              rw [hcoe]
              exact h
            rw [hB]
            by_cases hpq : p = q
            · subst hpq
              simp [q]
            · simp [hpq]
          have hrewrite : (∑ p : {x : Fin n × Fin n // x.1 < x.2},
              D.1 (Pi.single p.1.1 1 : Fin n → ℂ)
              (Pi.single p.1.2 1 : Fin n → ℂ) *
              ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
                (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ))) =
              (∑ p : {x : Fin n × Fin n // x.1 < x.2},
              D.1 (Pi.single p.1.1 1 : Fin n → ℂ)
              (Pi.single p.1.2 1 : Fin n → ℂ) *
              (- ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
                (Pi.single l 1 : Fin n → ℂ) (Pi.single k 1 : Fin n → ℂ)))) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [hBswap p]
          rw [hrewrite]
          simp only [hkr]
          simp
        have hmatch : (∑ p : {x : Fin n × Fin n // x.1 < x.2},
            c p * ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
              (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ))) =
            (∑ p : {x : Fin n × Fin n // x.1 < x.2},
            D.1 (Pi.single p.1.1 1 : Fin n → ℂ)
            (Pi.single p.1.2 1 : Fin n → ℂ) *
            ((((skewElt n p).1 : BilinForm ℂ (Fin n → ℂ)))
              (Pi.single k 1 : Fin n → ℂ) (Pi.single l 1 : Fin n → ℂ))) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [hc_def]
        rw [hmatch]
        exact hsum.symm
  exact hDS ▸ hS_mem
noncomputable def skewBasis (n : ℕ) :
    Module.Basis {x : Fin n × Fin n // x.1 < x.2} ℂ
      ↥(DistinctDistances.TrackB.alternatingForms (U := Fin n → ℂ)) :=
  Module.Basis.mk (skewElt_linearIndependent n) (by simp [skewElt_span n])
theorem finrank_skewFin (n : ℕ) :
    Module.finrank ℂ ↥(DistinctDistances.TrackB.alternatingForms (U := Fin n → ℂ)) =
      n.choose 2 := by
  classical
  have h := Module.finrank_eq_card_basis (skewBasis n)
  rw [h]
  have hcard : Fintype.card {x : Fin n × Fin n // x.1 < x.2} = n.choose 2 := by
    rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]
  exact hcard
section General
variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
set_option maxHeartbeats 1000000 in
noncomputable def altCongr (E : U ≃ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ)) :
    ↥(DistinctDistances.TrackB.alternatingForms (U := U)) ≃ₗ[ℂ]
      ↥(DistinctDistances.TrackB.alternatingForms
        (U := Fin (Module.finrank ℂ U) → ℂ)) where
  toFun D := ⟨LinearMap.BilinForm.congr E D.1, fun x => D.2 (E.symm x)⟩
  invFun D := ⟨LinearMap.BilinForm.congr E.symm D.1, fun x => D.2 (E x)⟩
  left_inv D := by
    apply Subtype.ext
    show LinearMap.BilinForm.congr E.symm
      (LinearMap.BilinForm.congr E D.1) = D.1
    rw [LinearMap.BilinForm.congr_congr, E.self_trans_symm,
      LinearMap.BilinForm.congr_refl]
    rfl
  right_inv D := by
    apply Subtype.ext
    show LinearMap.BilinForm.congr E
      (LinearMap.BilinForm.congr E.symm D.1) = D.1
    rw [LinearMap.BilinForm.congr_congr, E.symm_trans_self,
      LinearMap.BilinForm.congr_refl]
    rfl
  map_add' := by
    intro a b
    apply Subtype.ext
    simp [map_add]
  map_smul' := by
    intro a b
    apply Subtype.ext
    simp [map_smul]
theorem finrank_alternatingForms :
    Module.finrank ℂ ↥(DistinctDistances.TrackB.alternatingForms (U := U)) =
      (Module.finrank ℂ U).choose 2 := by
  classical
  let E : U ≃ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
    LinearEquiv.ofFinrankEq U _ (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  have h := (altCongr E).finrank_eq
  rw [finrank_skewFin] at h
  exact h
end General
end DistinctDistances.TrackB.MBFibersAux
end

-- DistinctDistances.TrackB.EvaluationFibers
noncomputable section
namespace DistinctDistances.TrackB
open LinearMap (BilinForm)
variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
def alternatingEvaluation (v : U) : alternatingForms (U := U) →ₗ[ℂ] Module.Dual ℂ U where
  toFun := fun D => D.1 v
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
def homogeneousEvaluation (v : U) :
    (ℂ × alternatingForms (U := U)) →ₗ[ℂ] (ℂ × Module.Dual ℂ U) where
  toFun := fun x => (x.1, alternatingEvaluation v x.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
def incidenceFiber (v : U) (t : ℂ) (y : Module.Dual ℂ U) :
    Submodule ℂ (ℂ × alternatingForms (U := U)) :=
  (Submodule.span ℂ {(t, y)}).comap (homogeneousEvaluation v)
theorem alternating_kernel_descends (v : U) (D : BilinForm ℂ U)
    (hD : D.IsAlt) (hker : D v = 0) :
    ∃ Dbar : BilinForm ℂ (U ⧸ Submodule.span ℂ {v}), Dbar.IsAlt ∧
      ∀ x w : U, D x w = Dbar ((Submodule.span ℂ {v}).mkQ x)
        ((Submodule.span ℂ {v}).mkQ w) := by
  let S := Submodule.span ℂ {v}
  have hleft : S ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr
    intro x hx
    have hx' : x = v := Set.mem_singleton_iff.mp hx
    subst x
    exact LinearMap.mem_ker.mpr hker
  have hright : S ≤ LinearMap.ker (LinearMap.flip D) := by
    rw [hD.isRefl.ker_flip]
    exact hleft
  let Dbar : BilinForm ℂ (U ⧸ S) := D.liftQ₂ S S hleft hright
  have hbar : Dbar.IsAlt := by
    intro x
    obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp (show x ∈ LinearMap.range S.mkQ by
      rw [S.range_mkQ]
      trivial)
    simpa [Dbar] using hD z
  refine ⟨Dbar, hbar, ?_⟩
  intro x w
  simpa [Dbar] using (LinearMap.liftQ₂_mk hleft hright x w).symm
set_option maxHeartbeats 1000000 in
theorem alternatingEvaluation_kernel_finrank (v : U) (hv : v ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (alternatingEvaluation v)) =
      (Module.finrank ℂ U - 1).choose 2 := by
  have hspan1 : Module.finrank ℂ ↥(Submodule.span ℂ {v}) = 1 := by
    let f : ℂ →ₗ[ℂ] ↥(Submodule.span ℂ {v}) :=
      { toFun := fun c => ⟨c • v, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)⟩,
        map_add' := fun a b => by
          apply Subtype.ext
          show (a + b) • v = a • v + b • v
          exact add_smul _ _ _,
        map_smul' := fun a b => by
          apply Subtype.ext
          show (a * b) • v = a • (b • v)
          exact mul_smul _ _ _ }
    have hinj : Function.Injective f := by
      intro a b hab
      have hcoe : a • v = b • v := congrArg Subtype.val hab
      have h0 : (a - b) • v = 0 := by
        simp only [sub_smul, hcoe, sub_self]
      rcases smul_eq_zero.mp h0 with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hv
    have hsurjf : Function.Surjective f := by
      intro w
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp w.2
      exact ⟨a, Subtype.ext ha⟩
    have e1 := LinearEquiv.ofBijective f ⟨hinj, hsurjf⟩
    have h1 := e1.finrank_eq
    rw [Module.finrank_self] at h1
    exact h1.symm
  have hQdim : Module.finrank ℂ (U ⧸ Submodule.span ℂ {v}) =
      Module.finrank ℂ U - 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank (R := ℂ)
      (M := U) (Submodule.span ℂ {v})
    rw [hspan1] at hsum
    omega
  have hsurjQ : Function.Surjective (Submodule.span ℂ {v}).mkQ :=
    Submodule.mkQ_surjective _
  have extQ : ∀ B1 B2 : BilinForm ℂ (U ⧸ Submodule.span ℂ {v}),
      (∀ x w : U, B1 ((Submodule.span ℂ {v}).mkQ x)
        ((Submodule.span ℂ {v}).mkQ w) =
        B2 ((Submodule.span ℂ {v}).mkQ x)
        ((Submodule.span ℂ {v}).mkQ w)) → B1 = B2 := by
    intro B1 B2 h
    apply LinearMap.ext
    intro q1
    obtain ⟨x1, rfl⟩ := hsurjQ q1
    apply LinearMap.ext
    intro q2
    obtain ⟨x2, rfl⟩ := hsurjQ q2
    exact h x1 x2
  let Pb : ↥(DistinctDistances.TrackB.alternatingForms
      (U := U ⧸ Submodule.span ℂ {v})) →ₗ[ℂ]
      ↥(LinearMap.ker (alternatingEvaluation v)) :=
    { toFun := fun Db =>
        ⟨⟨Db.1.comp (Submodule.span ℂ {v}).mkQ (Submodule.span ℂ {v}).mkQ,
          fun x => by
            rw [LinearMap.BilinForm.comp_apply]
            exact Db.2 _⟩,
        by
          rw [LinearMap.mem_ker]
          apply LinearMap.ext
          intro w
          show (Db.1.comp (Submodule.span ℂ {v}).mkQ
            (Submodule.span ℂ {v}).mkQ) v w = 0
          rw [LinearMap.BilinForm.comp_apply]
          have hmv : (Submodule.span ℂ {v}).mkQ v = 0 := by
            have hmem : (Submodule.span ℂ {v}).mkQ v ∈
                Submodule.map (Submodule.span ℂ {v}).mkQ
                  (Submodule.span ℂ {v}) :=
              Submodule.mem_map.mpr
                ⟨v, Submodule.mem_span_singleton_self v, rfl⟩
            rw [Submodule.mkQ_map_self] at hmem
            simpa using hmem
          rw [hmv, map_zero, LinearMap.zero_apply]⟩,
      map_add' := fun a b => by
        apply Subtype.ext
        apply Subtype.ext
        show (a.1 + b.1).comp (Submodule.span ℂ {v}).mkQ
            (Submodule.span ℂ {v}).mkQ =
          (a.1.comp (Submodule.span ℂ {v}).mkQ (Submodule.span ℂ {v}).mkQ) +
            (b.1.comp (Submodule.span ℂ {v}).mkQ (Submodule.span ℂ {v}).mkQ)
        apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro w
        simp only [LinearMap.BilinForm.comp_apply, LinearMap.add_apply],
      map_smul' := fun a b => by
        apply Subtype.ext
        apply Subtype.ext
        show ((a • b.1).comp (Submodule.span ℂ {v}).mkQ
            (Submodule.span ℂ {v}).mkQ) =
          a • ((b.1.comp (Submodule.span ℂ {v}).mkQ
            (Submodule.span ℂ {v}).mkQ))
        apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro w
        simp only [LinearMap.BilinForm.comp_apply, LinearMap.smul_apply,
          smul_eq_mul] }
  have hinj : Function.Injective Pb := by
    intro D1 D2 hD
    have hB : D1.1 = D2.1 := by
      apply extQ
      intro x w
      have h1 : (Pb D1).1.1 x w = (Pb D2).1.1 x w := by rw [hD]
      have e1 : (Pb D1).1.1 x w =
          D1.1 ((Submodule.span ℂ {v}).mkQ x)
            ((Submodule.span ℂ {v}).mkQ w) := by
        show (D1.1.comp _ _) x w = _
        rw [LinearMap.BilinForm.comp_apply]
      have e2 : (Pb D2).1.1 x w =
          D2.1 ((Submodule.span ℂ {v}).mkQ x)
            ((Submodule.span ℂ {v}).mkQ w) := by
        show (D2.1.comp _ _) x w = _
        rw [LinearMap.BilinForm.comp_apply]
      rw [e1, e2] at h1
      exact h1
    exact Subtype.ext hB
  have hsurj : Function.Surjective Pb := by
    intro Dd
    have hDv : Dd.1.1 v = 0 :=
      LinearMap.mem_ker.mp Dd.2
    obtain ⟨Dbar, hDbar, hspec⟩ :=
      alternating_kernel_descends v Dd.1.1 Dd.1.2 hDv
    refine ⟨⟨Dbar, hDbar⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    show (Dbar.comp (Submodule.span ℂ {v}).mkQ
        (Submodule.span ℂ {v}).mkQ) = Dd.1.1
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro w
    rw [LinearMap.BilinForm.comp_apply]
    exact (hspec x w).symm
  have e := LinearEquiv.ofBijective Pb ⟨hinj, hsurj⟩
  have hre := e.finrank_eq
  rw [MBFibersAux.finrank_alternatingForms] at hre
  rw [hQdim] at hre
  exact hre.symm
end DistinctDistances.TrackB
end
