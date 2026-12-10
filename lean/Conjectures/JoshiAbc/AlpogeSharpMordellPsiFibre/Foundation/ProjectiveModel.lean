import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Etale.Field
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Etale.Locus
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/- Adapted from Conjectures.JoshiAbc.AlpogeSharpMordellFiniteBadReduction at 47fa4090b. -/

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PsiFibreMarkedLocus

theorem etale_at_closed_point {F : Type} [Field F] [CharZero F] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of F)) [LocallyOfFiniteType f] (y : X) (hc : IsClosed {y}) :
    Etale (X.fromSpecResidueField y ≫ f) := by
  let : IsClosedImmersion (X.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hc
  have h : IsFinite (X.fromSpecResidueField y ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  let φ := Spec.preimage (X.fromSpecResidueField y ≫ f)
  have hφ : Spec.map φ = X.fromSpecResidueField y ≫ f := Spec.map_preimage _
  rw [← hφ] at h ⊢
  let := φ.hom.toAlgebra
  let : Module.Finite F (X.residueField y) := (IsFinite.SpecMap_iff φ).mp h
  have : Algebra.FormallyEtale F (X.residueField y) := Algebra.FormallyEtale.of_isSeparable _ _
  let : Algebra.FinitePresentation F (X.residueField y) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
  change Algebra.Etale F (X.residueField y)
  exact {}

end PsiFibreMarkedLocus
end
section




/-

Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.

Adapted from TauCetiProject/TauCeti, commit d91980bdc255,

AlgebraicGeometry/Morphisms/Dominant, Morphisms/Separated, and Birational/RationalMap.

Apache License, Version 2.0. The license is reproduced in the repository LICENSE.

Changes: retain the results used by the chart extension and give explicit compositions.

-/



open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X Y S : Scheme.{u}}

theorem Scheme.IsSeparated.psiFibre_of_isSeparated (f : X ⟶ S) [IsSeparated f] [S.IsSeparated] :
    X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

instance psiFibre_isDominant_fromSpecStalk_genericPoint [IrreducibleSpace X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) :=
  ⟨(dense_iff_closure_eq.mpr (genericPoint_closure _)).mono
    (Set.singleton_subset_iff.mpr ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint⟩)⟩

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

variable {X Y S : Scheme.{u}}

theorem Opens.psiFibre_SpecMap_stalkSpecializes_fromSpecStalkOfMem (U : X.Opens) {x y : X} (h : y ⤳ x)
    (hx : x ∈ U) :
    Spec.map (X.presheaf.stalkSpecializes h) ≫ U.fromSpecStalkOfMem x hx =
      U.fromSpecStalkOfMem y (h.mem_open U.2 hx) := by
  rw [← cancel_mono U.ι]
  simp [SpecMap_stalkSpecializes_fromSpecStalk]

theorem PartialMap.psiFibre_SpecMap_stalkSpecializes_fromSpecStalkOfMem [IrreducibleSpace X]
    (g : X.PartialMap Y) {x : X} (hx : x ∈ g.domain) :
    Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      g.fromSpecStalkOfMem hx = g.fromFunctionField := by
  unfold PartialMap.fromFunctionField PartialMap.fromSpecStalkOfMem
  rw [← Category.assoc, Opens.psiFibre_SpecMap_stalkSpecializes_fromSpecStalkOfMem]

theorem RationalMap.psiFibre_toPartialMap_domain [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y) :
    f.toPartialMap.domain = f.domain := (rfl)

noncomputable def RationalMap.psiFibreToHom [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y)
    (hf : f.domain = ⊤) : X ⟶ Y :=
  X.topIso.inv ≫ X.homOfLE (f.psiFibre_toPartialMap_domain.trans hf).ge ≫ f.toPartialMap.hom

theorem RationalMap.psiFibre_fromSpecStalk_toHom [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y)
    (hf : f.domain = ⊤) (x : X) :
    X.fromSpecStalk x ≫ f.psiFibreToHom hf = f.toPartialMap.fromSpecStalkOfMem
      ((f.psiFibre_toPartialMap_domain.trans hf).ge (Set.mem_univ x)) := by
  rw [psiFibreToHom, PartialMap.fromSpecStalkOfMem, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (Opens.ι _)]
  simp

theorem RationalMap.psiFibre_fromSpecStalk_genericPoint_toHom [IsIntegral X] [Y.IsSeparated] (f : X ⤏ Y)
    (hf : f.domain = ⊤) :
    X.fromSpecStalk (genericPoint X) ≫ f.psiFibreToHom hf = f.fromFunctionField := by
  rw [psiFibre_fromSpecStalk_toHom]
  conv_rhs => rw [← f.toRationalMap_toPartialMap, fromFunctionField_toRationalMap]

variable [X.Over S] [Y.Over S] [IsIntegral X] [UniversallyClosed (Y ↘ S)] [LocallyOfFiniteType (Y ↘ S)]

theorem RationalMap.psiFibre_domain_ofFunctionField_eq_top
    (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x)) (φ : Spec X.functionField ⟶ Y)
    (hφ : φ ≫ Y ↘ S = X.fromSpecStalk _ ≫ X ↘ S) :
    (ofFunctionField (X ↘ S) (Y ↘ S) φ hφ).domain = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have := hX x
  have hηx := (genericPoint_spec X).specializes (Set.mem_univ x)
  have hsq : CommSq φ (Spec.map (CommRingCat.ofHom
      (algebraMap (X.presheaf.stalk x) X.functionField))) (Y ↘ S) (X.fromSpecStalk x ≫ X ↘ S) :=
    ⟨by rw [hφ, ← SpecMap_stalkSpecializes_fromSpecStalk_assoc hηx]; rfl⟩
  obtain ⟨l, hl₁, hl₂⟩ := (UniversallyClosed.eq_valuativeCriterion.le _ _ (Y ↘ S) ‹_›).1
    { R := X.presheaf.stalk x, K := X.functionField, i₁ := φ, i₂ := _, commSq := hsq }
    |>.exists_lift
  dsimp only at hl₁ hl₂
  let g := PartialMap.ofFromSpecStalk (X ↘ S) (Y ↘ S) l hl₂
  refine RationalMap.mem_domain.mpr ⟨g, PartialMap.mem_domain_ofFromSpecStalk _ _ _ _, ?_⟩
  refine RationalMap.eq_of_fromFunctionField_eq _ _ ?_
  rw [fromFunctionField_ofFunctionField, fromFunctionField_toRationalMap, ← hl₁,
    ← PartialMap.fromSpecStalkOfMem_ofFromSpecStalk (X ↘ S) (Y ↘ S) l hl₂,
    ← g.psiFibre_SpecMap_stalkSpecializes_fromSpecStalkOfMem]
  rfl

variable [S.IsSeparated] [IsSeparated (Y ↘ S)]

noncomputable def psiFibre_homOfFunctionField (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (φ : Spec X.functionField ⟶ Y) (hφ : φ ≫ Y ↘ S = X.fromSpecStalk _ ≫ X ↘ S) : X ⟶ Y :=
  have := Scheme.IsSeparated.psiFibre_of_isSeparated (Y ↘ S)
  (RationalMap.ofFunctionField (X ↘ S) (Y ↘ S) φ hφ).psiFibreToHom
    (RationalMap.psiFibre_domain_ofFunctionField_eq_top hX φ hφ)

variable (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x)) (φ : Spec X.functionField ⟶ Y)
  (hφ : φ ≫ Y ↘ S = X.fromSpecStalk _ ≫ X ↘ S)

theorem psiFibre_fromSpecStalk_homOfFunctionField :
    X.fromSpecStalk (genericPoint X) ≫ psiFibre_homOfFunctionField hX φ hφ = φ := by
  have := Scheme.IsSeparated.psiFibre_of_isSeparated (Y ↘ S)
  rw [psiFibre_homOfFunctionField, RationalMap.psiFibre_fromSpecStalk_genericPoint_toHom,
    RationalMap.fromFunctionField_ofFunctionField]

instance psiFibre_isOver_homOfFunctionField : (psiFibre_homOfFunctionField hX φ hφ).IsOver S := by
  rw [Hom.isOver_iff]
  refine ext_of_isDominant (ι := X.fromSpecStalk (genericPoint X)) ?_
  rw [← Category.assoc, psiFibre_fromSpecStalk_homOfFunctionField, hφ]

end AlgebraicGeometry.Scheme
end

section

-- Adapted for this proof from AxiomMath/Stacks, revision 73a233be04f7, under Apache-2.0.
-- Source files: Limits/PsiFibreProjectiveSpace, Limits/AffineIntoProjective, Morphisms/PseudoCoherentFrom.
-- https://github.com/AxiomMath/Stacks/tree/73a233be04f7/StacksFrontier/AlgebraicGeometry
-- License: https://github.com/AxiomMath/Stacks/blob/73a233be04f7/LICENSE
-- The chosen total-degree grading is local to the constructions below.

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry

universe u

local instance polynomialGrading (σ : Type*) (R : Type*) [CommRing R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

def PsiFibreProjectiveSpaceZ (n : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))

def PsiFibreProjectiveSpace (n : ℕ) (S : Scheme.{u}) : Scheme.{u} :=
  pullback (terminal.from S) (terminal.from (PsiFibreProjectiveSpaceZ.{u} n))

namespace PsiFibreProjectiveSpace

section GradeZero

variable (σ : Type*) (R : Type u) [CommRing R]

instance : IsScalarTower R (MvPolynomial.homogeneousSubmodule σ R 0) (MvPolynomial σ R) :=
  ⟨fun x y z ↦ by
    change ((x • y : MvPolynomial.homogeneousSubmodule σ R 0) : MvPolynomial σ R) * z = _
    rw [Submodule.coe_smul]
    exact smul_mul_assoc x _ z⟩

instance [Finite σ] :
    Algebra.FiniteType (MvPolynomial.homogeneousSubmodule σ R 0) (MvPolynomial σ R) :=
  Algebra.FiniteType.of_restrictScalars_finiteType R _ _

def gradeZeroEquiv : R ≃+* (MvPolynomial.homogeneousSubmodule σ R 0) :=
  RingEquiv.ofBijective (algebraMap R (MvPolynomial.homogeneousSubmodule σ R 0)) <| by
    refine ⟨fun a b hab ↦ MvPolynomial.C_injective σ R ?_, ?_⟩
    · simpa [SetLike.GradeZero.coe_algebraMap] using congrArg Subtype.val hab
    · rintro ⟨y, hy⟩
      rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.one_eq_range] at hy
      obtain ⟨r, hr⟩ := hy
      exact ⟨r, Subtype.ext (by simpa [SetLike.GradeZero.coe_algebraMap] using hr)⟩

end GradeZero

variable (n : ℕ) (S : Scheme.{u})

instance over : (PsiFibreProjectiveSpace n S).CanonicallyOver S where
  hom := pullback.fst _ _

lemma over_hom : (PsiFibreProjectiveSpace n S ↘ S) =
    pullback.fst (terminal.from S) (terminal.from (PsiFibreProjectiveSpaceZ.{u} n)) :=
  rfl

def toProjectiveSpaceZ : PsiFibreProjectiveSpace n S ⟶ PsiFibreProjectiveSpaceZ.{u} n :=
  pullback.snd _ _

def specGradeZeroIsTerminal :
    IsTerminal (Spec (.of (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ) 0))) :=
  specULiftZIsTerminal.ofIso
    (asIso (Spec.map (gradeZeroEquiv (Fin (n + 1)) (ULift.{u} ℤ)).toCommRingCatIso.hom)).symm

theorem isProper_terminal_from : IsProper (terminal.from (PsiFibreProjectiveSpaceZ.{u} n)) := by
  change IsProper (terminal.from
    (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))))
  rw [terminal.hom_ext (terminal.from _) (Proj.toSpecZero _ ≫
      ((specGradeZeroIsTerminal n).uniqueUpToIso terminalIsTerminal).hom),
    MorphismProperty.cancel_right_of_respectsIso (P := @IsProper)]
  infer_instance

instance instIsProperOver : IsProper (PsiFibreProjectiveSpace n S ↘ S) := by
  rw [over_hom]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback (terminal.from S) (terminal.from (PsiFibreProjectiveSpaceZ.{u} n))).flip
    (isProper_terminal_from n)

instance [CompactSpace S] : CompactSpace (PsiFibreProjectiveSpace n S) :=
  QuasiCompact.compactSpace_of_compactSpace (PsiFibreProjectiveSpace n S ↘ S)

def baseChangeIso {S T : Scheme.{u}} (g : S ⟶ T) :
    pullback (PsiFibreProjectiveSpace n T ↘ T) g ≅ PsiFibreProjectiveSpace n S :=
  (pullbackSymmetry (pullback.fst (terminal.from T)
      (terminal.from (PsiFibreProjectiveSpaceZ.{u} n))) g).trans
    ((pullbackRightPullbackFstIso
        (terminal.from T) (terminal.from (PsiFibreProjectiveSpaceZ.{u} n)) g).trans
      (pullback.congrHom (terminal.comp_from g) rfl))

theorem baseChangeIso_hom_over {S T : Scheme.{u}} (g : S ⟶ T) :
    (baseChangeIso n g).hom ≫ (PsiFibreProjectiveSpace n S ↘ S) =
      pullback.snd (PsiFibreProjectiveSpace n T ↘ T) g := by
  change ((pullbackSymmetry (pullback.fst (terminal.from T)
      (terminal.from (PsiFibreProjectiveSpaceZ.{u} n))) g).hom ≫
    (pullbackRightPullbackFstIso
      (terminal.from T) (terminal.from (PsiFibreProjectiveSpaceZ.{u} n)) g).hom ≫
    (pullback.congrHom (terminal.comp_from g) rfl).hom) ≫
      pullback.fst (terminal.from S) (terminal.from (PsiFibreProjectiveSpaceZ.{u} n)) =
    pullback.snd (pullback.fst (terminal.from T)
      (terminal.from (PsiFibreProjectiveSpaceZ.{u} n))) g
  simp only [Category.assoc, pullback.congrHom_hom, pullback.map,
    pullback.lift_fst, Category.comp_id,
    pullbackRightPullbackFstIso_hom_fst, pullbackSymmetry_hom_comp_fst]

end PsiFibreProjectiveSpace

end AlgebraicGeometry

end

open CategoryTheory Limits HomogeneousLocalization MvPolynomial

noncomputable section

namespace AlgebraicGeometry

universe u

namespace PsiFibreProjectiveSpace

local instance polynomialGrading (σ : Type*) (R : Type*) [CommRing R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

variable (n : ℕ) (R : Type u) [CommRing R]

def dehomogenize : MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin n) R :=
  eval₂Hom C (fun i => Fin.cases (motive := fun _ => MvPolynomial (Fin n) R) 1 X i)

theorem X_mem_homogeneousSubmodule (i : Fin (n + 1)) :
    (X i : MvPolynomial (Fin (n + 1)) R) ∈ homogeneousSubmodule (Fin (n + 1)) R 1 :=
  (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X R _)

theorem X_mem_homogeneousSubmodule_smul (i : Fin (n + 1)) :
    (X i : MvPolynomial (Fin (n + 1)) R) ∈ homogeneousSubmodule (Fin (n + 1)) R (1 • 1) := by
  simpa using X_mem_homogeneousSubmodule n R i

theorem C_mem_homogeneousSubmodule_smul (r : R) :
    (C r : MvPolynomial (Fin (n + 1)) R) ∈ homogeneousSubmodule (Fin (n + 1)) R (0 • 1) := by
  simp

theorem isUnit_dehomogenize_X_zero : IsUnit (dehomogenize n R (X (0 : Fin (n + 1)))) := by
  simp [dehomogenize]

def awayChartHom :
    Away (homogeneousSubmodule (Fin (n + 1)) R) (X 0) →+* MvPolynomial (Fin n) R :=
  (Localization.awayLift (dehomogenize n R) (X 0) (isUnit_dehomogenize_X_zero n R)).comp
    (algebraMap _ _)

def awayChartInv : MvPolynomial (Fin n) R →+*
    Away (homogeneousSubmodule (Fin (n + 1)) R) (X 0) :=
  eval₂Hom ((fromZeroRingHom _ _).comp (algebraMap R _))
    (fun i => Away.mk _ (X_mem_homogeneousSubmodule n R 0) 1 (X i.succ)
      (X_mem_homogeneousSubmodule_smul n R i.succ))

theorem awayChartHom_mk (j : ℕ) (a : MvPolynomial (Fin (n + 1)) R)
    (ha : a ∈ homogeneousSubmodule (Fin (n + 1)) R (j • 1)) :
    awayChartHom n R (Away.mk _ (X_mem_homogeneousSubmodule n R 0) j a ha) =
      dehomogenize n R a := by
  have h1 : dehomogenize n R (X 0) * 1 = 1 := by simp [dehomogenize]
  rw [awayChartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.awayLift_mk (dehomogenize n R) _ a 1 h1 j]
  simp

theorem awayChartInv_C (r : R) : awayChartInv n R (C r) =
    Away.mk _ (X_mem_homogeneousSubmodule n R 0) 0 (C r) (C_mem_homogeneousSubmodule_smul n R r) :=
  by
  apply HomogeneousLocalization.val_injective
  rw [awayChartInv, eval₂Hom_C, Away.val_mk]
  change (HomogeneousLocalization.mk _).val = _
  rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk_iff]
  apply Localization.r_of_eq
  simp [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]

theorem awayChartHom_comp_awayChartInv :
    (awayChartHom n R).comp (awayChartInv n R) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [awayChartInv_C, awayChartHom_mk, dehomogenize]
  · simp [awayChartInv, awayChartHom_mk, dehomogenize]

theorem adjoin_range_X_homogeneousSubmodule_zero :
    Algebra.adjoin ↥(homogeneousSubmodule (Fin (n + 1)) R 0)
      (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)) = ⊤ := by
  have key : ∀ p : MvPolynomial (Fin (n + 1)) R,
      p ∈ Algebra.adjoin ↥(homogeneousSubmodule (Fin (n + 1)) R 0)
        (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
        exact Subalgebra.algebraMap_mem _
          (⟨C r, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_C (Fin (n + 1)) r)⟩ :
            ↥(homogeneousSubmodule (Fin (n + 1)) R 0))
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  exact eq_top_iff.2 fun p _ => key p

theorem awayChartInv_prod_X (a : ℕ) (ai : Fin (n + 1) → ℕ) (hai : ∑ i, ai i • 1 = a • 1)
    (h : (∏ i, (X i : MvPolynomial (Fin (n + 1)) R) ^ ai i) ∈
      homogeneousSubmodule (Fin (n + 1)) R (a • 1)) :
    awayChartInv n R (∏ j : Fin n, (X j : MvPolynomial (Fin n) R) ^ ai j.succ) =
      Away.mk _ (X_mem_homogeneousSubmodule n R 0) a (∏ i, X i ^ ai i) h := by
  have hsum : ai 0 + ∑ j : Fin n, ai j.succ = a := by
    simpa [Fin.sum_univ_succ] using hai
  apply HomogeneousLocalization.val_injective
  rw [map_prod]
  simp only [map_pow, awayChartInv, eval₂Hom_X']
  rw [← HomogeneousLocalization.algebraMap_apply, map_prod]
  simp only [map_pow, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_pow, Localization.mk_prod]
  rw [Localization.mk_eq_mk_iff]
  apply Localization.r_of_eq
  simp only [SubmonoidClass.coe_pow, pow_one, Finset.prod_pow_eq_pow_sum, Fin.prod_univ_succ]
  rw [← hsum]
  ring

theorem awayChartInv_algebraMap_mem_range
    (b : ↥(homogeneousSubmodule (Fin (n + 1)) R 0)) :
    algebraMap _ (Away (homogeneousSubmodule (Fin (n + 1)) R) (X 0)) b ∈
      Set.range (awayChartInv n R) := by
  refine ⟨C ((gradeZeroEquiv (Fin (n + 1)) R).symm b), ?_⟩
  rw [awayChartInv, eval₂Hom_C, HomogeneousLocalization.algebraMap_eq]
  change (fromZeroRingHom _ _) ((algebraMap R _) _) = (fromZeroRingHom _ _) b
  congr 1
  exact (gradeZeroEquiv (Fin (n + 1)) R).apply_symm_apply b

def awayChartInvRange : Subalgebra ↥(homogeneousSubmodule (Fin (n + 1)) R 0)
    (Away (homogeneousSubmodule (Fin (n + 1)) R) (X 0)) :=
  { (awayChartInv n R).range.toSubsemiring with
    algebraMap_mem' := awayChartInv_algebraMap_mem_range n R }

theorem awayChartInv_surjective : Function.Surjective (awayChartInv n R) := by
  intro x
  have h := HomogeneousLocalization.Away.adjoin_mk_prod_pow_eq_top
    (X_mem_homogeneousSubmodule n R 0) (Fin (n + 1))
    (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)
    (adjoin_range_X_homogeneousSubmodule_zero n R) (fun _ => 1)
    (X_mem_homogeneousSubmodule n R)
  have hx : x ∈ awayChartInvRange n R := by
    refine Algebra.adjoin_le ?_ (h.symm.le Algebra.mem_top)
    rintro y ⟨a, ai, hai, -, rfl⟩
    exact ⟨_, awayChartInv_prod_X n R a ai hai _⟩
  exact hx

def awayChartEquiv : MvPolynomial (Fin n) R ≃+*
    Away (homogeneousSubmodule (Fin (n + 1)) R) (X 0) :=
  RingEquiv.ofBijective (awayChartInv n R)
    ⟨Function.LeftInverse.injective (g := awayChartHom n R) fun p => by
      rw [← RingHom.comp_apply, awayChartHom_comp_awayChartInv, RingHom.id_apply],
      awayChartInv_surjective n R⟩

def awayChartEquivZ (n : ℕ) : MvPolynomial (ULift.{u} (Fin n)) (ULift.{u} ℤ) ≃+*
    Away (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) (X 0) :=
  ((MvPolynomial.renameEquiv (ULift.{u} ℤ) (Equiv.ulift (α := Fin n))).toRingEquiv).trans
    (awayChartEquiv n (ULift.{u} ℤ))

def affineChartZ (n : ℕ) : Spec (CommRingCat.of
    (MvPolynomial (ULift.{u} (Fin n)) (ULift.{u} ℤ))) ⟶ PsiFibreProjectiveSpaceZ.{u} n :=
  Spec.map (awayChartEquivZ.{u} n).symm.toCommRingCatIso.hom ≫
    Proj.awayι _ (X 0) (X_mem_homogeneousSubmodule n (ULift.{u} ℤ) 0) Nat.one_pos

instance isOpenImmersion_affineChartZ : IsOpenImmersion (affineChartZ.{u} n) := by
  have hf : IsOpenImmersion
      (Spec.map (RingEquiv.toCommRingCatIso (R := Away (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) (X 0)) (S := MvPolynomial (ULift.{u} (Fin n)) (ULift.{u} ℤ)) (awayChartEquivZ.{u} n).symm).hom) := inferInstance
  have hg : IsOpenImmersion (Proj.awayι (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
      (X 0) (X_mem_homogeneousSubmodule n (ULift.{u} ℤ) 0) Nat.one_pos) := inferInstance
  exact MorphismProperty.comp_mem _ _ _ hf hg

variable (S : Scheme.{u})

def affineChart : AffineSpace (ULift.{u} (Fin n)) S ⟶ PsiFibreProjectiveSpace n S :=
  pullback.lift (AffineSpace (ULift.{u} (Fin n)) S ↘ S)
    (AffineSpace.toSpecMvPoly (ULift.{u} (Fin n)) S ≫ affineChartZ.{u} n)
    (terminal.hom_ext _ _)

theorem affineChart_over : affineChart n S ≫ (PsiFibreProjectiveSpace n S ↘ S) =
    AffineSpace (ULift.{u} (Fin n)) S ↘ S :=
  pullback.lift_fst _ _ _

theorem toSpecMvPoly_affineChartZ :
    AffineSpace.toSpecMvPoly (ULift.{u} (Fin n)) S ≫ affineChartZ.{u} n =
      affineChart n S ≫ toProjectiveSpaceZ n S :=
  (pullback.lift_snd _ _ _).symm

theorem isPullback_affineChart :
    IsPullback (AffineSpace.toSpecMvPoly (ULift.{u} (Fin n)) S) (affineChart n S)
      (affineChartZ.{u} n) (toProjectiveSpaceZ n S) := by
  have t : IsPullback (toProjectiveSpaceZ n S) (PsiFibreProjectiveSpace n S ↘ S)
      (terminal.from (PsiFibreProjectiveSpaceZ.{u} n)) (terminal.from S) :=
    (IsPullback.of_hasPullback _ _).flip
  refine IsPullback.of_bot ?_ (toSpecMvPoly_affineChartZ n S) t
  rw [affineChart_over, terminal.comp_from]
  exact (IsPullback.of_hasPullback _ _).flip

instance isOpenImmersion_affineChart : IsOpenImmersion (affineChart n S) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion)
    (isPullback_affineChart n S) inferInstance

end PsiFibreProjectiveSpace
end AlgebraicGeometry
end
end
