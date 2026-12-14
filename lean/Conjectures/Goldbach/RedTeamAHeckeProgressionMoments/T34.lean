import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Group.Commute.Units
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T33

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.KummerCharacter
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
  (φ : Isogeny W₁ W₂) (n : ℕ) [NeZero n]
noncomputable local instance instIsintegrallyclosedin_functionfieldAt857L5 {K0 : Type*} [Field K0] (C0 : WeierstrassCurve.Affine K0) [C0.IsElliptic] :
    IsIntegrallyClosedIn K0 C0.FunctionField :=
  WeierstrassCurve.Affine.isIntegrallyClosedIn_functionField C0
private noncomputable def kerTranslationHom :
    Multiplicative φ.ker →* (W₁.FunctionField ≃ₐ[F] W₁.FunctionField) :=
  (translationHom W₁).comp (AddMonoidHom.toMultiplicative φ.ker.subtype)
@[simp]
private theorem kerTranslationHom_apply (S : Multiplicative φ.ker) :
    kerTranslationHom φ S = translation W₁ (Multiplicative.toAdd S : φ.ker) := by
  simp [kerTranslationHom]
noncomputable def kummerCharacter (g : W₁.FunctionFieldˣ)
    (hg : (g : W₁.FunctionField) ^ n ∈ φ.fieldPullback.fieldRange) :
    Multiplicative φ.ker →* rootsOfUnity n F :=
  (kerTranslationHom φ).kummerCharacter n g fun S ↦ by
    rw [kerTranslationHom_apply]
    exact mem_ker_iff.mp (Multiplicative.toAdd S).2 _ hg
variable {φ n}
@[simp]
theorem algebraMap_kummerCharacter {g : W₁.FunctionFieldˣ}
    (hg : (g : W₁.FunctionField) ^ n ∈ φ.fieldPullback.fieldRange) (S : Multiplicative φ.ker) :
    algebraMap F W₁.FunctionField (φ.kummerCharacter n g hg S : Fˣ) =
      translation W₁ (Multiplicative.toAdd S : φ.ker) g / g := by
  rw [kummerCharacter, MonoidHom.algebraMap_kummerCharacter, kerTranslationHom_apply]
theorem kummerCharacter_mul {g h : W₁.FunctionFieldˣ}
    (hg : (g : W₁.FunctionField) ^ n ∈ φ.fieldPullback.fieldRange)
    (hh : (h : W₁.FunctionField) ^ n ∈ φ.fieldPullback.fieldRange) :
    φ.kummerCharacter n (g * h) (by rw [Units.val_mul, mul_pow]; exact mul_mem hg hh) =
      φ.kummerCharacter n g hg * φ.kummerCharacter n h hh :=
  MonoidHom.kummerCharacter_mul _ _
theorem kummerCharacter_eq_one_iff {g : W₁.FunctionFieldˣ}
    (hg : (g : W₁.FunctionField) ^ n ∈ φ.fieldPullback.fieldRange) :
    φ.kummerCharacter n g hg = 1 ↔ (g : W₁.FunctionField) ∈ translationFixedField W₁ φ.ker := by
  rw [kummerCharacter, MonoidHom.kummerCharacter_eq_one_iff, mem_translationFixedField_iff]
  simp only [kerTranslationHom_apply]
  exact ⟨fun h S hS ↦ h (Multiplicative.ofAdd ⟨S, hS⟩), fun h S ↦ h _ (Multiplicative.toAdd S).2⟩
theorem kummerCharacter_eq_one_of_mem_fieldRange {g : W₁.FunctionFieldˣ}
    (hmem : (g : W₁.FunctionField) ∈ φ.fieldPullback.fieldRange) :
    φ.kummerCharacter n g (pow_mem hmem n) = 1 :=
  (kummerCharacter_eq_one_iff _).mpr
    ((mem_translationFixedField_iff _ _).mpr fun _ hS ↦ mem_ker_iff.mp hS _ hmem)
omit [DecidableEq F] [NeZero n] in
theorem pow_mem_fieldRange_of_principal_eq {g g' : W₁.FunctionFieldˣ}
    (hg : (g : W₁.FunctionField) ^ n ∈ φ.fieldPullback.fieldRange)
    (h : Divisor.principal W₁.isFunctionField g = Divisor.principal W₁.isFunctionField g') :
    (g' : W₁.FunctionField) ^ n ∈ φ.fieldPullback.fieldRange := by
  obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq _
    (isIntegrallyClosedIn_functionField W₁) h.symm
  rw [hc, mul_pow, ← map_pow]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) hg
theorem kummerCharacter_eq_of_principal_eq {g g' : W₁.FunctionFieldˣ}
    (hg : (g : W₁.FunctionField) ^ n ∈ φ.fieldPullback.fieldRange)
    (h : Divisor.principal W₁.isFunctionField g = Divisor.principal W₁.isFunctionField g') :
    φ.kummerCharacter n g hg =
      φ.kummerCharacter n g' (pow_mem_fieldRange_of_principal_eq hg h) := by
  obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq _
    (isIntegrallyClosedIn_functionField W₁) h
  obtain rfl : g = Units.map (algebraMap F W₁.FunctionField : F →* W₁.FunctionField) c * g' :=
    Units.ext (by simpa using hc)
  exact MonoidHom.kummerCharacter_algebraMap_mul c _
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Class
section
section
namespace WeierstrassCurve.Affine
open TauCeti AlgebraicGeometry IsDedekindDomain Polynomial
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
  [IsDedekindDomain W.CoordinateRing]
theorem setOf_exists_notMem_integers_eq_singleton_infinity :
    {Q : Place F W.FunctionField | ∃ r : W.CoordinateRing,
        algebraMap W.CoordinateRing W.FunctionField r ∉ Q.integers} = {Place.infinity W} :=
  Set.ext fun _ ↦ by simp
@[simp]
theorem classGroupMk_pointPlace {x y : F} (h : W.Nonsingular x y) :
    (CoordinateRing.pointPlace h.left).classGroupMk =
      ClassGroup.mk W.FunctionField (CoordinateRing.XYIdeal' h) := by
  rw [IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk W.FunctionField]
  congr 1
  exact Units.ext (by rw [Units.val_mk0, CoordinateRing.XYIdeal'_eq,
    CoordinateRing.pointPlace_asIdeal])
theorem degreeClass_divisorClass_pointPlace_sub_infinity {x y : F} (h : W.Equation x y) :
    Divisor.degreeClass W.isFunctionField
        ((Place.orderSystem W.isFunctionField).divisorClass
          (WeilDivisor.ofPoint (Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h)) -
            WeilDivisor.ofPoint (Place.infinity W))) = 0 := by
  simp [Place.degree_ofPrime, CoordinateRing.pointPlace.finrank_residueField_eq_one]
variable [DecidableEq F]
noncomputable def pointEquivDegreeZeroDivisorClass :
    W.Point ≃+ (Divisor.degreeClass W.isFunctionField).ker :=
  (Point.toClassEquiv (W := W)).trans
    (Divisor.degreeZeroClassGroupEquiv W.CoordinateRing W.isFunctionField
      W.setOf_exists_notMem_integers_eq_singleton_infinity (Place.degree_infinity (W := W))).symm
@[simp]
theorem val_pointEquivDegreeZeroDivisorClass_some {x y : F} (h : W.Nonsingular x y) :
    (W.pointEquivDegreeZeroDivisorClass (Point.some x y h) :
        (Place.orderSystem W.isFunctionField).ClassGroup) =
      (Place.orderSystem W.isFunctionField).divisorClass
        (WeilDivisor.ofPoint (Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h.left)) -
          WeilDivisor.ofPoint (Place.infinity W)) := by
  have hsingle := W.setOf_exists_notMem_integers_eq_singleton_infinity
  have hinf : ∃ r : W.CoordinateRing,
      algebraMap W.CoordinateRing W.FunctionField r ∉ (Place.infinity W).integers := by
    rw [Set.ext_iff] at hsingle
    exact (hsingle (Place.infinity W)).mpr rfl
  refine sub_eq_zero.mp (Divisor.eq_zero_of_classGroupHom_eq_zero_of_degreeClass_eq_zero
    W.CoordinateRing W.isFunctionField hsingle (Place.degree_infinity (W := W)) ?_ ?_)
  · rw [map_sub, W.degreeClass_divisorClass_pointPlace_sub_infinity h.left, sub_zero]
    exact AddMonoidHom.mem_ker.mp (W.pointEquivDegreeZeroDivisorClass (Point.some x y h)).2
  · rw [map_sub, sub_eq_zero, ← Divisor.degreeZeroClassGroupEquiv_apply W.CoordinateRing
      W.isFunctionField hsingle (Place.degree_infinity (W := W))]
    simp only [pointEquivDegreeZeroDivisorClass, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
      Point.toClassEquiv_apply, map_sub, Divisor.classGroupHom_divisorClass_ofPoint_ofPrime,
      Divisor.classGroupHom_divisorClass_ofPoint_of_exists_notMem_integers _ hinf, sub_zero]
    exact (W.classGroupMk_pointPlace h).symm
end WeierstrassCurve.Affine
namespace WeierstrassCurve.Affine
open TauCeti AlgebraicGeometry
variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
theorem val_pointEquivDegreeZeroDivisorClass (R : W.Point) :
    (W.pointEquivDegreeZeroDivisorClass R : (Place.orderSystem W.isFunctionField).ClassGroup) =
      (Place.orderSystem W.isFunctionField).divisorClass
        (WeilDivisor.pointDifference (W.pointEquivDegreeOnePlace R).1 (Place.infinity W)) := by
  cases R with
  | zero =>
    rw [coe_pointEquivDegreeOnePlace_zero, WeilDivisor.pointDifference_self, map_zero,
      ← Point.zero_def, map_zero, ZeroMemClass.coe_zero]
  | some x y hxy =>
    rw [coe_pointEquivDegreeOnePlace_some, val_pointEquivDegreeZeroDivisorClass_some,
      WeilDivisor.pointDifference]
theorem val_pointEquivDegreeZeroDivisorClass_sub (R S : W.Point) :
    (W.pointEquivDegreeZeroDivisorClass (R - S) :
        (Place.orderSystem W.isFunctionField).ClassGroup) =
      (Place.orderSystem W.isFunctionField).divisorClass
        (WeilDivisor.pointDifference (W.pointEquivDegreeOnePlace R).1
          (W.pointEquivDegreeOnePlace S).1) := by
  rw [map_sub, AddSubgroup.coe_sub, val_pointEquivDegreeZeroDivisorClass,
    val_pointEquivDegreeZeroDivisorClass, ← map_sub, sub_eq_add_neg,
    ← WeilDivisor.pointDifference_swap, WeilDivisor.pointDifference_add_pointDifference_cancel]
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Sum
section
section
namespace WeierstrassCurve.Affine
open TauCeti AlgebraicGeometry IsDedekindDomain
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
section Dedekind
variable [IsDedekindDomain W.CoordinateRing] [DecidableEq F]
noncomputable def divisorSum :
    (Divisor.degree (k := F) (F := W.FunctionField)).ker →+ W.Point :=
  (W.pointEquivDegreeZeroDivisorClass.symm.toAddMonoidHom).comp
    (Divisor.degreeZeroClassHom W.isFunctionField)
theorem divisorSum_apply (D : (Divisor.degree (k := F) (F := W.FunctionField)).ker) :
    W.divisorSum D =
      W.pointEquivDegreeZeroDivisorClass.symm (Divisor.degreeZeroClassHom W.isFunctionField D) :=
  (rfl)
@[simp]
theorem divisorSum_pointPlace_sub_infinity {x y : F} (h : W.Nonsingular x y) :
    W.divisorSum ⟨WeilDivisor.ofPoint
          (Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h.left)) -
        WeilDivisor.ofPoint (Place.infinity W), by
      simpa only [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] using
        W.degreeClass_divisorClass_pointPlace_sub_infinity h.left⟩ = Point.some x y h := by
  rw [divisorSum_apply, AddEquiv.symm_apply_eq]
  exact Subtype.ext (by
    rw [Divisor.coe_degreeZeroClassHom_apply]
    exact (W.val_pointEquivDegreeZeroDivisorClass_some h).symm)
@[simp]
theorem divisorSum_eq_zero_iff {D : (Divisor.degree (k := F) (F := W.FunctionField)).ker} :
    W.divisorSum D = 0 ↔ ∃ z : W.FunctionFieldˣ,
      Divisor.principal W.isFunctionField z = (D : Divisor F W.FunctionField) := by
  rw [divisorSum_apply, AddEquiv.map_eq_zero_iff]
  exact Divisor.degreeZeroClassHom_eq_zero_iff W.isFunctionField
end Dedekind
section Dictionary
variable [W.IsElliptic]
theorem ofPoint_sub_ofPoint_mem_ker_degree (P Q : W.Point) :
    WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace P).1 -
        WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace Q).1 ∈
      (Divisor.degree (k := F) (F := W.FunctionField)).ker := by
  rw [AddMonoidHom.mem_ker, map_sub, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
    (W.pointEquivDegreeOnePlace P).2, (W.pointEquivDegreeOnePlace Q).2, sub_self]
variable [DecidableEq F]
@[simp]
theorem divisorSum_ofPoint_sub_ofPoint (P Q : W.Point) :
    W.divisorSum ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree P Q⟩ = P - Q := by
  have hO (R : W.Point) : W.divisorSum ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree R 0⟩ = R := by
    rcases R with _ | ⟨x, y, h⟩
    · exact (congrArg _ (Subtype.ext (sub_self _))).trans (map_zero _)
    · convert W.divisorSum_pointPlace_sub_infinity h using 3
      rw [coe_pointEquivDegreeOnePlace_some, Point.zero_def, coe_pointEquivDegreeOnePlace_zero]
  have hsplit : (⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree P Q⟩ :
      (Divisor.degree (k := F) (F := W.FunctionField)).ker) =
      ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree P 0⟩ -
        ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree Q 0⟩ :=
    Subtype.ext (sub_sub_sub_cancel_right _ _ _).symm
  rw [hsplit, map_sub, hO, hO]
theorem exists_principal_eq_ofPoint_add_sub (P Q : W.Point) :
    ∃ z : W.FunctionFieldˣ, Divisor.principal W.isFunctionField z =
      WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace (P + Q)).1 -
        WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace P).1 -
        (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace Q).1 -
          WeilDivisor.ofPoint (Place.infinity W)) := by
  rw [← coe_pointEquivDegreeOnePlace_zero]
  exact W.divisorSum_eq_zero_iff (D := ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree (P + Q) P⟩ -
    ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree Q .zero⟩) |>.1
    (by rw [map_sub, divisorSum_ofPoint_sub_ofPoint, divisorSum_ofPoint_sub_ofPoint,
      ← Point.zero_def, sub_zero, add_sub_cancel_left, sub_self])
end Dictionary
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.DivisorPullback
section
section
namespace TauCeti.Isogeny
open AlgebraicGeometry
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} (φ : Isogeny W₁ W₂)
  [Algebra W₂.FunctionField W₁.FunctionField]
  (h : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z)
noncomputable def divisorPullback :
    Divisor F W₂.FunctionField →+ Divisor F W₁.FunctionField :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := φ.finiteDimensional_functionField h
  Divisor.conorm F W₁.FunctionField
section Coefficients
@[simp]
theorem coeff_divisorPullback (D : Divisor F W₂.FunctionField)
    (P' : Place F W₁.FunctionField) :
    haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
    haveI := φ.finiteDimensional_functionField h
    (φ.divisorPullback h D).coeff P' =
      Place.ramificationIdx W₂.FunctionField P' *
        D.coeff (P'.restrict F W₂.FunctionField) :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := φ.finiteDimensional_functionField h
  Divisor.coeff_conorm ..
theorem mem_support_divisorPullback_iff {D : Divisor F W₂.FunctionField}
    {P' : Place F W₁.FunctionField} :
    haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
    haveI := φ.finiteDimensional_functionField h
    P' ∈ (φ.divisorPullback h D).support ↔ P'.restrict F W₂.FunctionField ∈ D.support :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := φ.finiteDimensional_functionField h
  Divisor.mem_support_conorm_iff ..
theorem divisorPullback_ofPoint (P : Place F W₂.FunctionField) :
    haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
    haveI := φ.finiteDimensional_functionField h
    φ.divisorPullback h (WeilDivisor.ofPoint P) =
      WeilDivisor.ofFinsetWithMultiplicity
        (Place.finite_setOf_restrict_eq (k' := F) (F' := W₁.FunctionField) F
          W₂.FunctionField P).toFinset
        (Place.ramificationIdx W₂.FunctionField) :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := φ.finiteDimensional_functionField h
  Divisor.conorm_ofPoint ..
end Coefficients
theorem divisorPullback_mono : Monotone (φ.divisorPullback h) :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := φ.finiteDimensional_functionField h
  Divisor.conorm_mono ..
theorem isEffective_divisorPullback {D : Divisor F W₂.FunctionField} (hD : D.IsEffective) :
    (φ.divisorPullback h D).IsEffective :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := φ.finiteDimensional_functionField h
  Divisor.isEffective_conorm F W₁.FunctionField hD
theorem divisorPullback_injective : Function.Injective (φ.divisorPullback h) :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := φ.finiteDimensional_functionField h
  Divisor.conorm_injective F W₁.FunctionField W₁.isFunctionField
theorem divisorPullback_principal (z : W₂.FunctionFieldˣ) :
    φ.divisorPullback h (Divisor.principal W₂.isFunctionField z) =
      Divisor.principal W₁.isFunctionField
        (Units.map (algebraMap W₂.FunctionField W₁.FunctionField : _ →* _) z) :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := φ.finiteDimensional_functionField h
  Divisor.conorm_principal F W₁.FunctionField W₂.isFunctionField W₁.isFunctionField z
theorem linearlyEquivalent_divisorPullback {A B : Divisor F W₂.FunctionField}
    (hAB : (Place.orderSystem W₂.isFunctionField).LinearlyEquivalent A B) :
    (Place.orderSystem W₁.isFunctionField).LinearlyEquivalent
      (φ.divisorPullback h A) (φ.divisorPullback h B) :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := φ.finiteDimensional_functionField h
  Divisor.linearlyEquivalent_conorm F W₁.FunctionField W₂.isFunctionField W₁.isFunctionField hAB
section Comp
variable {W₃ : WeierstrassCurve.Affine F} (ψ : Isogeny W₂ W₃)
  [Algebra W₃.FunctionField W₂.FunctionField] [Algebra W₃.FunctionField W₁.FunctionField]
  (hψ : ∀ z, algebraMap W₃.FunctionField W₂.FunctionField z = ψ.fieldPullback z)
  (hc : ∀ z, algebraMap W₃.FunctionField W₁.FunctionField z = (ψ.comp φ).fieldPullback z)
include h hψ hc in
private theorem isScalarTower_of_comp :
    IsScalarTower W₃.FunctionField W₂.FunctionField W₁.FunctionField :=
  IsScalarTower.of_algebraMap_eq fun z ↦ by
    simp [hc, hψ, h, comp_fieldPullback]
@[simp]
theorem divisorPullback_comp (D : Divisor F W₃.FunctionField) :
    φ.divisorPullback h (ψ.divisorPullback hψ D) = (ψ.comp φ).divisorPullback hc D :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback ψ hψ
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback (ψ.comp φ) hc
  haveI := isScalarTower_of_comp φ h ψ hψ hc
  haveI := φ.finiteDimensional_functionField h
  haveI := ψ.finiteDimensional_functionField hψ
  Divisor.conorm_conorm (k₀ := F) (F₀ := W₃.FunctionField) (k₁ := F) (F₁ := W₂.FunctionField)
    (k₂ := F) (F₂ := W₁.FunctionField) D
end Comp
section Id
@[simp]
theorem divisorPullback_id {W : WeierstrassCurve.Affine F}
    [Algebra W.FunctionField W.FunctionField]
    (hid : ∀ z, algebraMap W.FunctionField W.FunctionField z = (Isogeny.id W).fieldPullback z)
    (D : Divisor F W.FunctionField) :
    (Isogeny.id W).divisorPullback hid D = D := by
  have hc : ∀ z, algebraMap W.FunctionField W.FunctionField z =
      ((Isogeny.id W).comp (Isogeny.id W)).fieldPullback z := by
    simpa only [Isogeny.id_comp] using hid
  refine divisorPullback_injective (Isogeny.id W) hid ?_
  rw [divisorPullback_comp (Isogeny.id W) hid (Isogeny.id W) hid hc D]
  simp only [Isogeny.id_comp]
end Id
noncomputable def divisorPullbackClassGroup :
    (Place.orderSystem W₂.isFunctionField).ClassGroup →+
      (Place.orderSystem W₁.isFunctionField).ClassGroup :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := φ.finiteDimensional_functionField h
  Divisor.conormClassGroup F W₁.FunctionField W₂.isFunctionField W₁.isFunctionField
@[simp]
theorem divisorPullbackClassGroup_divisorClass (D : Divisor F W₂.FunctionField) :
    φ.divisorPullbackClassGroup h ((Place.orderSystem W₂.isFunctionField).divisorClass D) =
      (Place.orderSystem W₁.isFunctionField).divisorClass (φ.divisorPullback h D) :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := φ.finiteDimensional_functionField h
  Divisor.conormClassGroup_divisorClass F W₁.FunctionField W₂.isFunctionField
    W₁.isFunctionField D
@[simp]
theorem divisorPullbackClassGroup_id {W : WeierstrassCurve.Affine F}
    [Algebra W.FunctionField W.FunctionField]
    (hid : ∀ z, algebraMap W.FunctionField W.FunctionField z = (Isogeny.id W).fieldPullback z) :
    (Isogeny.id W).divisorPullbackClassGroup hid = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨D, rfl⟩ := (Place.orderSystem W.isFunctionField).divisorClass_surjective c
  rw [divisorPullbackClassGroup_divisorClass, divisorPullback_id, AddMonoidHom.id_apply]
@[simp]
theorem divisorPullbackClassGroup_comp {W₃ : WeierstrassCurve.Affine F} (ψ : Isogeny W₂ W₃)
    [Algebra W₃.FunctionField W₂.FunctionField] [Algebra W₃.FunctionField W₁.FunctionField]
    (hψ : ∀ z, algebraMap W₃.FunctionField W₂.FunctionField z = ψ.fieldPullback z)
    (hc : ∀ z, algebraMap W₃.FunctionField W₁.FunctionField z = (ψ.comp φ).fieldPullback z) :
    (φ.divisorPullbackClassGroup h).comp (ψ.divisorPullbackClassGroup hψ) =
      (ψ.comp φ).divisorPullbackClassGroup hc := by
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨D, rfl⟩ := (Place.orderSystem W₃.isFunctionField).divisorClass_surjective c
  rw [AddMonoidHom.comp_apply, divisorPullbackClassGroup_divisorClass,
    divisorPullbackClassGroup_divisorClass, divisorPullbackClassGroup_divisorClass,
    divisorPullback_comp]
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Descent
section
section
open Polynomial
namespace WeierstrassCurve
open WeierstrassCurve
variable {F : Type*} [Field F] [DecidableEq F] (E : WeierstrassCurve F)
open Jacobian in
theorem smulEval_equiv_of_zsmul {x y : F} (hns : E.toAffine.Nonsingular x y)
    {x' y' : F} (hns' : E.toAffine.Nonsingular x' y') {n : ℤ}
    (hnP : n • (Affine.Point.some _ _ hns) = Affine.Point.some _ _ hns') :
    smulEval E x y n ≈ ![x', y', 1] := by
  have hJac : n • Jacobian.Point.fromAffine (Affine.Point.some _ _ hns) =
      Jacobian.Point.fromAffine (Affine.Point.some _ _ hns') := by
    have h := congrArg (Jacobian.Point.toAffineAddEquiv E).symm hnP
    rw [map_zsmul] at h
    simpa using h
  rw [Jacobian.Point.ext_iff, zsmul_point_eq_smulEval E hns n] at hJac
  exact Quotient.exact hJac
theorem mul_eval_ΨSq_eq_eval_Φ_of_zsmul {x y : F} (hns : E.toAffine.Nonsingular x y)
    {x' y' : F} (hns' : E.toAffine.Nonsingular x' y') {n : ℤ}
    (hnP : n • (Affine.Point.some _ _ hns) = Affine.Point.some _ _ hns') :
    x' * (E.ΨSq n).eval x = (E.Φ n).eval x := by
  have hequiv := smulEval_equiv_of_zsmul E hns hns' hnP
  have hX := Jacobian.X_eq_of_equiv hequiv
  simp only [smulEval, Function.comp, Matrix.cons_val_two] at hX
  norm_num at hX
  rw [evalEval_φ_eq_eval_Φ E hns.left n] at hX
  have hΨSq := evalEval_Ψ_sq_eq_eval_ΨSq E hns.left n
  rw [← evalEval_ψ_eq_evalEval_Ψ E hns.left n] at hΨSq
  rw [hΨSq] at hX
  exact hX.symm
theorem mul_evalEval_ψ_cube_eq_evalEval_ω_of_zsmul {x y : F} (hns : E.toAffine.Nonsingular x y)
    {x' y' : F} (hns' : E.toAffine.Nonsingular x' y') {n : ℤ}
    (hnP : n • (Affine.Point.some _ _ hns) = Affine.Point.some _ _ hns') :
    y' * ((E.ψ n).evalEval x y) ^ 3 = (E.ω n).evalEval x y := by
  have hequiv := smulEval_equiv_of_zsmul E hns hns' hnP
  have hY := Jacobian.Y_eq_of_equiv hequiv
  simp only [smulEval, Function.comp, Matrix.cons_val_two] at hY
  norm_num at hY
  exact hY.symm
variable {R : Type*} [CommRing R]
variable {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsIntegrallyClosedIn R K]
variable (W : WeierstrassCurve R)
theorem isInteger_of_zsmul_isInteger {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y) {n : ℤ}
    {x' y' : K} (hns' : (W.baseChange K).toAffine.Nonsingular x' y')
    (hnP : n • (Affine.Point.some _ _ hns) = Affine.Point.some _ _ hns')
    (hx' : IsLocalization.IsInteger R x') :
    IsLocalization.IsInteger R x ∧ IsLocalization.IsInteger R y := by
  have hid := mul_eval_ΨSq_eq_eval_Φ_of_zsmul (W.baseChange K) hns hns' hnP
  have hx := isInteger_of_mul_eval_ΨSq_eq_eval_Φ W n hx' hid
  exact ⟨hx, isInteger_y_of_equation_of_isInteger_x W hns.left hx⟩
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.PointPlace
section
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain
open scoped Polynomial.Bivariate WithZero
namespace TauCeti.Isogeny
variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
omit [DecidableEq F] [W.IsElliptic] in
private theorem sub_algebraMap_eq_div {a : W.toAffine.FunctionField} {p q : F[X][Y]}
    (hq : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (CoordinateRing.mk W.toAffine q) ≠ 0)
    (ha : a = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.mk W.toAffine p) /
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.mk W.toAffine q))
    (c : F) :
    a - algebraMap F W.toAffine.FunctionField c =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine (p - C (C c) * q)) /
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine q) := by
  rw [ha, div_sub' hq, ← algebraMap_mk_C_C, map_sub, map_mul, map_sub, map_mul, mul_comm]
private theorem valuation_pointPlace_mulByIntY_sub_lt_one {x y : F} (h : W.toAffine.Nonsingular x y)
    {n : ℤ} (hn : psiFunctionField W n ≠ 0) {x' y' : F} (h' : W.toAffine.Nonsingular x' y')
    (hnP : n • Affine.Point.some x y h = Affine.Point.some x' y' h') :
    (CoordinateRing.pointPlace h.left).valuation W.toAffine.FunctionField
        (mulByIntY W n - algebraMap F W.toAffine.FunctionField y') < 1 := by
  have hψ := evalEval_ψ_ne_zero_of_zsmul_ne_zero W h (hnP.trans_ne (Affine.Point.some_ne_zero h'))
  have hpsi3 : psiFunctionField W n ^ 3 =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.mk W.toAffine ((W.ψ n) ^ 3)) := by
    rw [map_pow, map_pow, ← psiFunctionField_def]
  rw [sub_algebraMap_eq_div W (p := W.ω n) (hpsi3 ▸ pow_ne_zero 3 hn)
    (by rw [mulByIntY_def, omegaFunctionField_def, hpsi3]) y']
  refine CoordinateRing.valuation_pointPlace_div_lt_one _ h.left
    (by rw [evalEval_pow]; exact pow_ne_zero 3 hψ) ?_
  rw [evalEval_sub, evalEval_mul, evalEval_pow, evalEval_C, eval_C,
    ← W.mul_evalEval_ψ_cube_eq_evalEval_ω_of_zsmul h h' hnP, sub_self]
private theorem valuation_pointPlace_mulByIntX_sub_lt_one {x y : F} (h : W.toAffine.Nonsingular x y)
    {n : ℤ} (hn : psiFunctionField W n ≠ 0) {x' y' : F} (h' : W.toAffine.Nonsingular x' y')
    (hnP : n • Affine.Point.some x y h = Affine.Point.some x' y' h') :
    (CoordinateRing.pointPlace h.left).valuation W.toAffine.FunctionField
        (mulByIntX W n - algebraMap F W.toAffine.FunctionField x') < 1 := by
  have hΨ := eval_ΨSq_ne_zero_of_zsmul_ne_zero W h (hnP.trans_ne (Affine.Point.some_ne_zero h'))
  rw [sub_algebraMap_eq_div W (p := C (W.Φ n)) (psiFunctionField_sq W n ▸ pow_ne_zero 2 hn)
    (by rw [mulByIntX_def, phiFunctionField_def, CoordinateRing.mk_φ, psiFunctionField_sq]) x']
  refine CoordinateRing.valuation_pointPlace_div_lt_one _ h.left (by rwa [evalEval_C]) ?_
  rw [evalEval_sub, evalEval_mul, evalEval_C, evalEval_C, evalEval_C, eval_C,
    ← mul_eval_ΨSq_eq_eval_Φ_of_zsmul W h h' hnP, sub_self]
private theorem comap_algebraMap_coordinateRing_le_one {x y : F}
    (h : W.toAffine.Nonsingular x y) {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) (hP : n • Affine.Point.some x y h ≠ 0)
    (r : W.toAffine.CoordinateRing) :
    (((CoordinateRing.pointPlace h.left).valuation W.toAffine.FunctionField).comap
        (mulByIntIsogeny W hn).fieldPullback.toRingHom)
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField r) ≤ 1 := by
  refine Valuation.algebraMap_coordinateRing_le_one _ ?_ r
  rw [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ← WeierstrassCurve.Affine.genericX_eq_algebraMap,
    fieldPullback_mulByIntIsogeny_genericX, mulByIntX_def, phiFunctionField_def,
    CoordinateRing.mk_φ, psiFunctionField_sq]
  exact CoordinateRing.valuation_pointPlace_div_le_one _ h.left
    (by rw [evalEval_C]; exact eval_ΨSq_ne_zero_of_zsmul_ne_zero W h hP)
theorem isEquiv_comap_pointPlace {x y : F} (h : W.toAffine.Nonsingular x y) {n : ℤ}
    {x' y' : F} (h' : W.toAffine.Nonsingular x' y')
    (hnP : n • Affine.Point.some x y h = Affine.Point.some x' y' h') :
    (((CoordinateRing.pointPlace h.left).valuation W.toAffine.FunctionField).comap
        (mulByIntIsogenyOfNeZero W
            (left_ne_zero_of_smul (hnP.trans_ne (Affine.Point.some_ne_zero h')))
          ).fieldPullback.toRingHom).IsEquiv
      ((CoordinateRing.pointPlace h'.left).valuation W.toAffine.FunctionField) := by
  have hP0 : n • Affine.Point.some x y h ≠ 0 := hnP.trans_ne (Affine.Point.some_ne_zero h')
  have hn : psiFunctionField W n ≠ 0 :=
    psiFunctionField_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero (left_ne_zero_of_smul hP0)
  let v := (CoordinateRing.pointPlace h.left).valuation W.toAffine.FunctionField
  set u := v.comap (mulByIntIsogeny W hn).fieldPullback.toRingHom with hudef
  set z := algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
    (CoordinateRing.XClass W.toAffine x') with hzdef
  have huz : u z = v (mulByIntX W n - algebraMap F W.toAffine.FunctionField x') := by
    rw [hzdef, hudef, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [algebraMap_XClass, map_sub, fieldPullback_mulByIntIsogeny_genericX,
      AlgHom.commutes]
  have hz1 : u z ≠ 1 := by
    rw [huz]; exact (valuation_pointPlace_mulByIntX_sub_lt_one W h hn h' hnP).ne
  have hz0 : u z ≠ 0 := by
    rw [huz]; exact (Valuation.ne_zero_iff v).mpr (mulByIntX_sub_algebraMap_ne_zero W hn x')
  have : u.IsNontrivial := ⟨z, hz0, hz1⟩
  obtain ⟨Q, hQu, hQmem⟩ := Valuation.exists_heightOneSpectrum_isEquiv_of_le_one
    W.toAffine.CoordinateRing u (comap_algebraMap_coordinateRing_le_one W h hn hP0)
  have hmemX : CoordinateRing.XClass W.toAffine x' ∈ Q.asIdeal := by
    rw [hQmem, ← hzdef, huz]
    exact valuation_pointPlace_mulByIntX_sub_lt_one W h hn h' hnP
  have hmemY : CoordinateRing.YClass W.toAffine (C y') ∈ Q.asIdeal := by
    have hY : (mulByIntIsogeny W hn).fieldPullback (algebraMap W.toAffine.CoordinateRing
        W.toAffine.FunctionField (CoordinateRing.YClass W.toAffine (C y'))) =
        mulByIntY W n - algebraMap F W.toAffine.FunctionField y' := by
      simp only [algebraMap_YClass, map_sub, fieldPullback_mulByIntIsogeny_genericY,
        AlgHom.commutes]
    rw [hQmem, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hY]
    exact valuation_pointPlace_mulByIntY_sub_lt_one W h hn h' hnP
  rw [← CoordinateRing.eq_pointPlace_of_mem_asIdeal h'.left hmemX hmemY]
  exact hQu.symm
theorem isEquiv_comap_pointPlace_infinityPlace_of_zsmul_eq_zero {x y : F}
    (h : W.toAffine.Nonsingular x y) {n : ℤ} (hn : psiFunctionField W n ≠ 0)
    (hnP : n • Affine.Point.some x y h = 0) :
    (((CoordinateRing.pointPlace h.left).valuation W.toAffine.FunctionField).comap
        (mulByIntIsogeny W hn).fieldPullback.toRingHom).IsEquiv (infinityPlace W.toAffine) := by
  refine isEquiv_infinityPlace_of_one_lt _ ?_
  have hΨ : (W.ΨSq n).eval x = 0 := (W.eval_ΨSq_eq_zero_iff_zsmul_eq_zero h n).mpr
    (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr hnP)
  have hΦ : (W.Φ n).eval x ≠ 0 := by
    simpa [hΨ] using aeval_ne_zero_of_isCoprime (W.isCoprime_Φ_ΨSq n W.isUnit_Δ.ne_zero) x
  rw [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ← WeierstrassCurve.Affine.genericX_eq_algebraMap,
    fieldPullback_mulByIntIsogeny_genericX, mulByIntX_def, phiFunctionField_def,
    CoordinateRing.mk_φ, psiFunctionField_sq]
  exact CoordinateRing.one_lt_valuation_pointPlace_div _ h.left (by rwa [evalEval_C])
    (by rwa [evalEval_C])
    fun h0 ↦ pow_ne_zero 2 hn (by rw [psiFunctionField_sq, h0, map_zero])
@[simp]
theorem isEquiv_comap_pointPlace_infinityPlace_iff {x y : F} (h : W.toAffine.Nonsingular x y)
    {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    (((CoordinateRing.pointPlace h.left).valuation W.toAffine.FunctionField).comap
        (mulByIntIsogeny W hn).fieldPullback).IsEquiv (infinityPlace W.toAffine) ↔
      n • Affine.Point.some x y h = 0 := by
  refine ⟨fun hinf ↦ ?_, isEquiv_comap_pointPlace_infinityPlace_of_zsmul_eq_zero W h hn⟩
  by_contra hP0
  obtain ⟨x', y', h', hnP⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
  exact Place.not_isEquiv_infinityPlace_valuation (CoordinateRing.pointPlace h'.left)
    ((isEquiv_comap_pointPlace W h h' hnP).symm.trans hinf).symm
@[simp]
theorem isEquiv_comap_pointPlace_iff {x y : F} (h : W.toAffine.Nonsingular x y) {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) {x' y' : F} (h' : W.toAffine.Nonsingular x' y') :
    (((CoordinateRing.pointPlace h.left).valuation W.toAffine.FunctionField).comap
        (mulByIntIsogeny W hn).fieldPullback).IsEquiv
      ((CoordinateRing.pointPlace h'.left).valuation W.toAffine.FunctionField) ↔
      n • Affine.Point.some x y h = Affine.Point.some x' y' h' := by
  refine ⟨fun hab ↦ ?_, isEquiv_comap_pointPlace W h h'⟩
  by_cases hP0 : n • Affine.Point.some x y h = 0
  · exact absurd ((isEquiv_comap_pointPlace_infinityPlace_of_zsmul_eq_zero W h hn hP0).symm.trans
      hab) (Place.not_isEquiv_infinityPlace_valuation (CoordinateRing.pointPlace h'.left))
  obtain ⟨x'', y'', h'', hnP⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
  have hb := isEquiv_comap_pointPlace W h h'' hnP
  have hpq : CoordinateRing.pointPlace h''.left = CoordinateRing.pointPlace h'.left :=
    HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (hb.symm.trans hab)
  obtain ⟨rfl, rfl⟩ := (CoordinateRing.pointPlace_eq_iff h''.left h'.left).mp hpq
  rw [hnP]
theorem isEquiv_comap_valuation_pointEquivDegreeOnePlace_iff {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) (R T : W.toAffine.Point) :
    (((pointEquivDegreeOnePlace W.toAffine R).1.valuation).comap
        (mulByIntIsogeny W hn).fieldPullback.toRingHom).IsEquiv
      (pointEquivDegreeOnePlace W.toAffine T).1.valuation ↔ n • R = T := by
  have hinf : ((infinityPlace W.toAffine).comap
      (mulByIntIsogeny W hn).fieldPullback.toRingHom).IsEquiv (infinityPlace W.toAffine) :=
    isEquiv_comap_infinityPlace _
  rcases R with _ | ⟨xR, yR, hR⟩ <;> rcases T with _ | ⟨xT, yT, hT⟩
  · rw [coe_pointEquivDegreeOnePlace_zero, Place.valuation_infinity, ← Affine.Point.zero_def,
      smul_zero]
    exact iff_of_true hinf rfl
  · rw [coe_pointEquivDegreeOnePlace_zero, Place.valuation_infinity,
      coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime, ← Affine.Point.zero_def,
      smul_zero]
    exact iff_of_false
      (fun hE ↦ Place.not_isEquiv_infinityPlace_valuation (CoordinateRing.pointPlace hT.left)
        (hinf.symm.trans hE))
      (Affine.Point.some_ne_zero hT).symm
  · rw [coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime,
      coe_pointEquivDegreeOnePlace_zero, Place.valuation_infinity, ← Affine.Point.zero_def]
    exact isEquiv_comap_pointPlace_infinityPlace_iff W hR hn
  · rw [coe_pointEquivDegreeOnePlace_some, coe_pointEquivDegreeOnePlace_some,
      Place.valuation_ofPrime, Place.valuation_ofPrime]
    exact isEquiv_comap_pointPlace_iff W hR hn hT
theorem finite_setOf_zsmul_eq {n : ℤ} (hn : psiFunctionField W n ≠ 0) (T : W.toAffine.Point) :
    {R : W.toAffine.Point | n • R = T}.Finite := by
  let _ := (mulByIntIsogeny W hn).fieldPullback.toRingHom.toAlgebra
  have := isScalarTower_of_algebraMap_eq_fieldPullback (mulByIntIsogeny W hn) fun _ ↦ rfl
  have := (mulByIntIsogeny W hn).finiteDimensional_functionField fun _ ↦ rfl
  have hinj : Function.Injective fun R : W.toAffine.Point ↦
      (pointEquivDegreeOnePlace W.toAffine R).1 :=
    Subtype.val_injective.comp (pointEquivDegreeOnePlace W.toAffine).injective
  exact ((Place.finite_setOf_restrict_eq (k' := F) (F' := W.toAffine.FunctionField) F
    W.toAffine.FunctionField (pointEquivDegreeOnePlace W.toAffine T).1).preimage
      hinj.injOn).subset fun R hR ↦
    (Place.restrict_eq_iff_isEquiv_comap F _ _ _).mpr
      ((isEquiv_comap_valuation_pointEquivDegreeOnePlace_iff W hn R T).mpr hR)
section SepClosed
variable [IsSepClosed F]
theorem restrict_eq_pointEquivDegreeOnePlace_iff {n : ℤ} (hchar : (n : F) ≠ 0)
    (T : W.toAffine.Point) (P : Place F W.toAffine.FunctionField) :
    letI := (mulByIntIsogeny W
      (psiFunctionField_ne_zero W hchar)).fieldPullback.toRingHom.toAlgebra
    haveI := isScalarTower_of_algebraMap_eq_fieldPullback
      (mulByIntIsogeny W (psiFunctionField_ne_zero W hchar)) (fun _ ↦ rfl)
    haveI := (mulByIntIsogeny W (psiFunctionField_ne_zero W hchar)).finiteDimensional_functionField
      (fun _ ↦ rfl)
    P.restrict F W.toAffine.FunctionField = (pointEquivDegreeOnePlace W.toAffine T).1 ↔
      ∃ R, n • R = T ∧ (pointEquivDegreeOnePlace W.toAffine R).1 = P := by
  let _ := (mulByIntIsogeny W (psiFunctionField_ne_zero W hchar)).fieldPullback.toRingHom.toAlgebra
  have := isScalarTower_of_algebraMap_eq_fieldPullback
    (mulByIntIsogeny W (psiFunctionField_ne_zero W hchar)) (fun _ ↦ rfl)
  have := (mulByIntIsogeny W (psiFunctionField_ne_zero W hchar)).finiteDimensional_functionField
    (fun _ ↦ rfl)
  have := (isSeparable_mulByIntIsogeny_iff W (psiFunctionField_ne_zero W hchar)).2 hchar
  have hover (R : W.toAffine.Point) :
      (pointEquivDegreeOnePlace W.toAffine R).1.restrict F W.toAffine.FunctionField =
        (pointEquivDegreeOnePlace W.toAffine T).1 ↔ n • R = T :=
    (Place.restrict_eq_iff_isEquiv_comap F _ _ _).trans
      (isEquiv_comap_valuation_pointEquivDegreeOnePlace_iff W _ R T)
  refine ⟨fun hP ↦ ?_, fun ⟨R, hR, hRP⟩ ↦ by rw [← hRP]; exact (hover R).mpr hR⟩
  have hdeg : P.degree = 1 := by
    rw [Place.degree_eq_degree_restrict_mul_relativeDegree F W.toAffine.FunctionField P, hP,
      (pointEquivDegreeOnePlace W.toAffine T).2, one_mul]
    exact (isSplitCompletely _ (fun _ ↦ rfl) _).relativeDegree_eq_one hP
  obtain ⟨R, hR⟩ : ∃ R, (pointEquivDegreeOnePlace W.toAffine R).1 = P :=
    ⟨(pointEquivDegreeOnePlace W.toAffine).symm ⟨P, hdeg⟩, by simp⟩
  exact ⟨R, (hover R).mp (by rw [hR]; exact hP), hR⟩
end SepClosed
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisorPullback
section
section
open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain
namespace TauCeti.Isogeny
open AlgebraicGeometry
variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
@[simp]
theorem coeff_divisorPullback_mulByIntIsogeny {n : ℤ} (hchar : (n : F) ≠ 0)
    (D : Divisor F W.toAffine.FunctionField) (R : W.toAffine.Point) :
    letI := (mulByIntIsogeny W
      (psiFunctionField_ne_zero W hchar)).fieldPullback.toRingHom.toAlgebra
    ((mulByIntIsogeny W (psiFunctionField_ne_zero W hchar)).divisorPullback (fun _ ↦ rfl) D).coeff
        (pointEquivDegreeOnePlace W.toAffine R).1 =
      D.coeff (pointEquivDegreeOnePlace W.toAffine (n • R)).1 := by
  let _ := (mulByIntIsogeny W (psiFunctionField_ne_zero W hchar)).fieldPullback.toRingHom.toAlgebra
  have := isScalarTower_of_algebraMap_eq_fieldPullback
    (mulByIntIsogeny W (psiFunctionField_ne_zero W hchar)) (fun _ ↦ rfl)
  have := (mulByIntIsogeny W (psiFunctionField_ne_zero W hchar)).finiteDimensional_functionField
    (fun _ ↦ rfl)
  have := (isSeparable_mulByIntIsogeny_iff W (psiFunctionField_ne_zero W hchar)).2 hchar
  rw [coeff_divisorPullback, ramificationIdx_eq_one _ (fun _ ↦ rfl), Nat.cast_one, one_mul,
    (Place.restrict_eq_iff_isEquiv_comap F W.toAffine.FunctionField _ _).mpr
      ((isEquiv_comap_valuation_pointEquivDegreeOnePlace_iff W _ R (n • R)).mpr rfl)]
noncomputable def weilPairingDivisor {n : ℤ} (hn : psiFunctionField W n ≠ 0)
    (T : W.toAffine.Point) :
    Divisor F W.toAffine.FunctionField :=
  letI := (mulByIntIsogeny W (hn)).fieldPullback.toAlgebra
  (mulByIntIsogeny W (hn)).divisorPullback (fun _ ↦ rfl)
      (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine T).1) -
    (mulByIntIsogeny W (hn)).divisorPullback (fun _ ↦ rfl)
      (WeilDivisor.ofPoint (Place.infinity W.toAffine))
omit [DecidableEq F] in
theorem weilPairingDivisor_def {n : ℤ} (hn : psiFunctionField W n ≠ 0) (T : W.toAffine.Point) :
    letI := (mulByIntIsogeny W (hn)).fieldPullback.toAlgebra
    weilPairingDivisor W hn T =
      (mulByIntIsogeny W (hn)).divisorPullback (fun _ ↦ rfl)
          (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine T).1) -
        (mulByIntIsogeny W (hn)).divisorPullback (fun _ ↦ rfl)
          (WeilDivisor.ofPoint (Place.infinity W.toAffine)) :=
  (rfl)
section SepClosed
variable [IsSepClosed F]
@[simp]
theorem divisorPullback_mulByIntIsogeny_ofPoint {n : ℤ} (hchar : (n : F) ≠ 0)
    (T : W.toAffine.Point) :
    letI := (mulByIntIsogeny W
      (psiFunctionField_ne_zero W hchar)).fieldPullback.toRingHom.toAlgebra
    (mulByIntIsogeny W (psiFunctionField_ne_zero W hchar)).divisorPullback (fun _ ↦ rfl)
        (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine T).1) =
      ∑ R ∈ (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W hchar) T).toFinset,
        WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine R).1 := by
  classical
  let _ := (mulByIntIsogeny W (psiFunctionField_ne_zero W hchar)).fieldPullback.toRingHom.toAlgebra
  have := isScalarTower_of_algebraMap_eq_fieldPullback
    (mulByIntIsogeny W (psiFunctionField_ne_zero W hchar)) (fun _ ↦ rfl)
  have := (mulByIntIsogeny W (psiFunctionField_ne_zero W hchar)).finiteDimensional_functionField
    (fun _ ↦ rfl)
  have := (isSeparable_mulByIntIsogeny_iff W (psiFunctionField_ne_zero W hchar)).2 hchar
  have hsum : ∑ R ∈ (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W hchar) T).toFinset,
        WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine R).1 =
      WeilDivisor.ofFinset ((finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W hchar)
        T).toFinset.map ⟨fun R ↦ (pointEquivDegreeOnePlace W.toAffine R).1,
          Subtype.val_injective.comp (pointEquivDegreeOnePlace W.toAffine).injective⟩) := by
    rw [WeilDivisor.ofFinset_eq_sum, Finset.sum_map, Function.Embedding.coeFn_mk]
  rw [hsum]
  apply WeilDivisor.ext
  intro P
  rw [coeff_divisorPullback, ramificationIdx_eq_one _ (fun _ ↦ rfl), Nat.cast_one, one_mul,
    WeilDivisor.coeff_ofFinset]
  have hfin := finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W hchar) T
  split_ifs with hmem
  · obtain ⟨R, hR, hRP⟩ := Finset.mem_map.mp hmem
    rw [(restrict_eq_pointEquivDegreeOnePlace_iff W hchar T P).mpr
      ⟨R, (Set.Finite.mem_toFinset hfin).mp hR, hRP⟩, WeilDivisor.coeff_ofPoint_self]
  · refine WeilDivisor.coeff_ofPoint_of_ne fun hP ↦ hmem ?_
    obtain ⟨R, hR, rfl⟩ := (restrict_eq_pointEquivDegreeOnePlace_iff W hchar T P).mp hP
    exact Finset.mem_map_of_mem _
      ((Set.Finite.mem_toFinset hfin).mpr (by simpa only [Set.mem_ofPred_eq] using hR))
theorem weilPairingDivisor_eq_sum {n : ℤ} (hchar : (n : F) ≠ 0) {T R₀ : W.toAffine.Point}
    (hR₀ : n • R₀ = T) :
    weilPairingDivisor W (psiFunctionField_ne_zero W hchar) T =
      ∑ S ∈ (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W hchar) 0).toFinset,
        (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine (R₀ + S)).1 -
          WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine S).1) := by
  rw [weilPairingDivisor_def]
  let _ := (mulByIntIsogeny W (psiFunctionField_ne_zero W hchar)).fieldPullback.toRingHom.toAlgebra
  rw [← coe_pointEquivDegreeOnePlace_zero, divisorPullback_mulByIntIsogeny_ofPoint W hchar T,
    divisorPullback_mulByIntIsogeny_ofPoint W hchar .zero]
  set s₀ := (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W hchar) 0).toFinset with hs₀
  have hfib : (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W hchar) T).toFinset =
      s₀.map ⟨(R₀ + ·), add_right_injective R₀⟩ := by
    ext R
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_map,
      Function.Embedding.coeFn_mk, hs₀]
    refine ⟨fun hR ↦ ⟨R - R₀, by rw [smul_sub, hR, hR₀, sub_self], add_sub_cancel _ _⟩, ?_⟩
    rintro ⟨S, hS, rfl⟩
    rw [smul_add, hR₀, hS, add_zero]
  rw [hfib, Finset.sum_map, ← Finset.sum_sub_distrib]
  simp only [Function.Embedding.coeFn_mk]
theorem exists_principal_eq_weilPairingDivisor {n : ℤ} (hchar : (n : F) ≠ 0)
    {T : W.toAffine.Point} (hT : n • T = 0) :
    ∃ z : W.toAffine.FunctionFieldˣ, Divisor.principal W.toAffine.isFunctionField z =
      weilPairingDivisor W (psiFunctionField_ne_zero W hchar) T := by
  obtain ⟨R₀, hR₀⟩ := W.toAffine.exists_point_zsmul_eq_of_zsmul_eq_zero hchar hT
  rw [weilPairingDivisor_eq_sum W hchar hR₀]
  set s₀ := (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W hchar) 0).toFinset with hs₀
  let D : (Divisor.degree (k := F) (F := W.toAffine.FunctionField)).ker :=
    ∑ S ∈ s₀, ⟨_, W.toAffine.ofPoint_sub_ofPoint_mem_ker_degree (R₀ + S) S⟩
  have hσ : W.toAffine.divisorSum D = 0 := by
    simp only [D, map_sum, divisorSum_ofPoint_sub_ofPoint, add_sub_cancel_right,
      Finset.sum_const]
    rw [hs₀, ← Nat.card_eq_card_finite_toFinset, W.toAffine.natCard_setOf_zsmul_eq_zero hchar,
      ← natCast_zsmul, Nat.cast_pow, Int.natAbs_sq, sq, mul_smul, hR₀, hT]
  obtain ⟨z, hz⟩ := W.toAffine.divisorSum_eq_zero_iff.mp hσ
  exact ⟨z, hz.trans (by simp [D])⟩
end SepClosed
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.TorsionDivisor
section
section
namespace WeierstrassCurve.Affine
open TauCeti AlgebraicGeometry IsDedekindDomain
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
  [DecidableEq F] [W.IsElliptic]
theorem exists_principal_eq_zsmul_ofPoint_sub_infinity {n : ℤ} {T : W.Point} (hT : n • T = 0) :
    ∃ z : W.FunctionFieldˣ, Divisor.principal W.isFunctionField z =
      n • (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace T).1 -
        WeilDivisor.ofPoint (Place.infinity W)) := by
  rw [← coe_pointEquivDegreeOnePlace_zero]
  exact W.divisorSum_eq_zero_iff (D := n • ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree T .zero⟩) |>.1
    (by rw [map_zsmul, divisorSum_ofPoint_sub_ofPoint, ← Point.zero_def, sub_zero, hT])
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Galois
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F] (W : WeierstrassCurve.Affine F)
  [W.IsElliptic] {n : ℤ} {hn : psiFunctionField W n ≠ 0}
theorem card_ker_mulByIntIsogeny_eq_degree (hchar : (n : F) ≠ 0) :
    Nat.card (mulByIntIsogeny W hn).ker = (mulByIntIsogeny W hn).degree := by
  rw [card_ker_mulByIntIsogeny W hchar, degree_mulByIntIsogeny]
@[simp]
theorem translationFixedField_ker_mulByIntIsogeny (hchar : (n : F) ≠ 0) :
    translationFixedField W (mulByIntIsogeny W hn).ker =
      (mulByIntIsogeny W hn).fieldPullback.fieldRange :=
  le_antisymm ((card_ker_eq_degree_iff _).mp (card_ker_mulByIntIsogeny_eq_degree W hchar))
    (by rw [ker_def]; exact le_translationFixedField_translationFixingSubgroup W _)
theorem mem_fieldRange_mulByIntIsogeny_iff (hchar : (n : F) ≠ 0) {z : W.FunctionField} :
    z ∈ (mulByIntIsogeny W hn).fieldPullback.fieldRange ↔
      ∀ P : (W⁄F).toAffine.Point, n • P = 0 → translation W P z = z := by
  rw [← translationFixedField_ker_mulByIntIsogeny W hchar, mem_translationFixedField_iff]
  simp only [mem_ker_mulByIntIsogeny_iff]
omit [DecidableEq F] in
theorem isGalois_fieldRange_mulByIntIsogeny (hchar : (n : F) ≠ 0) :
    IsGalois (mulByIntIsogeny W hn).fieldPullback.fieldRange W.FunctionField := by
  classical
  rw [← translationFixedField_ker_mulByIntIsogeny W hchar]
  infer_instance
theorem mem_fixingSubgroup_fieldRange_mulByIntIsogeny_iff (hchar : (n : F) ≠ 0)
    {σ : W.FunctionField ≃ₐ[F] W.FunctionField} :
    σ ∈ (mulByIntIsogeny W hn).fieldPullback.fieldRange.fixingSubgroup ↔
      ∃ P : (W⁄F).toAffine.Point, n • P = 0 ∧ translation W P = σ := by
  rw [← translationFixedField_ker_mulByIntIsogeny W hchar, fixingSubgroup_translationFixedField,
    mem_translationSubgroup_iff]
  simp only [mem_ker_mulByIntIsogeny_iff]
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.WeilDivisor.Action
section
section
namespace TauCeti
namespace AlgebraicGeometry
namespace WeilDivisor
variable {G X : Type*}
section Monoid
variable [Monoid G] [MulAction G X]
noncomputable scoped instance instDistribMulAction : DistribMulAction G (WeilDivisor X) :=
  Finsupp.comapDistribMulAction
theorem smul_def (g : G) (D : WeilDivisor X) : g • D = pushforward (g • ·) D := rfl
@[simp]
theorem smul_ofPoint (g : G) (x : X) : g • ofPoint x = ofPoint (g • x) := by
  rw [smul_def, pushforward_ofPoint]
@[simp]
theorem degree_smul (g : G) (D : WeilDivisor X) : degree (g • D) = degree D := by
  rw [smul_def, degree_pushforward]
@[simp]
theorem weightedDegree_smul (g : G) (w : X → ℤ) (D : WeilDivisor X) :
    weightedDegree w (g • D) = weightedDegree (fun x ↦ w (g • x)) D := by
  rw [smul_def, weightedDegree_pushforward]
  rfl
end Monoid
section Group
variable [Group G] [MulAction G X] (g : G)
@[simp]
theorem coeff_smul (D : WeilDivisor X) (x : X) : coeff (g • D) x = coeff D (g⁻¹ • x) := by
  exact Finsupp.comapSMul_apply g D x
@[simp]
theorem smul_le_smul_iff {D E : WeilDivisor X} : g • D ≤ g • E ↔ D ≤ E := by
  simp only [le_iff, coeff_smul]
  exact ⟨fun h x ↦ by simpa using h (g • x), fun h x ↦ h _⟩
@[simp]
theorem isEffective_smul {D : WeilDivisor X} : IsEffective (g • D) ↔ IsEffective D := by
  simp only [isEffective_iff, coeff_smul]
  exact ⟨fun h x ↦ by simpa using h (g • x), fun h x ↦ h _⟩
end Group
end WeilDivisor
end AlgebraicGeometry
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Divisor.Automorphism
section
section
namespace TauCeti
namespace Divisor
universe u v v'
variable {k : Type u} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Field F']
variable [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
variable (σ : F' ≃ₐ[F] F')
open scoped AlgebraicGeometry.WeilDivisor in
noncomputable instance instDistribMulActionAlgEquiv :
    DistribMulAction (F' ≃ₐ[F] F') (Divisor k F') :=
  AlgebraicGeometry.WeilDivisor.instDistribMulAction
@[simp]
theorem degree_smul (D : Divisor k F') : degree (σ • D) = degree D := by
  rw [degree_eq_weightedDegree, degree_eq_weightedDegree,
    AlgebraicGeometry.WeilDivisor.weightedDegree_smul]
  simp
@[simp]
theorem principal_smul (hF : IsFunctionField k F') (z : F'ˣ) :
    principal hF (Units.map (σ : F' →* F') z) = σ • principal hF z := by
  refine AlgebraicGeometry.WeilDivisor.ext fun Q ↦ ?_
  rw [coeff_principal, AlgebraicGeometry.WeilDivisor.coeff_smul, coeff_principal,
    Place.ord_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm]
  simp
@[simp]
theorem smul_mem_principalSubgroup_iff (hF : IsFunctionField k F') {D : Divisor k F'} :
    σ • D ∈ (Place.orderSystem hF).principalSubgroup ↔
      D ∈ (Place.orderSystem hF).principalSubgroup := by
  simp only [mem_principalSubgroup_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨Units.map ((σ⁻¹ : F' ≃ₐ[F] F') : F' →* F') z, by
      rw [principal_smul, hz, inv_smul_smul]⟩
  · rintro ⟨z, hz⟩
    exact ⟨Units.map (σ : F' →* F') z, by rw [principal_smul, hz]⟩
@[simp]
theorem linearlyEquivalent_smul_iff (hF : IsFunctionField k F') {A B : Divisor k F'} :
    (Place.orderSystem hF).LinearlyEquivalent (σ • A) (σ • B) ↔
      (Place.orderSystem hF).LinearlyEquivalent A B := by
  rw [AlgebraicGeometry.WeilDivisor.OrderSystem.linearlyEquivalent_iff,
    AlgebraicGeometry.WeilDivisor.OrderSystem.linearlyEquivalent_iff, ← smul_sub,
    smul_mem_principalSubgroup_iff]
noncomputable instance instDistribMulActionClassGroup (hF : IsFunctionField k F') :
    DistribMulAction (F' ≃ₐ[F] F') (Place.orderSystem hF).ClassGroup := by
  letI : SMul (F' ≃ₐ[F] F') (Place.orderSystem hF).ClassGroup := ⟨fun σ ↦
    QuotientAddGroup.map _ _
      (DistribMulAction.toAddEquiv (Divisor k F') σ).toAddMonoidHom (by
        intro D hD
        exact (smul_mem_principalSubgroup_iff σ hF).mpr hD)⟩
  apply Function.Surjective.distribMulAction (Place.orderSystem hF).divisorClass
    (Place.orderSystem hF).divisorClass_surjective
  intro σ D
  rw [AlgebraicGeometry.WeilDivisor.OrderSystem.divisorClass_eq_mk',
    AlgebraicGeometry.WeilDivisor.OrderSystem.divisorClass_eq_mk']
  rfl
@[simp]
theorem smul_divisorClass (hF : IsFunctionField k F') (D : Divisor k F') :
    σ • (Place.orderSystem hF).divisorClass D =
      (Place.orderSystem hF).divisorClass (σ • D) := by
  rw [AlgebraicGeometry.WeilDivisor.OrderSystem.divisorClass_eq_mk',
    AlgebraicGeometry.WeilDivisor.OrderSystem.divisorClass_eq_mk']
  rfl
end Divisor
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
section
section
open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain
namespace TauCeti.Isogeny
open AlgebraicGeometry
variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
noncomputable local instance instIsintegrallyclosedin_functionfieldAt868L5 {K0 : Type*} [Field K0] (C0 : WeierstrassCurve.Affine K0) [C0.IsElliptic] :
    IsIntegrallyClosedIn K0 C0.FunctionField :=
  WeierstrassCurve.Affine.isIntegrallyClosedIn_functionField C0
theorem zpow_mem_fieldRange_mulByIntIsogeny {n : ℤ} (hn : psiFunctionField W n ≠ 0)
    {T : W.toAffine.Point} (hT : n • T = 0) {g : W.toAffine.FunctionFieldˣ}
    (hg : Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hn T) :
    (g : W.toAffine.FunctionField) ^ n ∈
      (mulByIntIsogeny W (hn)).fieldPullback.fieldRange := by
  let _ := (mulByIntIsogeny W (hn)).fieldPullback.toAlgebra
  obtain ⟨f, hf⟩ := W.toAffine.exists_principal_eq_zsmul_ofPoint_sub_infinity hT
  have hdiv : Divisor.principal W.toAffine.isFunctionField (g ^ n) =
      Divisor.principal W.toAffine.isFunctionField
        (Units.map (algebraMap W.toAffine.FunctionField W.toAffine.FunctionField : _ →* _) f) := by
    rw [← divisorPullback_principal _ (fun _ ↦ rfl), hf, map_zsmul, map_sub,
      ← weilPairingDivisor_def W hn T, ← hg, Divisor.principal_zpow]
  obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq _
    (isIntegrallyClosedIn_functionField W.toAffine) hdiv
  rw [← Units.val_zpow_eq_zpow_val, hc]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) ⟨f, rfl⟩
private theorem principal_prod_translation (R₀ : W.toAffine.Point) (g : W.toAffine.FunctionFieldˣ)
    (m : ℕ) :
    Divisor.principal W.toAffine.isFunctionField (∏ i ∈ Finset.range m,
        Units.map (translation W.toAffine (Point.equivBaseChangeSelf W.toAffine (i • R₀)) :
          W.toAffine.FunctionField →* W.toAffine.FunctionField) g) =
      ∑ i ∈ Finset.range m, translation W.toAffine (Point.equivBaseChangeSelf W.toAffine (i • R₀)) •
        Divisor.principal W.toAffine.isFunctionField g := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, Divisor.principal_mul, ih,
      Divisor.principal_smul]
section Pairing
variable [IsSepClosed F] (N : ℕ) [NeZero N] (hN : (N : F) ≠ 0)
omit [DecidableEq F] [IsSepClosed F] [NeZero N] in
include hN in
private theorem intCast_natCast_ne_zero : ((N : ℤ) : F) ≠ 0 := by
  rwa [Int.cast_natCast]
omit [DecidableEq F] [W.IsElliptic] [IsSepClosed F] [NeZero N] in
include hN in
private theorem psiFunctionField_natCast_ne_zero : psiFunctionField W (N : ℤ) ≠ 0 :=
  psiFunctionField_ne_zero W (intCast_natCast_ne_zero N hN)
private noncomputable def torsionToKer :
    Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ) →+
      (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).ker :=
  AddMonoidHom.codRestrict (((Point.equivBaseChangeSelf W.toAffine).toAddMonoidHom).comp
    (Submodule.subtype _).toAddMonoidHom) _ fun S ↦ by
      rw [mem_ker_mulByIntIsogeny_iff]
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
        LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype]
      rw [← map_zsmul, (Submodule.mem_torsionBy_iff _ _).mp S.2, map_zero]
omit [NeZero N] in
private theorem exists_principal_eq_weilPairingDivisor_torsion
    (T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    ∃ g : W.toAffine.FunctionFieldˣ, Divisor.principal W.toAffine.isFunctionField g =
      weilPairingDivisor W (psiFunctionField_natCast_ne_zero W N hN) T :=
  exists_principal_eq_weilPairingDivisor W (intCast_natCast_ne_zero N hN)
    ((Submodule.mem_torsionBy_iff _ _).mp T.2)
omit [IsSepClosed F] [NeZero N] in
private theorem pow_mem_fieldRange_of_principal_eq_weilPairingDivisor
    {T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)} {g : W.toAffine.FunctionFieldˣ}
    (hg : Divisor.principal W.toAffine.isFunctionField g =
      weilPairingDivisor W (psiFunctionField_natCast_ne_zero W N hN) T) :
    (g : W.toAffine.FunctionField) ^ N ∈
      (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).fieldPullback.fieldRange := by
  have := zpow_mem_fieldRange_mulByIntIsogeny W _
    ((Submodule.mem_torsionBy_iff _ _).mp T.2) hg
  rwa [zpow_natCast] at this
private noncomputable def weilPairingAux (T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ) →+ Additive (rootsOfUnity N F) :=
  MonoidHom.toAdditiveRight
    (((mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).kummerCharacter N
    (exists_principal_eq_weilPairingDivisor_torsion W N hN T).choose
    (pow_mem_fieldRange_of_principal_eq_weilPairingDivisor W N hN
      (exists_principal_eq_weilPairingDivisor_torsion W N hN T).choose_spec)).comp
      (AddMonoidHom.toMultiplicative (torsionToKer W N hN)))
private theorem weilPairingAux_eq {T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)}
    {g : W.toAffine.FunctionFieldˣ}
    (hg : Divisor.principal W.toAffine.isFunctionField g =
      weilPairingDivisor W (psiFunctionField_natCast_ne_zero W N hN) T) :
    weilPairingAux W N hN T = MonoidHom.toAdditiveRight
      (((mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).kummerCharacter N g
      (pow_mem_fieldRange_of_principal_eq_weilPairingDivisor W N hN hg)).comp
        (AddMonoidHom.toMultiplicative (torsionToKer W N hN))) := by
  rw [weilPairingAux, kummerCharacter_eq_of_principal_eq _
    ((exists_principal_eq_weilPairingDivisor_torsion W N hN T).choose_spec.trans hg.symm)]
private theorem weilPairingAux_add (T₁ T₂ : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    weilPairingAux W N hN (T₁ + T₂) = weilPairingAux W N hN T₁ + weilPairingAux W N hN T₂ := by
  let _ := (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).fieldPullback.toAlgebra
  obtain ⟨h, hh⟩ := W.toAffine.exists_principal_eq_ofPoint_add_sub (T₁ : W.toAffine.Point) T₂
  have hg₁ := (exists_principal_eq_weilPairingDivisor_torsion W N hN T₁).choose_spec
  have hg₂ := (exists_principal_eq_weilPairingDivisor_torsion W N hN T₂).choose_spec
  set g₁ := (exists_principal_eq_weilPairingDivisor_torsion W N hN T₁).choose
  set g₂ := (exists_principal_eq_weilPairingDivisor_torsion W N hN T₂).choose
  let h' := Units.map (algebraMap W.toAffine.FunctionField W.toAffine.FunctionField :
    W.toAffine.FunctionField →* W.toAffine.FunctionField) h
  have hh' : Divisor.principal W.toAffine.isFunctionField h' =
      (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).divisorPullback (fun _ ↦ rfl)
        (Divisor.principal W.toAffine.isFunctionField h) :=
    (divisorPullback_principal _ (fun _ ↦ rfl) h).symm
  have hprod : Divisor.principal W.toAffine.isFunctionField (g₁ * g₂ * h') =
      weilPairingDivisor W (psiFunctionField_natCast_ne_zero W N hN) (T₁ + T₂ :) := by
    rw [Divisor.principal_mul, Divisor.principal_mul, hg₁, hg₂, hh', hh, weilPairingDivisor_def,
      weilPairingDivisor_def, weilPairingDivisor_def]
    simp only [map_sub, Submodule.coe_add]
    abel
  have hp₁ := pow_mem_fieldRange_of_principal_eq_weilPairingDivisor W N hN hg₁
  have hp₂ := pow_mem_fieldRange_of_principal_eq_weilPairingDivisor W N hN hg₂
  have hmem : (h' : W.toAffine.FunctionField) ∈
      (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).fieldPullback.fieldRange :=
    ⟨h, rfl⟩
  have hp₁₂ : ((g₁ * g₂ : W.toAffine.FunctionFieldˣ) : W.toAffine.FunctionField) ^ N ∈
      (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).fieldPullback.fieldRange := by
    rw [Units.val_mul, mul_pow]
    exact mul_mem hp₁ hp₂
  rw [weilPairingAux_eq W N hN hprod, weilPairingAux, weilPairingAux,
    kummerCharacter_mul hp₁₂ (pow_mem hmem N), kummerCharacter_mul hp₁ hp₂,
    kummerCharacter_eq_one_of_mem_fieldRange hmem, mul_one, MonoidHom.mul_comp]
  exact AddMonoidHom.ext fun _ ↦ ofMul_mul _ _
noncomputable def weilPairing :
    Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ) →+
      Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ) →+ Additive (rootsOfUnity N F) :=
  (AddMonoidHom.mk' (weilPairingAux W N hN) (weilPairingAux_add W N hN)).flip
theorem algebraMap_weilPairing {S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)}
    {g : W.toAffine.FunctionFieldˣ} {hψ : psiFunctionField W N ≠ 0}
    (hg : Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hψ T) :
    algebraMap F W.toAffine.FunctionField ((weilPairing W N hN S T).toMul : Fˣ) =
      translation W.toAffine (Point.equivBaseChangeSelf W.toAffine S) g / g := by
  rw [weilPairing, AddMonoidHom.flip_apply, AddMonoidHom.mk'_apply, weilPairingAux_eq W N hN hg]
  exact algebraMap_kummerCharacter
    (pow_mem_fieldRange_of_principal_eq_weilPairingDivisor W N hN hg)
    (Multiplicative.ofAdd (torsionToKer W N hN S))
theorem weilPairing_eq_zero_iff {S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)}
    {g : W.toAffine.FunctionFieldˣ} {hψ : psiFunctionField W N ≠ 0}
    (hg : Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hψ T) :
    weilPairing W N hN S T = 0 ↔
      translation W.toAffine (Point.equivBaseChangeSelf W.toAffine S) g = g := by
  rw [← div_eq_one_iff_eq g.ne_zero, ← algebraMap_weilPairing W N hN hg,
    (algebraMap F W.toAffine.FunctionField).injective.eq_iff' (map_one _), Units.val_eq_one,
    OneMemClass.coe_eq_one, toMul_eq_one]
theorem eq_zero_of_forall_weilPairing_eq_zero
    {T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)} (hT : ∀ S, weilPairing W N hN S T = 0) :
    T = 0 := by
  let _ := (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).fieldPullback.toAlgebra
  obtain ⟨g, hg⟩ := exists_principal_eq_weilPairingDivisor_torsion W N hN T
  obtain ⟨h, hh⟩ := AlgHom.mem_fieldRange.mp
    ((mem_fieldRange_mulByIntIsogeny_iff W.toAffine (intCast_natCast_ne_zero N hN)).mpr
      fun P hP ↦ by
        let S : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ) :=
          ⟨(Point.equivBaseChangeSelf W.toAffine).symm P, (Submodule.mem_torsionBy_iff _ _).mpr
            (by rw [← map_zsmul, hP, map_zero])⟩
        simpa [S] using (weilPairing_eq_zero_iff W N hN (S := S) hg).mp (hT S))
  have h0 : h ≠ 0 := by
    rintro rfl
    exact g.ne_zero (by rw [← hh, map_zero])
  have hdiv : Divisor.principal W.toAffine.isFunctionField (Units.mk0 h h0) =
      WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine T).1 -
        WeilDivisor.ofPoint (Place.infinity W.toAffine) := by
    refine divisorPullback_injective
      (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)) (fun _ ↦ rfl) ?_
    rw [divisorPullback_principal, map_sub, ← weilPairingDivisor_def W _ T, ← hg]
    congr 1
    exact Units.ext hh
  have hσ := W.toAffine.divisorSum_eq_zero_iff
    (D := ⟨_, W.toAffine.ofPoint_sub_ofPoint_mem_ker_degree T 0⟩)
  rw [divisorSum_ofPoint_sub_ofPoint, sub_zero] at hσ
  refine Subtype.ext (hσ.mpr ⟨Units.mk0 h h0, ?_⟩)
  rw [hdiv]
  exact congrArg (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine T).1 -
    WeilDivisor.ofPoint ·) (coe_pointEquivDegreeOnePlace_zero _).symm
omit [NeZero N] in
include hN in
private theorem sum_translation_smul_principal_eq_zero {T R₀ : W.toAffine.Point}
    (hT : (N : ℤ) • T = 0) (hR₀ : (N : ℤ) • R₀ = T) {g : W.toAffine.FunctionFieldˣ}
    {hψ : psiFunctionField W N ≠ 0}
    (hg : Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hψ T) :
    ∑ i ∈ Finset.range N, translation W.toAffine (Point.equivBaseChangeSelf W.toAffine (i • R₀)) •
      Divisor.principal W.toAffine.isFunctionField g = 0 := by
  have hchar := intCast_natCast_ne_zero N hN
  set s₀ := (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W hchar) 0).toFinset with hs₀
  let a : ℕ → Divisor F W.toAffine.FunctionField := fun i ↦
    ∑ S ∈ s₀, WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine (R₀ + S - i • R₀)).1
  have ha : ∀ i, translation W.toAffine (Point.equivBaseChangeSelf W.toAffine (i • R₀)) •
      Divisor.principal W.toAffine.isFunctionField g = a i - a (i + 1) := by
    intro i
    rw [hg, weilPairingDivisor_eq_sum W hchar hR₀, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [smul_sub, WeilDivisor.smul_ofPoint, WeilDivisor.smul_ofPoint,
      translation_smul_pointEquivDegreeOnePlace, translation_smul_pointEquivDegreeOnePlace,
      succ_nsmul,
      show R₀ + S - (i • R₀ + R₀) = S - i • R₀ by abel]
  have hNR₀ : N • R₀ = T := by rw [← natCast_zsmul, hR₀]
  have haN : a N = a 0 := by
    simp only [a, zero_smul, sub_zero, hNR₀]
    refine Finset.sum_nbij' (· - T) (· + T) (fun S hS ↦ ?_) (fun S hS ↦ ?_)
      (fun S _ ↦ sub_add_cancel S T) (fun S _ ↦ add_sub_cancel_right S T)
      (fun S _ ↦ by rw [add_sub_assoc])
    · rw [hs₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hS ⊢
      rw [smul_sub, hS, hT, sub_zero]
    · rw [hs₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hS ⊢
      rw [smul_add, hS, hT, add_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ ha i, Finset.sum_range_sub', haN, sub_self]
omit [NeZero N] in
include hN in
private theorem translation_apply_eq_self_of_principal_eq_weilPairingDivisor {T : W.toAffine.Point}
    (hT : (N : ℤ) • T = 0) {g : W.toAffine.FunctionFieldˣ} {hψ : psiFunctionField W N ≠ 0}
    (hg : Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hψ T) :
    translation W.toAffine (Point.equivBaseChangeSelf W.toAffine T) g = g := by
  obtain ⟨R₀, hR₀⟩ :=
    W.toAffine.exists_point_zsmul_eq_of_zsmul_eq_zero (intCast_natCast_ne_zero N hN) hT
  let h : ℕ → W.toAffine.FunctionField := fun i ↦
    translation W.toAffine (Point.equivBaseChangeSelf W.toAffine (i • R₀)) g
  obtain ⟨c, hc⟩ := (Divisor.principal_eq_zero_iff W.toAffine.isFunctionField
    (isIntegrallyClosedIn_functionField W.toAffine) _).mp
      ((principal_prod_translation W R₀ g N).trans
        (sum_translation_smul_principal_eq_zero W N hN hT hR₀ hg))
  rw [Units.coe_prod] at hc
  have hshift : ∏ i ∈ Finset.range N, h (i + 1) = ∏ i ∈ Finset.range N, h i := by
    have hfix := (translation W.toAffine (Point.equivBaseChangeSelf W.toAffine R₀)).commutes c
    rw [hc, map_prod] at hfix
    refine Eq.trans (Finset.prod_congr rfl fun i _ ↦ ?_) hfix
    simp only [h, succ_nsmul, map_add, translation_add, AlgEquiv.trans_apply, Units.coe_map, MonoidHom.coe_ofClass]
  have hne : ∏ i ∈ Finset.range N, h i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simp [h]
  have htel := Finset.prod_range_succ h N
  rw [Finset.prod_range_succ', hshift, mul_right_inj' hne] at htel
  have hNR₀ : Point.equivBaseChangeSelf W.toAffine (N • R₀) =
      Point.equivBaseChangeSelf W.toAffine T := by
    rw [← natCast_zsmul, hR₀]
  simpa only [h, hNR₀, zero_smul, map_zero, translation_zero, AlgEquiv.one_apply] using
    htel.symm
@[simp]
theorem weilPairing_self (T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    weilPairing W N hN T T = 0 := by
  obtain ⟨g, hg⟩ := exists_principal_eq_weilPairingDivisor_torsion W N hN T
  exact (weilPairing_eq_zero_iff W N hN hg).mpr
    (translation_apply_eq_self_of_principal_eq_weilPairingDivisor W N hN
      ((Submodule.mem_torsionBy_iff _ _).mp T.2) hg)
theorem neg_weilPairing (S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    -weilPairing W N hN S T = weilPairing W N hN T S := by
  have h := weilPairing_self W N hN (S + T)
  simp only [map_add, AddMonoidHom.add_apply, weilPairing_self, zero_add, add_zero] at h
  exact (eq_neg_of_add_eq_zero_left h).symm
theorem weilPairing_nondegenerate
    {S : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)} (hS : ∀ T, weilPairing W N hN S T = 0) :
    S = 0 :=
  eq_zero_of_forall_weilPairing_eq_zero W N hN fun T ↦ by
    rw [← neg_weilPairing, hS, neg_zero]
end Pairing
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.DivisorPullback
section
section
namespace TauCeti.Isogeny
open AlgebraicGeometry WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F]
  {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁ W₂) [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField]
theorem divisorPullback_ofPoint_eq_sum (T : W₂.Point) :
    letI := φ.fieldPullback.toRingHom.toAlgebra
    φ.divisorPullback (fun _ ↦ rfl) (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W₂ T).1) =
      ∑ P ∈ (φ.finite_setOf_toPointHom_eq T).toFinset,
        WeilDivisor.ofPoint (pointEquivDegreeOnePlace W₁ P).1 := by
  classical
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  have := φ.isScalarTower_of_algebraMap_eq_fieldPullback fun _ ↦ rfl
  have := φ.finiteDimensional_functionField fun _ ↦ rfl
  have hinj : Function.Injective fun P : W₁.Point ↦ (pointEquivDegreeOnePlace W₁ P).1 :=
    Subtype.val_injective.comp (pointEquivDegreeOnePlace W₁).injective
  have hover (v : Place F W₁.FunctionField) :
      v.restrict F W₂.FunctionField = (pointEquivDegreeOnePlace W₂ T).1 ↔
        ∃ P, φ.toPointHom P = T ∧ (pointEquivDegreeOnePlace W₁ P).1 = v := by
    refine ⟨fun hv ↦ ?_, ?_⟩
    · have hdeg : v.degree = 1 := by
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree F W₂.FunctionField v, hv,
          (pointEquivDegreeOnePlace W₂ T).2, one_mul]
        exact (φ.isSplitCompletely (fun _ ↦ rfl) _).relativeDegree_eq_one hv
      refine ⟨(pointEquivDegreeOnePlace W₁).symm ⟨v, hdeg⟩, ?_, by simp⟩
      refine (pointEquivDegreeOnePlace W₂).injective (Subtype.ext ?_)
      rw [φ.coe_pointEquivDegreeOnePlace_toPointHom (fun _ ↦ rfl), Equiv.apply_symm_apply, hv]
    · rintro ⟨P, rfl, rfl⟩
      exact (φ.coe_pointEquivDegreeOnePlace_toPointHom (fun _ ↦ rfl) P).symm
  have hfin := φ.finite_setOf_toPointHom_eq T
  have hsum : ∑ P ∈ hfin.toFinset, WeilDivisor.ofPoint (pointEquivDegreeOnePlace W₁ P).1 =
      WeilDivisor.ofFinset (hfin.toFinset.map ⟨_, hinj⟩) := by
    rw [WeilDivisor.ofFinset_eq_sum, Finset.sum_map, Function.Embedding.coeFn_mk]
  rw [hsum]
  apply WeilDivisor.ext
  intro v
  rw [coeff_divisorPullback, φ.ramificationIdx_eq_one (fun _ ↦ rfl), Nat.cast_one, one_mul,
    WeilDivisor.coeff_ofFinset]
  split_ifs with hmem
  · obtain ⟨P, hP, rfl⟩ := Finset.mem_map.mp hmem
    rw [Function.Embedding.coeFn_mk, (hover _).mpr ⟨P, (Set.Finite.mem_toFinset hfin).mp hP, rfl⟩,
      WeilDivisor.coeff_ofPoint_self]
  · refine WeilDivisor.coeff_ofPoint_of_ne fun hv ↦ hmem ?_
    obtain ⟨P, hP, rfl⟩ := (hover v).mp hv
    exact Finset.mem_map_of_mem _ ((Set.Finite.mem_toFinset hfin).mpr hP)
theorem divisorPullback_ofPoint_sub_eq_sum {T : W₂.Point} {P₀ : W₁.Point}
    (hP₀ : φ.toPointHom P₀ = T) :
    letI := φ.fieldPullback.toRingHom.toAlgebra
    φ.divisorPullback (fun _ ↦ rfl) (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W₂ T).1 -
        WeilDivisor.ofPoint (pointEquivDegreeOnePlace W₂ 0).1) =
      ∑ K ∈ (φ.finite_setOf_toPointHom_eq 0).toFinset,
        (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W₁ (P₀ + K)).1 -
          WeilDivisor.ofPoint (pointEquivDegreeOnePlace W₁ K).1) := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  rw [map_sub, divisorPullback_ofPoint_eq_sum, divisorPullback_ofPoint_eq_sum,
    Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_nbij' (· - P₀) (P₀ + ·) (fun P hP ↦ ?_) (fun K hK ↦ ?_)
    (fun P _ ↦ add_sub_cancel P₀ P) (fun K _ ↦ add_sub_cancel_left P₀ K)
    (fun P _ ↦ by rw [add_sub_cancel])
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP ⊢
    rw [map_sub, hP, hP₀, sub_self]
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hK ⊢
    rw [map_add, hK, hP₀, add_zero]
end TauCeti.Isogeny
end
end

-- TauCeti.Algebra.CharP.Frobenius.Basic
section
section
namespace TauCeti
variable (A : Type*) [CommSemiring A] (p n : ℕ) [ExpChar A p]
instance isLocalHom_frobenius : IsLocalHom (frobenius A p) :=
  ⟨fun _ ha ↦ (isUnit_pow_iff (expChar_pos A p).ne').1 ha⟩
@[simp]
theorem map_iterateFrobenius_unit_eq_pow (u : Aˣ) :
    Units.map (iterateFrobenius A p n : A →* A) u = u ^ p ^ n :=
  Units.ext (by
    rw [Units.coe_map]
    show iterateFrobenius A p n (u : A) = _
    rw [iterateFrobenius_def, Units.val_pow_eq_pow_val])
theorem map_iterateFrobenius_units_eq_pow {ι : Type*} (s : ι → Aˣ) :
    (fun i => Units.map (iterateFrobenius A p n : A →* A) (s i)) = s ^ p ^ n :=
  funext fun i => (map_iterateFrobenius_unit_eq_pow A p n (s i)).trans (Pi.pow_apply s _ i).symm
end TauCeti
end
end
