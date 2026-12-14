import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Finsupp.Pi
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T19

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Basic
section
section
namespace TauCeti
namespace Isogeny
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
noncomputable def intermediateRing (φ : Isogeny W₁ W₂) : Subring W₁.FunctionField :=
  letI := φ.pullback.toRingHom.toAlgebra
  (integralClosure W₂.CoordinateRing W₁.FunctionField).toSubring
theorem mem_intermediateRing_iff (φ : Isogeny W₁ W₂) (z : W₁.FunctionField) :
    z ∈ φ.intermediateRing ↔
      @IsIntegral W₂.CoordinateRing W₁.FunctionField _ _ φ.pullback.toRingHom.toAlgebra z :=
  Iff.rfl
@[simp]
theorem algebraMap_mem_intermediateRing (φ : Isogeny W₁ W₂) (x : W₁.CoordinateRing) :
    algebraMap W₁.CoordinateRing W₁.FunctionField x ∈ φ.intermediateRing :=
  (CoordinatePullback.mapsInfinity_iff φ.pullback).1 φ.mapsInfinity x
@[simp]
theorem pullback_mem_intermediateRing (φ : Isogeny W₁ W₂) (x : W₂.CoordinateRing) :
    φ.pullback x ∈ φ.intermediateRing :=
  letI := φ.pullback.toRingHom.toAlgebra
  isIntegral_algebraMap
noncomputable def toIntermediateRing (φ : Isogeny W₁ W₂) :
    W₁.CoordinateRing →+* φ.intermediateRing :=
  (algebraMap W₁.CoordinateRing W₁.FunctionField).codRestrict _
    φ.algebraMap_mem_intermediateRing
@[simp]
theorem coe_toIntermediateRing (φ : Isogeny W₁ W₂) (x : W₁.CoordinateRing) :
    (φ.toIntermediateRing x : W₁.FunctionField) =
      algebraMap W₁.CoordinateRing W₁.FunctionField x := (rfl)
theorem toIntermediateRing_injective (φ : Isogeny W₁ W₂) :
    Function.Injective φ.toIntermediateRing :=
  RingHom.injective_codRestrict.mpr
    (IsFractionRing.injective W₁.CoordinateRing W₁.FunctionField)
noncomputable def pullbackToIntermediateRing (φ : Isogeny W₁ W₂) :
    W₂.CoordinateRing →+* φ.intermediateRing :=
  φ.pullback.toRingHom.codRestrict _ φ.pullback_mem_intermediateRing
@[simp]
theorem coe_pullbackToIntermediateRing (φ : Isogeny W₁ W₂) (x : W₂.CoordinateRing) :
    (φ.pullbackToIntermediateRing x : W₁.FunctionField) = φ.pullback x := (rfl)
theorem pullbackToIntermediateRing_injective (φ : Isogeny W₁ W₂) :
    Function.Injective φ.pullbackToIntermediateRing :=
  RingHom.injective_codRestrict.mpr φ.pullback_injective
theorem isScalarTower_intermediateRing (φ : Isogeny W₁ W₂)
    [Algebra W₂.CoordinateRing W₁.FunctionField]
    [inst : Algebra W₂.CoordinateRing φ.intermediateRing]
    (halg : inst = φ.pullbackToIntermediateRing.toAlgebra)
    (h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x) :
    IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField := by
  subst halg
  let _ := φ.pullbackToIntermediateRing.toAlgebra
  refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
  rw [h]
  exact (φ.coe_pullbackToIntermediateRing x).symm
theorem isIntegralClosure_intermediateRing (φ : Isogeny W₁ W₂)
    [inst : Algebra W₂.CoordinateRing W₁.FunctionField]
    (h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x) :
    IsIntegralClosure φ.intermediateRing W₂.CoordinateRing W₁.FunctionField := by
  have halg : inst = φ.pullback.toRingHom.toAlgebra := Algebra.algebra_ext _ _ h
  subst halg
  let _ := φ.pullback.toRingHom.toAlgebra
  exact integralClosure.isIntegralClosure W₂.CoordinateRing W₁.FunctionField
@[simp]
theorem id_intermediateRing (W : WeierstrassCurve.Affine F) [IsIntegrallyClosed W.CoordinateRing] :
    (id W).intermediateRing = (algebraMap W.CoordinateRing W.FunctionField).range := by
  have halg : (CoordinatePullback.id W).toRingHom.toAlgebra =
      (inferInstance : Algebra W.CoordinateRing W.FunctionField) := by
    apply Algebra.algebra_ext
    intro x
    rw [RingHom.algebraMap_toAlgebra]
    exact CoordinatePullback.id_apply W x
  ext z
  rw [mem_intermediateRing_iff, RingHom.mem_range, id_pullback, halg]
  constructor
  · intro hz
    have hbot : z ∈ integralClosure W.CoordinateRing W.FunctionField := hz
    rw [IsIntegrallyClosed.integralClosure_eq_bot] at hbot
    exact Algebra.mem_bot.1 hbot
  · rintro ⟨x, rfl⟩
    exact isIntegral_algebraMap
theorem id_algebraMap_eq_pullback (W : WeierstrassCurve.Affine F) (x : W.CoordinateRing) :
    algebraMap W.CoordinateRing W.FunctionField x = (id W).pullback x := by
  rw [id_pullback, CoordinatePullback.id_apply]
@[simp]
theorem id_pullbackToIntermediateRing (W : WeierstrassCurve.Affine F) :
    (id W).pullbackToIntermediateRing = (id W).toIntermediateRing := by
  refine RingHom.ext fun x ↦ Subtype.ext ?_
  rw [coe_pullbackToIntermediateRing, coe_toIntermediateRing, ← id_algebraMap_eq_pullback]
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Dedekind
section
section
namespace TauCeti
namespace Isogeny
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
theorem isDedekindDomain_intermediateRing (φ : Isogeny W₁ W₂)
    [IsDedekindDomain W₂.CoordinateRing]
    [Algebra W₂.CoordinateRing W₁.FunctionField]
    [Algebra W₂.FunctionField W₁.FunctionField]
    [IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField]
    (h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x) :
    IsDedekindDomain φ.intermediateRing := by
  let _ := φ.pullbackToIntermediateRing.toAlgebra
  have : IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField :=
    φ.isScalarTower_intermediateRing rfl h
  have := φ.isIntegralClosure_intermediateRing h
  have := φ.finiteDimensional_functionField (φ.algebraMap_functionField_eq_fieldPullback h)
  exact TauCeti.IsIntegralClosure.isDedekindDomain W₂.CoordinateRing W₂.FunctionField
    W₁.FunctionField φ.intermediateRing
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Finite
section
section
open Polynomial
namespace TauCeti
namespace Isogeny
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
theorem moduleFinite_intermediateRing (φ : Isogeny W₁ W₂)
    [Algebra W₂.CoordinateRing W₁.FunctionField]
    [Algebra W₂.FunctionField W₁.FunctionField]
    [IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField]
    [Algebra W₂.CoordinateRing φ.intermediateRing]
    [IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField]
    (h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x) :
    Module.Finite W₂.CoordinateRing φ.intermediateRing := by
  let polyFunctionFieldAlgebra : Algebra F[X] W₁.FunctionField :=
    Algebra.restrictScalars F[X] W₂.CoordinateRing W₁.FunctionField
  let _ : SMul F[X] W₁.FunctionField := polyFunctionFieldAlgebra.toSMul
  let _ : Algebra F[X] W₁.FunctionField := polyFunctionFieldAlgebra
  have : IsScalarTower F[X] W₂.CoordinateRing W₁.FunctionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  let polyIntermediateRingAlgebra : Algebra F[X] φ.intermediateRing :=
    Algebra.restrictScalars F[X] W₂.CoordinateRing φ.intermediateRing
  let _ : SMul F[X] φ.intermediateRing := polyIntermediateRingAlgebra.toSMul
  let _ : Algebra F[X] φ.intermediateRing := polyIntermediateRingAlgebra
  have : IsScalarTower F[X] W₂.CoordinateRing φ.intermediateRing :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F[X] φ.intermediateRing W₁.FunctionField :=
    .of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply F[X] W₂.CoordinateRing W₁.FunctionField,
        IsScalarTower.algebraMap_apply F[X] W₂.CoordinateRing φ.intermediateRing,
        IsScalarTower.algebraMap_apply W₂.CoordinateRing φ.intermediateRing W₁.FunctionField]
  let fractionFunctionFieldAlgebra : Algebra (FractionRing F[X]) W₁.FunctionField :=
    Algebra.restrictScalars (FractionRing F[X]) W₂.FunctionField W₁.FunctionField
  let _ : SMul (FractionRing F[X]) W₁.FunctionField :=
    fractionFunctionFieldAlgebra.toSMul
  let _ : Algebra (FractionRing F[X]) W₁.FunctionField := fractionFunctionFieldAlgebra
  have : IsScalarTower (FractionRing F[X]) W₂.FunctionField W₁.FunctionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F[X] (FractionRing F[X]) W₁.FunctionField :=
    .of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply F[X] W₂.CoordinateRing W₁.FunctionField,
        IsScalarTower.algebraMap_apply W₂.CoordinateRing W₂.FunctionField W₁.FunctionField,
        ← IsScalarTower.algebraMap_apply F[X] W₂.CoordinateRing W₂.FunctionField,
        IsScalarTower.algebraMap_apply F[X] (FractionRing F[X]) W₂.FunctionField,
        IsScalarTower.algebraMap_apply (FractionRing F[X]) W₂.FunctionField W₁.FunctionField]
  have : FiniteDimensional W₂.FunctionField W₁.FunctionField :=
    φ.finiteDimensional_functionField (φ.algebraMap_functionField_eq_fieldPullback h)
  have : FiniteDimensional (FractionRing F[X]) W₁.FunctionField :=
    FiniteDimensional.trans (FractionRing F[X]) W₂.FunctionField W₁.FunctionField
  have : IsIntegralClosure φ.intermediateRing W₂.CoordinateRing W₁.FunctionField :=
    φ.isIntegralClosure_intermediateRing h
  have : IsIntegralClosure φ.intermediateRing F[X] W₁.FunctionField :=
    TauCeti.IsIntegralClosure.tower_bot (A := W₂.CoordinateRing)
  have : Module.Finite F[X] φ.intermediateRing :=
    TauCeti.IsIntegralClosure.finite_polynomial F (FractionRing F[X]) W₁.FunctionField
      φ.intermediateRing
  exact Module.Finite.of_restrictScalars_finite F[X] W₂.CoordinateRing φ.intermediateRing
end Isogeny
end TauCeti
end
end

-- TauCeti.Compat.B_Separable
section
section
open Ideal
namespace Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
theorem ramificationIdx_eq_one_iff_of_hasSeparableResidueFieldsAt (q : Ideal S) [q.IsPrime]
    [Algebra.EssFiniteType R S] [Algebra.HasSeparableResidueFieldsAt R S (q.under R)] :
    q.ramificationIdx R = 1 ↔ Algebra.IsUnramifiedAt R q := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ramificationIdx_eq_one q R⟩
  rw [ramificationIdx_def, ENat.toNat_eq_iff_eq_natCast, Nat.cast_one, Module.length_eq_one_iff,
    isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def, IsLocalRing.isMaximal_iff] at h
  let p := q.under R
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  have := Algebra.EssFiniteType.of_comp R Rp Sq
  suffices Algebra.FormallyUnramified Rp Sq from Algebra.FormallyUnramified.comp R Rp Sq
  rw [Algebra.FormallyUnramified.iff_map_maximalIdeal_eq,
    ← Localization.AtPrime.map_eq_maximalIdeal, map_map, ← IsScalarTower.algebraMap_eq]
  exact ⟨Algebra.HasSeparableResidueFieldsAt.isSeparable' q, h⟩
end Ideal
end
end

-- TauCeti.NumberTheory.RamificationInertia.Tower
section
section
open Ideal Module
namespace TauCeti.RamificationInertia
section Bounds
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Flat R S]
theorem ncard_primesOver_le_finrank (p : Ideal R) [p.IsPrime] :
    (p.primesOver S).ncard ≤ finrank R S := by
  have : Fintype (p.primesOver S) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones,
    ← Ideal.sum_ramification_inertia_eq_finrank p S]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have : q.1.IsPrime := q.2.1
  exact Nat.succ_le_of_lt (Nat.mul_pos (q.1.ramificationIdx_pos R) (q.1.inertiaDeg_pos R))
variable (R) in
theorem ramificationIdx_mul_inertiaDeg_le_finrank (q : Ideal S) [q.IsPrime] :
    q.ramificationIdx R * q.inertiaDeg R ≤ finrank R S := by
  have : Fintype ((q.under R).primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (q.under R)).fintype
  rw [← Ideal.sum_ramification_inertia_eq_finrank (q.under R) S]
  exact Finset.single_le_sum (f := fun Q : (q.under R).primesOver S ↦
    Q.1.ramificationIdx R * Q.1.inertiaDeg R) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ ⟨q, inferInstance, inferInstance⟩)
variable (R) in
theorem ramificationIdx_le_finrank (q : Ideal S) [q.IsPrime] :
    q.ramificationIdx R ≤ finrank R S :=
  (Nat.le_mul_of_pos_right _ (q.inertiaDeg_pos R)).trans
    (ramificationIdx_mul_inertiaDeg_le_finrank R q)
end Bounds
section Tower
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] [Module.Finite R S] [Module.Flat S T]
theorem ramificationIdx_eq_one_iff_ramificationIdx_eq (q : Ideal S) (r : Ideal T)
    [q.IsPrime] [r.LiesOver q] :
    r.ramificationIdx S = 1 ↔ r.ramificationIdx R = q.ramificationIdx R := by
  rw [Ideal.ramificationIdx_tower (R := R) q r, Nat.mul_eq_left (q.ramificationIdx_pos R).ne']
theorem isUnramifiedIn_of_forall_eq_ramificationIdx [Algebra.EssFiniteType S T] (q : Ideal S)
    [q.IsPrime] [Algebra.HasSeparableResidueFieldsAt S T q]
    (h : ∀ (r : Ideal T) [r.IsPrime], r.LiesOver q →
      r.ramificationIdx R = q.ramificationIdx R) : Algebra.IsUnramifiedIn T q := by
  intro r _ hr
  have he := (ramificationIdx_eq_one_iff_ramificationIdx_eq q r).mpr (h r hr)
  obtain ⟨rfl⟩ := hr
  exact (Ideal.ramificationIdx_eq_one_iff_of_hasSeparableResidueFieldsAt _).mp he
theorem isUnramifiedIn_of_forall_ramificationIdx_le [Module.Finite S T] (q : Ideal S)
    [q.IsPrime] [Algebra.HasSeparableResidueFieldsAt S T q]
    (h : ∀ (r : Ideal T) [r.IsPrime], r.LiesOver q →
      r.ramificationIdx R ≤ q.ramificationIdx R) : Algebra.IsUnramifiedIn T q := by
  have := Module.Finite.trans (R := R) S T
  refine isUnramifiedIn_of_forall_eq_ramificationIdx (R := R) q fun r _ hr ↦ ?_
  exact (h r hr).antisymm (Ideal.ramificationIdx_below_le (R := R) q r)
theorem isUnramifiedIn_of_finrank_le_of_under_ramificationIdx_eq_one [Module.Finite S T]
    {U : Type*} [CommRing U] [IsDomain U] [Algebra R U] [Algebra U T] [IsScalarTower R U T]
    [Module.Finite U T] [Module.Flat U T] (q : Ideal S) [q.IsPrime]
    [Algebra.HasSeparableResidueFieldsAt S T q] (hrank : finrank U T ≤ q.ramificationIdx R)
    (hunr : ∀ (r : Ideal T) [r.IsPrime], r.LiesOver q →
      (r.under U).ramificationIdx R = 1) : Algebra.IsUnramifiedIn T q := by
  refine isUnramifiedIn_of_forall_ramificationIdx_le (R := R) q fun r _ hr ↦ ?_
  calc
    r.ramificationIdx R = (r.under U).ramificationIdx R * r.ramificationIdx U :=
      Ideal.ramificationIdx_tower (R := R) (r.under U) r
    _ = r.ramificationIdx U := by rw [hunr r hr, one_mul]
    _ ≤ finrank U T := ramificationIdx_le_finrank U r
    _ ≤ q.ramificationIdx R := hrank
end Tower
section Descent
variable {A R S : Type*} [CommRing A] [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDomain S]
  [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S] [Algebra.IsIntegral R S]
  [Module.IsTorsionFree R S] [Algebra.EssFiniteType A R] [Algebra.EssFiniteType A S]
theorem isUnramifiedAt_of_isUnramifiedIn {I : Ideal A} (hur : Algebra.IsUnramifiedIn S I)
    (𝔮 : Ideal R) [𝔮.IsPrime] [𝔮.LiesOver I] :
    Algebra.IsUnramifiedAt A 𝔮 := by
  obtain ⟨P, _, _⟩ := (inferInstance : Nonempty (𝔮.primesOver S))
  have : Algebra.IsUnramifiedAt A P := hur P ‹_› (.trans P 𝔮 I)
  exact .of_liesOver A 𝔮 P
end Descent
end TauCeti.RamificationInertia
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Rank
section
section
namespace TauCeti
namespace Isogeny
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
instance isFractionRing_intermediateRing (φ : Isogeny W₁ W₂) :
    IsFractionRing φ.intermediateRing W₁.FunctionField := by
  let _ := φ.pullback.toRingHom.toAlgebra
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  let _ := φ.pullbackToIntermediateRing.toAlgebra
  have h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x :=
    φ.pullback.algebraMap_toAlgebra_apply
  have : IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [h, φ.fieldPullback.algebraMap_toAlgebra_apply, fieldPullback_algebraMap]
  have : IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField :=
    φ.isScalarTower_intermediateRing rfl h
  have := φ.isIntegralClosure_intermediateRing h
  have := φ.finiteDimensional_functionField (φ.algebraMap_functionField_eq_fieldPullback h)
  exact IsIntegralClosure.isFractionRing_of_finite_extension W₂.CoordinateRing W₂.FunctionField
    W₁.FunctionField φ.intermediateRing
theorem finrank_intermediateRing_eq_degree (φ : Isogeny W₁ W₂)
    [Algebra W₂.CoordinateRing W₁.FunctionField]
    [Algebra W₂.FunctionField W₁.FunctionField]
    [IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField]
    [Algebra W₂.CoordinateRing φ.intermediateRing]
    [IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField]
    (h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x) :
    Module.finrank W₂.CoordinateRing φ.intermediateRing = φ.degree := by
  rw [φ.degree_eq_finrank (φ.algebraMap_functionField_eq_fieldPullback h)]
  exact (IsFractionRing.finrank_eq W₂.CoordinateRing W₂.FunctionField φ.intermediateRing
    W₁.FunctionField).symm
theorem moduleProjective_intermediateRing (φ : Isogeny W₁ W₂)
    [IsDedekindDomain W₂.CoordinateRing]
    [Algebra W₂.CoordinateRing W₁.FunctionField]
    [Algebra W₂.CoordinateRing φ.intermediateRing]
    [IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField]
    [Module.Finite W₂.CoordinateRing φ.intermediateRing]
    (h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x) :
    Module.Projective W₂.CoordinateRing φ.intermediateRing := by
  have : Module.IsTorsionFree W₂.CoordinateRing φ.intermediateRing :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr <| Function.Injective.of_comp
      (f := algebraMap φ.intermediateRing W₁.FunctionField) fun a b hab ↦ φ.pullback_injective <| by
        rw [← h a, ← h b]
        simpa only [Function.comp_apply, IsScalarTower.algebraMap_apply W₂.CoordinateRing
          φ.intermediateRing W₁.FunctionField] using hab
  have : Module.FinitePresentation W₂.CoordinateRing φ.intermediateRing :=
    Module.finitePresentation_of_finite _ _
  exact Module.Flat.projective_of_finitePresentation
theorem sum_ramificationIdx_mul_inertiaDeg_eq_degree (φ : Isogeny W₁ W₂)
    [Algebra W₂.CoordinateRing W₁.FunctionField]
    [Algebra W₂.FunctionField W₁.FunctionField]
    [IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField]
    [Algebra W₂.CoordinateRing φ.intermediateRing]
    [IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField]
    [Module.Finite W₂.CoordinateRing φ.intermediateRing]
    [Module.Flat W₂.CoordinateRing φ.intermediateRing]
    (h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x)
    (p : Ideal W₂.CoordinateRing) [p.IsPrime]
    [Fintype (p.primesOver φ.intermediateRing)] :
    ∑ q : p.primesOver φ.intermediateRing,
        q.1.ramificationIdx W₂.CoordinateRing * q.1.inertiaDeg W₂.CoordinateRing = φ.degree := by
  rw [Ideal.sum_ramification_inertia_eq_finrank, φ.finrank_intermediateRing_eq_degree h]
theorem ncard_primesOver_le_degree (φ : Isogeny W₁ W₂)
    [Algebra W₂.CoordinateRing W₁.FunctionField]
    [Algebra W₂.FunctionField W₁.FunctionField]
    [IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField]
    [Algebra W₂.CoordinateRing φ.intermediateRing]
    [IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField]
    [Module.Finite W₂.CoordinateRing φ.intermediateRing]
    [Module.Flat W₂.CoordinateRing φ.intermediateRing]
    (h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x)
    (p : Ideal W₂.CoordinateRing) [p.IsPrime] :
    (p.primesOver φ.intermediateRing).ncard ≤ φ.degree := by
  exact (RamificationInertia.ncard_primesOver_le_finrank p).trans_eq
    (φ.finrank_intermediateRing_eq_degree h)
end Isogeny
end TauCeti
end
end

-- TauCeti.RingTheory.ClassGroup.RelNorm
section
section
open scoped nonZeroDivisors
variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
variable (R) in
noncomputable def Ideal.relNorm0 : (Ideal S)⁰ →* (Ideal R)⁰ :=
  ((Ideal.relNorm R).toMonoidHom.domRestrict (Ideal S)⁰).codRestrict (Ideal R)⁰ fun I =>
    mem_nonZeroDivisors_iff_ne_zero.mpr <|
      Ideal.relNorm_eq_bot_iff.not.mpr <| mem_nonZeroDivisors_iff_ne_zero.mp I.2
@[simp]
theorem Ideal.coe_relNorm0 (I : (Ideal S)⁰) :
    (Ideal.relNorm0 R I : Ideal R) = Ideal.relNorm R (I : Ideal S) :=
  (rfl)
@[simp]
theorem Ideal.relNorm0_extendedIdeal (I : (Ideal R)⁰) :
    Ideal.relNorm0 R (ClassGroup.extendedIdeal R S I) = I ^ Module.finrank R S :=
  Subtype.ext <| by simpa using Ideal.relNorm_algebraMap S (I : Ideal R)
namespace ClassGroup
private theorem mk0_relNorm0_eq_of_mk0_eq {I J : (Ideal S)⁰}
    (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ClassGroup.mk0 (Ideal.relNorm0 R I) = ClassGroup.mk0 (Ideal.relNorm0 R J) := by
  have hn {x : S} (hx : x ≠ 0) : Algebra.intNorm R S x ≠ 0 := by
    simpa only [Ideal.relNorm_singleton, Ideal.span_singleton_eq_bot] using
      Ideal.relNorm_eq_bot_iff (R := R).not.mpr (Ideal.span_singleton_eq_bot.not.mpr hx)
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨_, _, hn hx, hn hy, ?_⟩
  rw [Ideal.coe_relNorm0, Ideal.coe_relNorm0, ← Ideal.relNorm_singleton, ← Ideal.relNorm_singleton,
    ← map_mul, ← map_mul, hxy]
variable (R) in
noncomputable def relNorm : ClassGroup S →* ClassGroup R :=
  ((Con.ker (ClassGroup.mk0 (R := S))).lift ((ClassGroup.mk0 (R := R)).comp (Ideal.relNorm0 R))
      fun _ _ h => Con.ker_apply.mpr <| mk0_relNorm0_eq_of_mk0_eq <| Con.ker_apply.mp h).comp
    (Con.quotientKerEquivOfSurjective _ ClassGroup.mk0_surjective).symm.toMonoidHom
@[simp]
theorem relNorm_mk0 (I : (Ideal S)⁰) :
    relNorm R (ClassGroup.mk0 I) = ClassGroup.mk0 (Ideal.relNorm0 R I) := by
  have h : (Con.quotientKerEquivOfSurjective _ ClassGroup.mk0_surjective).symm
      (ClassGroup.mk0 (R := S) I) = (I : (Con.ker (ClassGroup.mk0 (R := S))).Quotient) :=
    (MulEquiv.symm_apply_eq _).mpr (Con.kerLift_mk (f := ClassGroup.mk0) I).symm
  rw [relNorm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, Con.lift_coe,
    MonoidHom.comp_apply]
@[simp]
theorem relNorm_extendedHom (c : ClassGroup R) :
    relNorm R (ClassGroup.extendedHom R S c) = c ^ Module.finrank R S := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [ClassGroup.extendedHom_mk0, relNorm_mk0, Ideal.relNorm0_extendedIdeal, map_pow]
theorem relNorm_comp_extendedHom :
    (relNorm R).comp (ClassGroup.extendedHom R S) = powMonoidHom (Module.finrank R S) := by
  ext c
  rw [MonoidHom.comp_apply, powMonoidHom_apply, relNorm_extendedHom]
end ClassGroup
end
end

-- TauCeti.RingTheory.ClassGroup.ExtendedRelNorm
section
section
open scoped nonZeroDivisors
namespace ClassGroup
variable (A M R : Type*) [CommRing A] [CommRing M] [CommRing R]
  [IsDedekindDomain M] [IsDedekindDomain R] [Algebra A M] [Module.IsTorsionFree A M]
  [Algebra R M] [Module.Finite R M] [Module.IsTorsionFree R M]
section IsDomain
variable [IsDomain A]
noncomputable def extendedRelNormHom : ClassGroup A →* ClassGroup R :=
  (relNorm R).comp (extendedHom A M)
theorem extendedRelNormHom_apply (x : ClassGroup A) :
    extendedRelNormHom A M R x = relNorm R (extendedHom A M x) := by
  rw [extendedRelNormHom, MonoidHom.comp_apply]
end IsDomain
section IsDedekindDomain
variable [IsDedekindDomain A]
@[simp]
theorem extendedRelNormHom_mk0 (I : (Ideal A)⁰) :
    extendedRelNormHom A M R (ClassGroup.mk0 I) =
      ClassGroup.mk0 (Ideal.relNorm0 R (extendedIdeal A M I)) := by
  rw [extendedRelNormHom, MonoidHom.comp_apply, extendedHom_mk0, relNorm_mk0]
end IsDedekindDomain
end ClassGroup
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PushClass
section
section
namespace TauCeti
namespace Isogeny
open scoped nonZeroDivisors
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
section PushClass
variable (φ : Isogeny W₁ W₂) [IsIntegrallyClosed W₂.CoordinateRing]
noncomputable def pushClassMonoidHom :
    ClassGroup W₁.CoordinateRing →* ClassGroup W₂.CoordinateRing :=
  haveI := WeierstrassCurve.Affine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed W₂
  letI : Algebra W₂.CoordinateRing W₁.FunctionField := φ.pullback.toRingHom.toAlgebra
  letI : Algebra W₂.FunctionField W₁.FunctionField := φ.fieldPullback.toRingHom.toAlgebra
  haveI : IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField :=
    .of_algebraMap_eq fun x ↦ (φ.fieldPullback_algebraMap x).symm
  letI : Algebra W₁.CoordinateRing φ.intermediateRing := φ.toIntermediateRing.toAlgebra
  letI : Algebra W₂.CoordinateRing φ.intermediateRing := φ.pullbackToIntermediateRing.toAlgebra
  haveI : IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField :=
    φ.isScalarTower_intermediateRing rfl fun _ ↦ rfl
  haveI := φ.isDedekindDomain_intermediateRing fun _ ↦ rfl
  have : Module.Finite W₂.CoordinateRing φ.intermediateRing :=
    φ.moduleFinite_intermediateRing fun _ ↦ rfl
  haveI : Module.IsTorsionFree W₁.CoordinateRing φ.intermediateRing :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr φ.toIntermediateRing_injective
  haveI : Module.IsTorsionFree W₂.CoordinateRing φ.intermediateRing :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr φ.pullbackToIntermediateRing_injective
  ClassGroup.extendedRelNormHom W₁.CoordinateRing φ.intermediateRing W₂.CoordinateRing
@[simp]
theorem pushClassMonoidHom_mk0 [IsIntegrallyClosed W₁.CoordinateRing]
    (I : (Ideal W₁.CoordinateRing)⁰) :
    haveI := WeierstrassCurve.Affine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed W₁
    haveI := WeierstrassCurve.Affine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed W₂
    letI : Algebra W₂.CoordinateRing W₁.FunctionField := φ.pullback.toRingHom.toAlgebra
    letI : Algebra W₂.FunctionField W₁.FunctionField := φ.fieldPullback.toRingHom.toAlgebra
    haveI : IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField :=
      .of_algebraMap_eq fun x ↦ (φ.fieldPullback_algebraMap x).symm
    letI : Algebra W₁.CoordinateRing φ.intermediateRing := φ.toIntermediateRing.toAlgebra
    letI : Algebra W₂.CoordinateRing φ.intermediateRing := φ.pullbackToIntermediateRing.toAlgebra
    haveI : IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField :=
      φ.isScalarTower_intermediateRing rfl fun _ ↦ rfl
    haveI := φ.isDedekindDomain_intermediateRing fun _ ↦ rfl
    haveI : Module.Finite W₂.CoordinateRing φ.intermediateRing :=
      φ.moduleFinite_intermediateRing fun _ ↦ rfl
    haveI : Module.IsTorsionFree W₁.CoordinateRing φ.intermediateRing :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr φ.toIntermediateRing_injective
    haveI : Module.IsTorsionFree W₂.CoordinateRing φ.intermediateRing :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr φ.pullbackToIntermediateRing_injective
    φ.pushClassMonoidHom (ClassGroup.mk0 I) =
      ClassGroup.mk0 (Ideal.relNorm0 W₂.CoordinateRing
        (ClassGroup.extendedIdeal W₁.CoordinateRing φ.intermediateRing I)) := by
  have := WeierstrassCurve.Affine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed W₁
  have := WeierstrassCurve.Affine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed W₂
  let _ : Algebra W₂.CoordinateRing W₁.FunctionField := φ.pullback.toRingHom.toAlgebra
  let _ : Algebra W₂.FunctionField W₁.FunctionField := φ.fieldPullback.toRingHom.toAlgebra
  have : IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField :=
    .of_algebraMap_eq fun x ↦ (φ.fieldPullback_algebraMap x).symm
  let _ : Algebra W₁.CoordinateRing φ.intermediateRing := φ.toIntermediateRing.toAlgebra
  let _ : Algebra W₂.CoordinateRing φ.intermediateRing := φ.pullbackToIntermediateRing.toAlgebra
  have : IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField :=
    φ.isScalarTower_intermediateRing rfl fun _ ↦ rfl
  have := φ.isDedekindDomain_intermediateRing fun _ ↦ rfl
  have : Module.Finite W₂.CoordinateRing φ.intermediateRing :=
    φ.moduleFinite_intermediateRing fun _ ↦ rfl
  have : Module.IsTorsionFree W₁.CoordinateRing φ.intermediateRing :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr φ.toIntermediateRing_injective
  have : Module.IsTorsionFree W₂.CoordinateRing φ.intermediateRing :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr φ.pullbackToIntermediateRing_injective
  exact ClassGroup.extendedRelNormHom_mk0 _ _ _ I
theorem pushClassMonoidHom_mk0_eq_one_of_map_eq_top [IsIntegrallyClosed W₁.CoordinateRing]
    (I : (Ideal W₁.CoordinateRing)⁰)
    (hI : (I : Ideal W₁.CoordinateRing).map φ.toIntermediateRing = ⊤) :
    haveI := WeierstrassCurve.Affine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed W₁
    φ.pushClassMonoidHom (ClassGroup.mk0 I) = 1 := by
  have := WeierstrassCurve.Affine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed W₁
  have := WeierstrassCurve.Affine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed W₂
  let _ : Algebra W₂.CoordinateRing W₁.FunctionField := φ.pullback.toRingHom.toAlgebra
  let _ : Algebra W₂.FunctionField W₁.FunctionField := φ.fieldPullback.toRingHom.toAlgebra
  have : IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField :=
    .of_algebraMap_eq fun x ↦ (φ.fieldPullback_algebraMap x).symm
  let _ : Algebra W₁.CoordinateRing φ.intermediateRing := φ.toIntermediateRing.toAlgebra
  let _ : Algebra W₂.CoordinateRing φ.intermediateRing := φ.pullbackToIntermediateRing.toAlgebra
  have : IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField :=
    φ.isScalarTower_intermediateRing rfl fun _ ↦ rfl
  have := φ.isDedekindDomain_intermediateRing fun _ ↦ rfl
  have : Module.Finite W₂.CoordinateRing φ.intermediateRing :=
    φ.moduleFinite_intermediateRing fun _ ↦ rfl
  have : Module.IsTorsionFree W₁.CoordinateRing φ.intermediateRing :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr φ.toIntermediateRing_injective
  have : Module.IsTorsionFree W₂.CoordinateRing φ.intermediateRing :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr φ.pullbackToIntermediateRing_injective
  rw [pushClassMonoidHom_mk0]
  have hnorm : Ideal.relNorm0 W₂.CoordinateRing
      (ClassGroup.extendedIdeal W₁.CoordinateRing φ.intermediateRing I) = 1 := by
    refine Subtype.ext ?_
    rw [Ideal.coe_relNorm0, Submonoid.coe_one, Ideal.one_eq_top]
    simp only [RingHom.algebraMap_toAlgebra, hI, Ideal.relNorm_top]
  rw [hnorm, map_one]
theorem pushClassMonoidHom_apply (c : ClassGroup W₁.CoordinateRing) :
    haveI := WeierstrassCurve.Affine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed W₂
    letI : Algebra W₂.CoordinateRing W₁.FunctionField := φ.pullback.toRingHom.toAlgebra
    letI : Algebra W₂.FunctionField W₁.FunctionField := φ.fieldPullback.toRingHom.toAlgebra
    haveI : IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField :=
      .of_algebraMap_eq fun x ↦ (φ.fieldPullback_algebraMap x).symm
    letI : Algebra W₁.CoordinateRing φ.intermediateRing := φ.toIntermediateRing.toAlgebra
    letI : Algebra W₂.CoordinateRing φ.intermediateRing := φ.pullbackToIntermediateRing.toAlgebra
    haveI : IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField :=
      φ.isScalarTower_intermediateRing rfl fun _ ↦ rfl
    haveI := φ.isDedekindDomain_intermediateRing fun _ ↦ rfl
    haveI : Module.Finite W₂.CoordinateRing φ.intermediateRing :=
      φ.moduleFinite_intermediateRing fun _ ↦ rfl
    haveI : Module.IsTorsionFree W₁.CoordinateRing φ.intermediateRing :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr φ.toIntermediateRing_injective
    haveI : Module.IsTorsionFree W₂.CoordinateRing φ.intermediateRing :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr φ.pullbackToIntermediateRing_injective
    φ.pushClassMonoidHom c =
      ClassGroup.relNorm W₂.CoordinateRing
        (ClassGroup.extendedHom W₁.CoordinateRing φ.intermediateRing c) := by
  have := WeierstrassCurve.Affine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed W₂
  let _ : Algebra W₂.CoordinateRing W₁.FunctionField := φ.pullback.toRingHom.toAlgebra
  let _ : Algebra W₂.FunctionField W₁.FunctionField := φ.fieldPullback.toRingHom.toAlgebra
  have : IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField :=
    .of_algebraMap_eq fun x ↦ (φ.fieldPullback_algebraMap x).symm
  let _ : Algebra W₁.CoordinateRing φ.intermediateRing := φ.toIntermediateRing.toAlgebra
  let _ : Algebra W₂.CoordinateRing φ.intermediateRing := φ.pullbackToIntermediateRing.toAlgebra
  have : IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField :=
    φ.isScalarTower_intermediateRing rfl fun _ ↦ rfl
  have := φ.isDedekindDomain_intermediateRing fun _ ↦ rfl
  have : Module.Finite W₂.CoordinateRing φ.intermediateRing :=
    φ.moduleFinite_intermediateRing fun _ ↦ rfl
  have : Module.IsTorsionFree W₁.CoordinateRing φ.intermediateRing :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr φ.toIntermediateRing_injective
  have : Module.IsTorsionFree W₂.CoordinateRing φ.intermediateRing :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr φ.pullbackToIntermediateRing_injective
  exact ClassGroup.extendedRelNormHom_apply _ _ _ c
noncomputable def pushClass :
    Additive (ClassGroup W₁.CoordinateRing) →+ Additive (ClassGroup W₂.CoordinateRing) :=
  MonoidHom.toAdditive φ.pushClassMonoidHom
@[simp]
theorem pushClass_apply (x : Additive (ClassGroup W₁.CoordinateRing)) :
    φ.pushClass x = Additive.ofMul (φ.pushClassMonoidHom x.toMul) :=
  (rfl)
@[simp]
theorem pushClassMonoidHom_id (W : WeierstrassCurve.Affine F)
    [IsIntegrallyClosed W.CoordinateRing] :
    (Isogeny.id W).pushClassMonoidHom = MonoidHom.id (ClassGroup W.CoordinateRing) := by
  have := WeierstrassCurve.Affine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed W
  let _ := (Isogeny.id W).toIntermediateRing.toAlgebra
  have : IsScalarTower W.CoordinateRing (Isogeny.id W).intermediateRing W.FunctionField :=
    (Isogeny.id W).isScalarTower_intermediateRing
      (congrArg RingHom.toAlgebra (id_pullbackToIntermediateRing W)).symm
      (id_algebraMap_eq_pullback W)
  have : IsDedekindDomain (Isogeny.id W).intermediateRing :=
    (Isogeny.id W).isDedekindDomain_intermediateRing (id_algebraMap_eq_pullback W)
  have : Module.Finite W.CoordinateRing (Isogeny.id W).intermediateRing :=
    (Isogeny.id W).moduleFinite_intermediateRing (id_algebraMap_eq_pullback W)
  have : Module.IsTorsionFree W.CoordinateRing (Isogeny.id W).intermediateRing :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (toIntermediateRing_injective _)
  refine MonoidHom.ext fun c ↦ ?_
  have key : ClassGroup.relNorm W.CoordinateRing
      (ClassGroup.extendedHom W.CoordinateRing (Isogeny.id W).intermediateRing c) = c := by
    rw [ClassGroup.relNorm_extendedHom,
      (id W).finrank_intermediateRing_eq_degree (id_algebraMap_eq_pullback W), degree_id, pow_one]
  rw [pushClassMonoidHom_apply, MonoidHom.id_apply]
  convert key using 3
  exact congrArg RingHom.toAlgebra (id_pullbackToIntermediateRing W)
@[simp]
theorem pushClass_id (W : WeierstrassCurve.Affine F) [IsIntegrallyClosed W.CoordinateRing] :
    (Isogeny.id W).pushClass = AddMonoidHom.id (Additive (ClassGroup W.CoordinateRing)) := by
  refine AddMonoidHom.ext fun c ↦ ?_
  rw [pushClass_apply, pushClassMonoidHom_id, MonoidHom.id_apply, AddMonoidHom.id_apply]
  exact ofMul_toMul c
end PushClass
end Isogeny
end TauCeti
end
end

-- TauCeti.RingTheory.DedekindDomain.Overring
section
section
namespace Subalgebra
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K]
  [Algebra A K] [IsFractionRing A K]
theorem isIntegrallyClosed_overring (C : Subalgebra A K) : IsIntegrallyClosed C := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro q _ hq
  let p : Ideal A := q.comap (algebraMap A C)
  have p_prime : p.IsPrime := hq.isPrime.comap (algebraMap A C)
  let S : Subalgebra C K := Localization.subalgebra.ofField K q.primeCompl
    q.primeCompl_le_nonZeroDivisors
  let T : Subalgebra A K := Localization.subalgebra.ofField K p.primeCompl
    p.primeCompl_le_nonZeroDivisors
  have hTS : T.toSubring ≤ S.toSubring := by
    rintro x ⟨a, s, hs, rfl⟩
    refine ⟨algebraMap A C a, algebraMap A C s, ?_, ?_⟩
    · simpa [p] using hs
    · rw [IsScalarTower.algebraMap_apply A C K, IsScalarTower.algebraMap_apply A C K]
  have key : ∀ V : ValuationSubring K, V.toSubring = S.toSubring → IsIntegrallyClosed S := by
    intro V hV
    have : IsIntegrallyClosed V := inferInstance
    exact this.of_equiv (RingEquiv.subringCongr hV)
  by_cases hp : p = ⊥
  · have hall : ∀ x : K, x ∈ S := fun x ↦ hTS <| by
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective A x
      exact ⟨a, b, by simpa [p, hp, Ideal.primeCompl_bot] using nonZeroDivisors.ne_zero hb,
        by simpa [div_eq_mul_inv] using hab.symm⟩
    exact (key ⊤ (by ext x; simpa using hall x)).of_equiv
      (IsLocalization.algEquiv q.primeCompl S (Localization.AtPrime q)).toRingEquiv
  · exact (key (ValuationSubring.ofLE (valuationSubringAtPrime K ⟨p, p_prime, hp⟩)
      S.toSubring hTS) rfl).of_equiv
      (IsLocalization.algEquiv q.primeCompl S (Localization.AtPrime q)).toRingEquiv
end Subalgebra
namespace IsDedekindDomain.HeightOneSpectrum
variable {A K B : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K] [CommRing B] [Algebra A B] [Algebra B K] [IsScalarTower A B K]
theorem map_asIdeal_eq_top_of_one_lt_valuation [FaithfulSMul B K] (v : HeightOneSpectrum A)
    {b : B} (hb : 1 < v.valuation K (algebraMap B K b)) :
    v.asIdeal.map (algebraMap A B) = ⊤ := by
  have hb0 : algebraMap B K b ≠ 0 := by
    rintro h
    rw [h, map_zero] at hb
    exact not_lt_of_ge zero_le hb
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (algebraMap B K b)⁻¹ <| by
    rw [map_inv₀]
    exact (inv_lt_one_of_one_lt₀ hb).le
  have hn : n ∈ v.asIdeal := by
    have hlt : v.valuation K (algebraMap A K n) < 1 := by
      rw [← hnd, map_mul, v.valuation_eq_one_iff_notMem.mpr d.2, mul_one, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hb
    exact (v.valuation_lt_one_iff_mem (K := K) n).mp hlt
  have hd : algebraMap A B d = b * algebraMap A B n := by
    apply FaithfulSMul.algebraMap_injective B K
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← hnd,
      ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
  obtain ⟨y, i, hi, hyi⟩ := v.isMaximal.exists_inv d.2
  rw [Ideal.eq_top_iff_one, ← map_one (algebraMap A B), ← hyi, map_add, map_mul, hd]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
    (Ideal.mem_map_of_mem _ hn))) (Ideal.mem_map_of_mem _ hi)
theorem map_asIdeal_eq_asIdeal_of_valuation_eq [IsDedekindDomain B] [IsFractionRing B K]
    (v : HeightOneSpectrum A) (𝔓 : HeightOneSpectrum B) (h : 𝔓.valuation K = v.valuation K) :
    v.asIdeal.map (algebraMap A B) = 𝔓.asIdeal := by
  set I := v.asIdeal.map (algebraMap A B)
  have hval (a : A) : 𝔓.valuation K (algebraMap B K (algebraMap A B a)) =
      v.valuation K (algebraMap A K a) := by
    rw [← IsScalarTower.algebraMap_apply, h]
  have hinj : Function.Injective (algebraMap A B) := fun a a' haa' ↦
    IsFractionRing.injective A K <| by
      rw [IsScalarTower.algebraMap_apply A B K, IsScalarTower.algebraMap_apply A B K, haa']
  have hle : I ≤ 𝔓.asIdeal := Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
    rw [Ideal.mem_comap, ← 𝔓.valuation_lt_one_iff_mem (K := K), hval]
    exact (v.valuation_lt_one_iff_mem (K := K) a).mpr ha
  have hI0 : I ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr v.ne_bot
  have huniq (M : Ideal B) (hM : M.IsMaximal) (hIM : I ≤ M) : M = 𝔓.asIdeal := by
    let Q : HeightOneSpectrum B :=
      ⟨M, hM.isPrime, fun hM0 ↦ hI0 (le_bot_iff.mp (hM0 ▸ hIM))⟩
    have hQ : v.valuation K = Q.valuation K := by
      refine Valuation.eq_valuation_of_forall_mem_asIdeal_iff (Q.valuation_surjective K)
        (fun a ↦ ?_) (fun a ↦ ?_)
      · rw [IsScalarTower.algebraMap_apply A B K]
        exact Q.valuation_le_one _
      · rw [IsScalarTower.algebraMap_apply A B K, Q.valuation_lt_one_iff_mem]
        refine ⟨fun ha ↦ hIM (Ideal.mem_map_of_mem _ ha), fun ha ↦ ?_⟩
        have hvle : v.asIdeal ≤ M.comap (algebraMap A B) := fun a' ha' ↦
          hIM (Ideal.mem_map_of_mem _ ha')
        exact v.isMaximal.eq_of_le (Ideal.IsPrime.comap _).ne_top hvle ▸ ha
    exact congrArg HeightOneSpectrum.asIdeal (valuation_injective (K := K) (hQ.symm.trans h.symm))
  obtain ⟨Q, hPQ, hIQ⟩ := Ideal.eq_prime_pow_mul_coprime hI0 𝔓.asIdeal
  have hQtop : Q = ⊤ := by
    by_contra hQ
    obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q hQ
    rw [huniq M hM (hIQ ▸ Ideal.mul_le_right.trans hQM)] at hQM
    exact 𝔓.isMaximal.ne_top (top_le_iff.mp (hPQ ▸ sup_le le_rfl hQM))
  rw [hQtop, Ideal.mul_top] at hIQ
  set c := Multiset.count 𝔓.asIdeal (UniqueFactorizationMonoid.normalizedFactors I)
  obtain ⟨t, ht⟩ := v.intValuation_exists_uniformizer
  have htI : algebraMap A B t ∈ 𝔓.asIdeal ^ c := hIQ ▸ Ideal.mem_map_of_mem _
    ((v.intValuation_lt_one_iff_mem t).mp (by rw [ht]; decide))
  have htP : 𝔓.intValuation (algebraMap A B t) = WithZero.exp (-1 : ℤ) := by
    rw [← valuation_of_algebraMap (K := K), hval, valuation_of_algebraMap, ht]
  have hc : c = 1 := by
    rcases Nat.lt_trichotomy c 1 with hc | hc | hc
    · rw [Nat.lt_one_iff.mp hc, pow_zero, Ideal.one_eq_top] at hIQ
      exact absurd (top_le_iff.mp (hIQ ▸ hle)) 𝔓.isMaximal.ne_top
    · exact hc
    · have := (𝔓.intValuation_le_pow_iff_mem _ c).mpr htI
      rw [htP, WithZero.exp_le_exp] at this
      omega
  rw [hIQ, hc, pow_one]
end IsDedekindDomain.HeightOneSpectrum
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.PointIdeal
section
section
open Polynomial WeierstrassCurve.Affine IsDedekindDomain
namespace TauCeti
namespace Isogeny
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} (φ : Isogeny W₁ W₂)
private theorem isScalarTower_toIntermediateRing :
    letI := φ.toIntermediateRing.toAlgebra
    IsScalarTower W₁.CoordinateRing φ.intermediateRing W₁.FunctionField :=
  letI := φ.toIntermediateRing.toAlgebra
  .of_algebraMap_eq fun r ↦ (φ.coe_toIntermediateRing r).symm
variable [IsIntegrallyClosed W₁.CoordinateRing]
local instance : IsDedekindDomain W₁.CoordinateRing :=
  W₁.isDedekindDomain_coordinateRing_of_isIntegrallyClosed
theorem map_XYIdeal_eq_top_of_one_lt_valuation {x y : F} (h : W₁.Equation x y)
    (hP : 1 < (CoordinateRing.pointPlace h).valuation W₁.FunctionField
      (φ.pullback (algebraMap F[X] W₂.CoordinateRing X))) :
    (CoordinateRing.XYIdeal W₁ x (C y)).map φ.toIntermediateRing = ⊤ := by
  let _ := φ.toIntermediateRing.toAlgebra
  have := φ.isScalarTower_toIntermediateRing
  have hb : 1 < (CoordinateRing.pointPlace h).valuation W₁.FunctionField
      (algebraMap φ.intermediateRing W₁.FunctionField
        (φ.pullbackToIntermediateRing (algebraMap F[X] W₂.CoordinateRing X))) := by
    rwa [Algebra.algebraMap_ofSubsemiring_apply, coe_pullbackToIntermediateRing]
  have key := (CoordinateRing.pointPlace h).map_asIdeal_eq_top_of_one_lt_valuation hb
  rwa [CoordinateRing.pointPlace_asIdeal, RingHom.algebraMap_toAlgebra] at key
theorem valuation_le_one_of_valuation_pullback_X_le_one {x y : F} (h : W₁.Equation x y)
    (hP : (CoordinateRing.pointPlace h).valuation W₁.FunctionField
      (φ.pullback (algebraMap F[X] W₂.CoordinateRing X)) ≤ 1) (b : φ.intermediateRing) :
    (CoordinateRing.pointPlace h).valuation W₁.FunctionField
      (algebraMap φ.intermediateRing W₁.FunctionField b) ≤ 1 := by
  have : ((CoordinateRing.pointPlace h).valuation W₁.FunctionField).IsTrivialOn F := by
    rw [← Place.valuation_ofPrime F]
    infer_instance
  set w := (CoordinateRing.pointPlace h).valuation W₁.FunctionField
  have hpull (r : W₂.CoordinateRing) : w (φ.pullback r) ≤ 1 := by
    have hr := (w.comap φ.fieldPullback.toRingHom).algebraMap_coordinateRing_le_one
      (by rwa [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        IsScalarTower.algebraMap_apply F[X] W₂.CoordinateRing W₂.FunctionField,
        fieldPullback_algebraMap]) r
    rwa [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      fieldPullback_algebraMap] at hr
  let _ : Algebra W₂.CoordinateRing W₁.FunctionField := φ.pullback.toRingHom.toAlgebra
  let _ : Algebra W₂.CoordinateRing w.integer :=
    (φ.pullback.toRingHom.codRestrict _ hpull).toAlgebra
  have : IsScalarTower W₂.CoordinateRing w.integer W₁.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hint : IsIntegral w.integer (algebraMap φ.intermediateRing W₁.FunctionField b) :=
    ((φ.mem_intermediateRing_iff _).mp b.2).tower_top
  exact (Valuation.Integers.isIntegral_iff_v_le_one (Valuation.integer.integers w)).mp hint
theorem map_XYIdeal_eq_asIdeal_of_valuation_eq [IsDedekindDomain φ.intermediateRing] {x y : F}
    (h : W₁.Equation x y) (𝔓 : HeightOneSpectrum φ.intermediateRing)
    (h𝔓 : 𝔓.valuation W₁.FunctionField =
      (CoordinateRing.pointPlace h).valuation W₁.FunctionField) :
    (CoordinateRing.XYIdeal W₁ x (C y)).map φ.toIntermediateRing = 𝔓.asIdeal := by
  let _ := φ.toIntermediateRing.toAlgebra
  have := φ.isScalarTower_toIntermediateRing
  have key := (CoordinateRing.pointPlace h).map_asIdeal_eq_asIdeal_of_valuation_eq 𝔓 h𝔓
  rwa [CoordinateRing.pointPlace_asIdeal, RingHom.algebraMap_toAlgebra] at key
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Basic
section
section
open Polynomial WeierstrassCurve.Affine
open scoped nonZeroDivisors
namespace TauCeti
namespace Isogeny
variable {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve.Affine F}
  (φ : Isogeny W₁ W₂) [IsIntegrallyClosed W₂.CoordinateRing]
noncomputable def toPointHom : W₁.Point →+ W₂.Point :=
  ((Point.toClassEquiv (W := W₂)).symm.toAddMonoidHom.comp φ.pushClass).comp
    (Point.toClassEquiv (W := W₁)).toAddMonoidHom
theorem toPointHom_apply (P : W₁.Point) :
    φ.toPointHom P = Point.toClassEquiv.symm (φ.pushClass P.toClass) := by
  rw [← Point.toClassEquiv_apply]
  rfl
theorem toClass_toPointHom (P : W₁.Point) :
    (φ.toPointHom P).toClass = φ.pushClass P.toClass := by
  rw [toPointHom_apply, ← Point.toClassEquiv_apply, AddEquiv.apply_symm_apply]
theorem toPointHom_eq_iff {P : W₁.Point} {Q : W₂.Point} :
    φ.toPointHom P = Q ↔ φ.pushClass P.toClass = Q.toClass := by
  rw [← toClass_toPointHom]
  exact Point.toClass_injective.eq_iff.symm
@[simp]
theorem toPointHom_id (W : WeierstrassCurve.Affine F) [IsIntegrallyClosed W.CoordinateRing] :
    (Isogeny.id W).toPointHom = AddMonoidHom.id W.Point := by
  refine AddMonoidHom.ext fun P ↦ ?_
  rw [toPointHom_apply, pushClass_id, AddMonoidHom.id_apply, ← Point.toClassEquiv_apply,
    AddEquiv.symm_apply_apply, AddMonoidHom.id_apply]
local instance [IsIntegrallyClosed W₁.CoordinateRing] : IsDedekindDomain W₁.CoordinateRing :=
  W₁.isDedekindDomain_coordinateRing_of_isIntegrallyClosed
@[simp]
theorem toPointHom_some_eq_zero_of_isEquiv_comap_infinityPlace
    [IsIntegrallyClosed W₁.CoordinateRing] {x y : F} (h : W₁.Nonsingular x y)
    (hP : (((CoordinateRing.pointPlace h.1).valuation W₁.FunctionField).comap
      (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField)).IsEquiv W₂.infinityPlace) :
    φ.toPointHom (.some x y h) = 0 := by
  have hpole : 1 < (CoordinateRing.pointPlace h.1).valuation W₁.FunctionField
      (φ.pullback (algebraMap F[X] W₂.CoordinateRing X)) := by
    have hx := one_lt_infinityPlace_X W₂
    rw [← not_le, ← Valuation.isEquiv_iff_val_le_one.mp hP, not_le, Valuation.comap_apply,
      IsScalarTower.algebraMap_apply F[X] W₂.CoordinateRing W₂.FunctionField] at hx
    rw [← AlgHom.toRingHom_eq_coe] at hx
    rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fieldPullback_algebraMap] at hx
  rw [toPointHom_eq_iff, Point.toClass_zero, Point.toClass_some_eq_ofMul_mk0 h, pushClass_apply,
    toMul_ofMul, pushClassMonoidHom_mk0_eq_one_of_map_eq_top φ
      ⟨_, mem_nonZeroDivisors_of_ne_zero (CoordinateRing.XYIdeal_ne_bot x (C y))⟩
      (φ.map_XYIdeal_eq_top_of_one_lt_valuation h.1 hpole), ofMul_one]
end Isogeny
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Repartition.Basic
section
section
open scoped WithZero
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (k F) in
noncomputable def repartitionSpace : Submodule k (Place k F → F) :=
  { carrier := {a : Place k F → F | ∀ᶠ (P : Place k F) in Filter.cofinite, P.valuation (a P) ≤ 1}, add_mem' {a b} ha hb := by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      exact (ha.and hb).mono fun P h ↦
        (P.valuation.map_add (a P) (b P)).trans (max_le h.1 h.2)
    zero_mem' := by
      simp only [Set.mem_ofPred_eq]
      exact Filter.Eventually.of_forall fun P ↦ by simp
    smul_mem' c a ha := by
      simp only [Set.mem_ofPred_eq] at ha ⊢
      rcases eq_or_ne c 0 with rfl | hc
      · exact Filter.Eventually.of_forall fun P ↦ by simp
      · refine ha.mono fun P h ↦ ?_
        rw [Pi.smul_apply, Algebra.smul_def, map_mul, P.isTrivialOn.eq_one c hc, one_mul]
        exact h
  }
@[simp]
theorem mem_repartitionSpace_iff {a : Place k F → F} :
    a ∈ repartitionSpace k F ↔ ∀ᶠ (P : Place k F) in Filter.cofinite, P.valuation (a P) ≤ 1 :=
  (Iff.rfl)
theorem mem_repartitionSpace_iff_finite {a : Place k F → F} :
    a ∈ repartitionSpace k F ↔ {P : Place k F | ¬ P.valuation (a P) ≤ 1}.Finite :=
  mem_repartitionSpace_iff.trans Filter.eventually_cofinite
theorem mem_repartitionSpace_iff_integers {a : Place k F → F} :
    a ∈ repartitionSpace k F ↔ ∀ᶠ (P : Place k F) in Filter.cofinite, a P ∈ P.integers := by
  simp only [mem_repartitionSpace_iff, Place.mem_integers_iff]
theorem one_mem_repartitionSpace : (1 : Place k F → F) ∈ repartitionSpace k F := by
  rw [mem_repartitionSpace_iff]
  exact Filter.Eventually.of_forall fun P ↦ by simp
theorem mul_mem_repartitionSpace {a b : Place k F → F} (ha : a ∈ repartitionSpace k F)
    (hb : b ∈ repartitionSpace k F) : a * b ∈ repartitionSpace k F := by
  rw [mem_repartitionSpace_iff] at ha hb ⊢
  refine (Filter.Eventually.and ha hb).mono fun P h ↦ ?_
  rw [Pi.mul_apply, map_mul]
  exact mul_le_one' h.1 h.2
noncomputable def adeleFiltration (D : Divisor k F) : Submodule k (Place k F → F) :=
  { carrier := {a | ∀ P : Place k F, P.valuation (a P) ≤ WithZero.exp (D.coeff P)}, add_mem' {a b} ha hb P := (P.valuation.map_add (a P) (b P)).trans (max_le (ha P) (hb P))
    zero_mem' P := by simp
    smul_mem' c a ha P := by
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · rw [Pi.smul_apply, Algebra.smul_def, map_mul, P.isTrivialOn.eq_one c hc, one_mul]
        exact ha P
  }
@[simp]
theorem mem_adeleFiltration_iff {D : Divisor k F} {a : Place k F → F} :
    a ∈ adeleFiltration D ↔ ∀ P : Place k F, P.valuation (a P) ≤ WithZero.exp (D.coeff P) :=
  (Iff.rfl)
theorem mem_adeleFiltration_iff_neg_le_ord {D : Divisor k F} {a : Place k F → F} :
    a ∈ adeleFiltration D ↔ ∀ P : Place k F, a P ≠ 0 → -D.coeff P ≤ P.ord (a P) := by
  refine forall_congr' fun P ↦ ?_
  rcases eq_or_ne (a P) 0 with h | h
  · simp [h]
  · rw [P.valuation_eq_exp_neg_ord h, WithZero.exp_le_exp]
    exact ⟨fun hle _ ↦ by omega, fun hle ↦ by have := hle h; omega⟩
theorem mem_adeleFiltration_zero_iff {a : Place k F → F} :
    a ∈ adeleFiltration (0 : Divisor k F) ↔ ∀ P : Place k F, a P ∈ P.integers := by
  simp [Place.mem_integers_iff]
theorem adeleFiltration_mono {D E : Divisor k F} (h : D ≤ E) :
    adeleFiltration D ≤ adeleFiltration E := fun _ ha P ↦
  (ha P).trans (WithZero.exp_le_exp.mpr (WeilDivisor.coeff_le_coeff h P))
@[simp]
theorem adeleFiltration_sup (D E : Divisor k F) :
    adeleFiltration (D ⊔ E) = adeleFiltration D ⊔ adeleFiltration E := by
  refine le_antisymm (fun a ha ↦ ?_)
    (sup_le (adeleFiltration_mono le_sup_left) (adeleFiltration_mono le_sup_right))
  classical
  set a₁ : Place k F → F :=
    fun P => if P.valuation (a P) ≤ WithZero.exp (D.coeff P) then a P else 0 with ha₁
  have h₁ : a₁ ∈ adeleFiltration D := by
    refine mem_adeleFiltration_iff.mpr fun P ↦ ?_
    by_cases h : P.valuation (a P) ≤ WithZero.exp (D.coeff P) <;> simp [ha₁, h]
  have h₂ : a - a₁ ∈ adeleFiltration E := by
    refine mem_adeleFiltration_iff.mpr fun P ↦ ?_
    by_cases h : P.valuation (a P) ≤ WithZero.exp (D.coeff P)
    · simp [ha₁, h]
    · have hmax := mem_adeleFiltration_iff.mp ha P
      rw [WeilDivisor.coeff_sup,
        Monotone.map_sup (fun _ _ hle ↦ WithZero.exp_le_exp.mpr hle) (D.coeff P) (E.coeff P)]
        at hmax
      have : P.valuation (a P) ≤ WithZero.exp (E.coeff P) :=
        (le_sup_iff.mp hmax).resolve_left h
      simpa [ha₁, h] using this
  exact Submodule.mem_sup.mpr ⟨a₁, h₁, a - a₁, h₂, by ring⟩
theorem directed_adeleFiltration :
    Directed (· ≤ ·) (adeleFiltration : Divisor k F → Submodule k (Place k F → F)) :=
  fun D E ↦ ⟨D ⊔ E, adeleFiltration_mono le_sup_left, adeleFiltration_mono le_sup_right⟩
theorem adeleFiltration_le_repartitionSpace (D : Divisor k F) :
    adeleFiltration D ≤ repartitionSpace k F := by
  intro a ha
  rw [mem_repartitionSpace_iff_finite]
  refine (D.support.finite_toSet).subset fun P hP ↦ ?_
  rw [Finset.mem_coe, WeilDivisor.mem_support_iff]
  intro hD
  exact hP (by simpa only [hD, WithZero.exp_zero] using ha P)
theorem exists_mem_adeleFiltration {a : Place k F → F} (ha : a ∈ repartitionSpace k F) :
    ∃ D : Divisor k F, a ∈ adeleFiltration D := by
  classical
  have hfin : {P : Place k F | ¬ P.valuation (a P) ≤ 1}.Finite :=
    mem_repartitionSpace_iff_finite.mp ha
  refine ⟨Finsupp.onFinset hfin.toFinset (fun P ↦ max 0 (-P.ord (a P))) ?_, ?_⟩
  · intro P hP
    rw [Set.Finite.mem_toFinset]
    have hord : P.ord (a P) < 0 := by
      by_contra hle
      exact hP (max_eq_left (by omega))
    have hne : a P ≠ 0 := fun h ↦ by simp [h, Place.ord_zero] at hord
    intro hcon
    rw [P.valuation_eq_exp_neg_ord hne, ← WithZero.exp_zero, WithZero.exp_le_exp] at hcon
    omega
  · intro P
    rcases eq_or_ne (a P) 0 with h | h
    · simp [h]
    · rw [P.valuation_eq_exp_neg_ord h, WithZero.exp_le_exp]
      exact le_max_right _ _
theorem repartitionSpace_eq_iSup :
    ⨆ D : Divisor k F, adeleFiltration D = repartitionSpace k F := by
  refine le_antisymm (iSup_le adeleFiltration_le_repartitionSpace) fun a ha ↦ ?_
  obtain ⟨D, hD⟩ := exists_mem_adeleFiltration ha
  exact le_iSup (fun D : Divisor k F ↦ adeleFiltration D) D hD
theorem coe_repartitionSpace_eq_iUnion :
    (repartitionSpace k F : Set (Place k F → F)) =
      ⋃ D : Divisor k F, (adeleFiltration D : Set (Place k F → F)) := by
  ext a
  simp only [SetLike.mem_coe, Set.mem_iUnion]
  exact ⟨exists_mem_adeleFiltration, fun ⟨D, hD⟩ ↦ adeleFiltration_le_repartitionSpace D hD⟩
variable (k F) in
noncomputable def diagonalRepartitions : Submodule k (Place k F → F) :=
  LinearMap.range (Pi.constAlgHom k (Place k F) F).toLinearMap
theorem mem_diagonalRepartitions_iff {a : Place k F → F} :
    a ∈ diagonalRepartitions k F ↔ ∃ f : F, Function.const (Place k F) f = a := by
  rw [diagonalRepartitions, LinearMap.mem_range]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy⟩, fun ⟨f, hf⟩ ↦ ⟨f, hf⟩⟩
theorem const_mem_diagonalRepartitions (f : F) :
    Function.const (Place k F) f ∈ diagonalRepartitions k F :=
  mem_diagonalRepartitions_iff.mpr ⟨f, rfl⟩
theorem const_mem_repartitionSpace (hF : IsFunctionField k F) (f : F) :
    Function.const (Place k F) f ∈ repartitionSpace k F := by
  rw [mem_repartitionSpace_iff_finite]
  refine (Place.finite_setOf_ord_ne_zero hF f).subset fun P hP ↦ ?_
  have hf : f ≠ 0 := by
    rintro rfl
    exact hP (by simp)
  have hP' : ¬ P.valuation f ≤ 1 := hP
  rw [P.valuation_eq_exp_neg_ord hf, ← WithZero.exp_zero, WithZero.exp_le_exp] at hP'
  exact fun hcon ↦ hP' (by omega)
theorem diagonalRepartitions_le_repartitionSpace (hF : IsFunctionField k F) :
    diagonalRepartitions k F ≤ repartitionSpace k F := by
  intro a ha
  obtain ⟨f, rfl⟩ := mem_diagonalRepartitions_iff.mp ha
  exact const_mem_repartitionSpace hF f
theorem const_mem_adeleFiltration_iff {D : Divisor k F} {f : F} :
    Function.const (Place k F) f ∈ adeleFiltration D ↔ f ∈ riemannRochSpace D := by
  simp only [mem_adeleFiltration_iff, mem_riemannRochSpace_iff, Function.const_apply]
theorem diagonalRepartitions_inf_adeleFiltration (D : Divisor k F) :
    diagonalRepartitions k F ⊓ adeleFiltration D =
      (riemannRochSpace D).map (Pi.constAlgHom k (Place k F) F).toLinearMap := by
  ext a
  rw [Submodule.mem_inf, Submodule.mem_map]
  constructor
  · rintro ⟨hdiag, hfilt⟩
    obtain ⟨f, rfl⟩ := mem_diagonalRepartitions_iff.mp hdiag
    exact ⟨f, const_mem_adeleFiltration_iff.mp hfilt, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨const_mem_diagonalRepartitions f, const_mem_adeleFiltration_iff.mpr hf⟩
theorem adeleFiltration_inf_sup_diagonalRepartitions {D E : Divisor k F} (h : D ≤ E) :
    adeleFiltration E ⊓ (adeleFiltration D ⊔ diagonalRepartitions k F) =
      adeleFiltration D ⊔
        (riemannRochSpace E).map (Pi.constAlgHom k (Place k F) F).toLinearMap := by
  rw [inf_comm, sup_inf_assoc_of_le _ (adeleFiltration_mono h),
    diagonalRepartitions_inf_adeleFiltration]
theorem const_mem_adeleFiltration_inf_sup_diagonalRepartitions (D : Divisor k F)
    {E : Divisor k F} {f : F} (hf : f ∈ riemannRochSpace E) :
    Function.const (Place k F) f ∈
      adeleFiltration E ⊓ (adeleFiltration D ⊔ diagonalRepartitions k F) :=
  ⟨const_mem_adeleFiltration_iff.mpr hf,
    Submodule.mem_sup_right (const_mem_diagonalRepartitions f)⟩
theorem mem_adeleFiltration_sup_diagonalRepartitions_iff {D : Divisor k F}
    {a : Place k F → F} :
    a ∈ adeleFiltration D ⊔ diagonalRepartitions k F ↔
      ∃ f : F, (fun P ↦ a P - f) ∈ adeleFiltration D := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨f, rfl⟩ := mem_diagonalRepartitions_iff.mp hz
    refine ⟨f, ?_⟩
    have hfun : (fun P ↦ (y + Function.const (Place k F) f) P - f) = y := by
      funext P
      simp
    rw [hfun]
    exact hy
  · rintro ⟨f, hf⟩
    refine ⟨fun P ↦ a P - f, hf, Function.const (Place k F) f,
      const_mem_diagonalRepartitions f, ?_⟩
    funext P
    simp
theorem adeleFiltration_sup_diagonalRepartitions_le (hF : IsFunctionField k F)
    (D : Divisor k F) :
    adeleFiltration D ⊔ diagonalRepartitions k F ≤ repartitionSpace k F :=
  sup_le (adeleFiltration_le_repartitionSpace D) (diagonalRepartitions_le_repartitionSpace hF)
noncomputable def submoduleOfAdeleFiltrationSupDiagonalRepartitions (D : Divisor k F) :
    Submodule k ↥(repartitionSpace k F) :=
  (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf (repartitionSpace k F)
theorem submoduleOfAdeleFiltrationSupDiagonalRepartitions_eq_submoduleOf (D : Divisor k F) :
    submoduleOfAdeleFiltrationSupDiagonalRepartitions D =
      (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf (repartitionSpace k F) := by
  rfl
@[simp]
theorem mem_submoduleOfAdeleFiltrationSupDiagonalRepartitions_iff {D : Divisor k F}
    {a : ↥(repartitionSpace k F)} :
    a ∈ submoduleOfAdeleFiltrationSupDiagonalRepartitions D ↔
      (a : Place k F → F) ∈ adeleFiltration D ⊔ diagonalRepartitions k F :=
  (Iff.rfl)
theorem submoduleOfAdeleFiltrationSupDiagonalRepartitions_mono {D E : Divisor k F} (h : D ≤ E) :
    submoduleOfAdeleFiltrationSupDiagonalRepartitions D ≤
      submoduleOfAdeleFiltrationSupDiagonalRepartitions E :=
  Submodule.comap_mono (sup_le_sup_right (adeleFiltration_mono h) _)
theorem smul_mem_adeleFiltration_iff (hF : IsFunctionField k F) (z : Fˣ) (D : Divisor k F)
    (a : Place k F → F) :
    (z : F) • a ∈ adeleFiltration D ↔ a ∈ adeleFiltration (D + Divisor.principal hF z) := by
  refine forall_congr' fun P ↦ ?_
  rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Pi.smul_apply, smul_eq_mul, map_mul,
    P.valuation_eq_exp_neg_ord (Units.ne_zero z)]
  rcases eq_or_ne (a P) 0 with h | h
  · simp [h]
  · rw [P.valuation_eq_exp_neg_ord h, ← WithZero.exp_add, WithZero.exp_le_exp,
      WithZero.exp_le_exp]
    omega
theorem smul_mem_adeleFiltration_sub_principal (hF : IsFunctionField k F) (z : Fˣ)
    {D : Divisor k F} {a : Place k F → F} (ha : a ∈ adeleFiltration D) :
    (z : F) • a ∈ adeleFiltration (D - Divisor.principal hF z) := by
  rw [smul_mem_adeleFiltration_iff hF z, sub_add_cancel]
  exact ha
theorem smul_mem_repartitionSpace (hF : IsFunctionField k F) (f : F) {a : Place k F → F}
    (ha : a ∈ repartitionSpace k F) : f • a ∈ repartitionSpace k F := by
  have h : f • a = Function.const (Place k F) f * a := by
    funext P
    simp [smul_eq_mul]
  rw [h]
  exact mul_mem_repartitionSpace (const_mem_repartitionSpace hF f) ha
theorem smul_mem_diagonalRepartitions (f : F) {a : Place k F → F}
    (ha : a ∈ diagonalRepartitions k F) : f • a ∈ diagonalRepartitions k F := by
  obtain ⟨g, rfl⟩ := mem_diagonalRepartitions_iff.mp ha
  refine mem_diagonalRepartitions_iff.mpr ⟨f * g, ?_⟩
  funext _
  simp [smul_eq_mul]
noncomputable def repartitionMul (hF : IsFunctionField k F) :
    F →ₐ[k] Module.End k ↥(repartitionSpace k F) where
  toFun f :=
    { toFun a := ⟨f • (a : Place k F → F), smul_mem_repartitionSpace hF f a.2⟩
      map_add' a b := Subtype.ext (by simp [smul_add])
      map_smul' c a := Subtype.ext (by simp [smul_comm f c]) }
  map_one' := LinearMap.ext fun a ↦ Subtype.ext (by simp)
  map_mul' f g := LinearMap.ext fun a ↦ Subtype.ext (by simp [mul_smul])
  map_zero' := LinearMap.ext fun a ↦ Subtype.ext (by simp)
  map_add' f g := LinearMap.ext fun a ↦ Subtype.ext (by simp [add_smul])
  commutes' c := LinearMap.ext fun a ↦ Subtype.ext (by simp [algebraMap_smul])
@[simp]
theorem coe_repartitionMul_apply (hF : IsFunctionField k F) (f : F)
    (a : ↥(repartitionSpace k F)) :
    ((repartitionMul hF f a : ↥(repartitionSpace k F)) : Place k F → F) =
      f • (a : Place k F → F) :=
  (rfl)
noncomputable def singleRepartition (P : Place k F) : F →ₗ[k] ↥(repartitionSpace k F) :=
  LinearMap.codRestrict _ (Finsupp.lcoeFun ∘ₗ Finsupp.lsingle P) fun x ↦
    mem_repartitionSpace_iff_finite.mpr <|
      (Finsupp.single P x).support.finite_toSet.subset fun Q hQ ↦ by
        by_contra hne
        exact hQ (by simp [Finsupp.notMem_support_iff.mp hne])
@[simp]
theorem singleRepartition_self (P : Place k F) (x : F) :
    ((singleRepartition P x : ↥(repartitionSpace k F)) : Place k F → F) P = x :=
  Finsupp.single_eq_same
@[simp]
theorem singleRepartition_of_ne {P Q : Place k F} (h : Q ≠ P) (x : F) :
    ((singleRepartition P x : ↥(repartitionSpace k F)) : Place k F → F) Q = 0 :=
  Finsupp.single_eq_of_ne h
theorem singleRepartition_mem_adeleFiltration_iff {D : Divisor k F} {P : Place k F} {x : F} :
    ((singleRepartition P x : ↥(repartitionSpace k F)) : Place k F → F) ∈ adeleFiltration D ↔
      P.valuation x ≤ WithZero.exp (D.coeff P) := by
  rw [mem_adeleFiltration_iff]
  refine ⟨fun h ↦ by simpa using h P, fun h Q ↦ ?_⟩
  rcases eq_or_ne Q P with rfl | hQ
  · simpa using h
  · simp [singleRepartition_of_ne hQ]
@[simp]
theorem repartitionMul_singleRepartition (hF : IsFunctionField k F) (f : F) (P : Place k F)
    (x : F) : repartitionMul hF f (singleRepartition P x) = singleRepartition P (f * x) :=
  Subtype.ext <| funext fun Q ↦ by
    rcases eq_or_ne Q P with rfl | hQ
    · simp [coe_repartitionMul_apply]
    · simp [coe_repartitionMul_apply, singleRepartition_of_ne hQ]
end TauCeti
end
end
