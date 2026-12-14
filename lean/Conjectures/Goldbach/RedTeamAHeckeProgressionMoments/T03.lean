import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T02

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FunctionField
section
section
open Polynomial WeierstrassCurve.Affine
namespace TauCeti
open scoped Polynomial.Bivariate
variable {F : Type*} [Field F]
namespace Isogeny
variable {W₁ W₂ : WeierstrassCurve.Affine F}
private theorem isIntegral_eval_of_isIntegral {K : Type*} [CommRing K] [Algebra F K]
    {x : K} (hx : IsIntegral F x) (p : F[X]) : IsIntegral F (aeval x p) := by
  rw [← mem_integralClosure_iff]
  exact adjoin_le_integralClosure hx (Polynomial.aeval_mem_adjoin_singleton F x)
private theorem isIntegral_of_isIntegral_map {R A K : Type*} [CommRing R] [CommRing A] [CommRing K]
    [Algebra R K] (f : A →+* K) (hf : ∀ a, IsIntegral R (f a)) {x : K}
    (hx : @IsIntegral A K _ _ f.toAlgebra x) : IsIntegral R x :=
  let _ := f.toAlgebra
  isIntegral_trans x (hx.map_of_comp_eq (f.codRestrict (integralClosure R K) hf) (RingHom.id K) rfl)
private theorem isIntegral_pullback_of_isIntegral_X (φ : Isogeny W₁ W₂)
    (hX : IsIntegral F (φ.pullback (algebraMap F[X] W₂.CoordinateRing X)))
    (a : W₂.CoordinateRing) : IsIntegral F (φ.pullback a) := by
  obtain ⟨P, hPmonic, hPa⟩ :=
    (Algebra.IsIntegral.isIntegral (R := F[X]) a : IsIntegral F[X] a)
  let e : F[X] →ₐ[F] W₁.FunctionField :=
    φ.pullback.comp (IsScalarTower.toAlgHom F F[X] W₂.CoordinateRing)
  have he_ring : e.toRingHom =
      φ.pullback.toRingHom.comp (algebraMap F[X] W₂.CoordinateRing) := by
    ext r
    · exact congr_arg φ.pullback
        (IsScalarTower.toAlgHom_apply F F[X] W₂.CoordinateRing (C r))
    · exact congr_arg φ.pullback
        (IsScalarTower.toAlgHom_apply F F[X] W₂.CoordinateRing X)
  have he : e = aeval (φ.pullback (algebraMap F[X] W₂.CoordinateRing X)) := by
    apply Polynomial.algHom_ext
    simp [e]
  apply isIntegral_of_isIntegral_map e.toRingHom (x := φ.pullback a)
  · intro p
    rw [he]
    exact isIntegral_eval_of_isIntegral hX p
  · refine ⟨P, hPmonic, ?_⟩
    rw [e.toRingHom.algebraMap_toAlgebra, he_ring]
    exact
      (Polynomial.hom_eval₂ P (algebraMap F[X] W₂.CoordinateRing)
        φ.pullback.toRingHom a).symm.trans (by rw [hPa, map_zero])
theorem transcendental_pullback_X (φ : Isogeny W₁ W₂) :
    Transcendental F (φ.pullback (algebraMap F[X] W₂.CoordinateRing X)) := by
  intro ht_algebraic
  have himage : ∀ a : W₂.CoordinateRing, IsIntegral F (φ.pullback a) :=
    isIntegral_pullback_of_isIntegral_X φ ht_algebraic.isIntegral
  let x₁ : W₁.FunctionField :=
    algebraMap W₁.CoordinateRing W₁.FunctionField
      (algebraMap F[X] W₁.CoordinateRing X)
  have hx₁_over_target :
      @IsIntegral W₂.CoordinateRing W₁.FunctionField _ _
        φ.pullback.toRingHom.toAlgebra x₁ :=
    (CoordinatePullback.mapsInfinity_iff φ.pullback).1 φ.mapsInfinity
      (algebraMap F[X] W₁.CoordinateRing X)
  have hx₁ : IsIntegral F x₁ :=
    isIntegral_of_isIntegral_map φ.pullback.toRingHom himage hx₁_over_target
  have hx₁_transcendental : Transcendental F x₁ := by
    have hx₁_eq : x₁ = WeierstrassCurve.Affine.genericX W₁ := by
      rw [WeierstrassCurve.Affine.genericX_def,
        WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap]
    rw [hx₁_eq]
    exact WeierstrassCurve.Affine.transcendental_genericX W₁
  exact hx₁_transcendental hx₁.isAlgebraic
theorem pullback_injective (φ : Isogeny W₁ W₂) : Function.Injective φ.pullback :=
  WeierstrassCurve.Affine.CoordinateRing.algHom_injective φ.pullback <| by
    rw [WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap]
    exact φ.transcendental_pullback_X
noncomputable def fieldPullback (φ : Isogeny W₁ W₂) :
    W₂.FunctionField →ₐ[F] W₁.FunctionField :=
  IsFractionRing.liftAlgHom φ.pullback_injective
@[simp]
theorem fieldPullback_algebraMap (φ : Isogeny W₁ W₂) (x : W₂.CoordinateRing) :
    φ.fieldPullback (algebraMap W₂.CoordinateRing W₂.FunctionField x) = φ.pullback x := by
  simp [fieldPullback, IsFractionRing.liftAlgHom_apply]
theorem comap_fieldPullback_apply_algebraMap (φ : Isogeny W₁ W₂) {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation W₁.FunctionField Γ)
    (c : W₂.CoordinateRing) :
    (v.comap φ.fieldPullback.toRingHom) (algebraMap W₂.CoordinateRing W₂.FunctionField c) =
      v (φ.pullback c) := by
  rw [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fieldPullback_algebraMap]
theorem ringHom_eq_fieldPullback (φ : Isogeny W₁ W₂)
    (f : W₂.FunctionField →+* W₁.FunctionField)
    (hf : ∀ x : W₂.CoordinateRing,
      f (algebraMap W₂.CoordinateRing W₂.FunctionField x) = φ.pullback x) :
    f = (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField) :=
  IsFractionRing.ringHom_ext (A := W₂.CoordinateRing) (K := W₂.FunctionField)
    (L := W₁.FunctionField) fun x ↦ (hf x).trans (fieldPullback_algebraMap φ x).symm
theorem fieldPullback_unique (φ : Isogeny W₁ W₂)
    (f : W₂.FunctionField →ₐ[F] W₁.FunctionField)
    (hf : ∀ x : W₂.CoordinateRing,
      f (algebraMap W₂.CoordinateRing W₂.FunctionField x) = φ.pullback x) :
    f = φ.fieldPullback :=
  AlgHom.ext fun x => DFunLike.congr_fun (ringHom_eq_fieldPullback φ f.toRingHom hf) x
theorem algebraMap_functionField_eq_fieldPullback (φ : Isogeny W₁ W₂)
    [Algebra W₂.CoordinateRing W₁.FunctionField] [Algebra W₂.FunctionField W₁.FunctionField]
    [IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField]
    (h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x) (z) :
    algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z :=
  congrFun (congrArg DFunLike.coe (ringHom_eq_fieldPullback φ _ fun x ↦ by
    rw [← IsScalarTower.algebraMap_apply]; exact h x)) z
@[simp]
theorem id_fieldPullback (W : WeierstrassCurve.Affine F) :
    (id W).fieldPullback = AlgHom.id F W.FunctionField := by
  symm
  apply (id W).fieldPullback_unique
  intro x
  simp
section BaseFieldTower
variable (φ : Isogeny W₁ W₂) [Algebra W₂.FunctionField W₁.FunctionField]
  (h : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z)
include h in
theorem isScalarTower_of_algebraMap_eq_fieldPullback :
    IsScalarTower F W₂.FunctionField W₁.FunctionField :=
  IsScalarTower.of_algebraMap_eq fun c ↦
    ((h _).trans (φ.fieldPullback.commutes c)).symm
end BaseFieldTower
variable {W₃ : WeierstrassCurve.Affine F}
private theorem mapsInfinity_comp (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    CoordinatePullback.MapsInfinity (φ.fieldPullback.comp ψ.pullback) := by
  rw [CoordinatePullback.mapsInfinity_iff]
  let _ := (φ.fieldPullback.comp ψ.pullback).toRingHom.toAlgebra
  let _ := ψ.pullback.toRingHom.toAlgebra
  refine fun x ↦ isIntegral_of_isIntegral_map φ.pullback.toRingHom (fun a ↦ ?_)
    ((CoordinatePullback.mapsInfinity_iff φ.pullback).1 φ.mapsInfinity x)
  simpa using ((CoordinatePullback.mapsInfinity_iff ψ.pullback).1 ψ.mapsInfinity a).map_of_comp_eq
    (RingHom.id W₃.CoordinateRing) φ.fieldPullback.toRingHom rfl
noncomputable def comp (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) : Isogeny W₁ W₃ where
  pullback := φ.fieldPullback.comp ψ.pullback
  mapsInfinity := mapsInfinity_comp ψ φ
@[simp]
theorem comp_pullback (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    (ψ.comp φ).pullback = φ.fieldPullback.comp ψ.pullback := (rfl)
@[simp]
theorem comp_fieldPullback (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    (ψ.comp φ).fieldPullback = φ.fieldPullback.comp ψ.fieldPullback :=
  ((ψ.comp φ).fieldPullback_unique _ fun x ↦ by simp).symm
theorem isScalarTower_fieldPullback (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    letI := φ.fieldPullback.toRingHom.toAlgebra
    letI := ψ.fieldPullback.toRingHom.toAlgebra
    letI := (ψ.comp φ).fieldPullback.toRingHom.toAlgebra
    IsScalarTower W₃.FunctionField W₂.FunctionField W₁.FunctionField := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  let _ := ψ.fieldPullback.toRingHom.toAlgebra
  let _ := (ψ.comp φ).fieldPullback.toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun z ↦ by
    simp [RingHom.algebraMap_toAlgebra, comp_fieldPullback]
@[simp]
theorem id_comp (φ : Isogeny W₁ W₂) : (id W₂).comp φ = φ :=
  Isogeny.ext <| AlgHom.ext fun x ↦ by simp
@[simp]
theorem comp_id (φ : Isogeny W₁ W₂) : φ.comp (id W₁) = φ :=
  Isogeny.ext <| by simp
@[simp]
theorem comp_assoc {W₄ : WeierstrassCurve.Affine F} (χ : Isogeny W₃ W₄) (ψ : Isogeny W₂ W₃)
    (φ : Isogeny W₁ W₂) : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) :=
  Isogeny.ext <| AlgHom.ext fun x ↦ by simp
theorem comp_right_injective (φ : Isogeny W₁ W₂) :
    Function.Injective fun ψ : Isogeny W₂ W₃ ↦ ψ.comp φ := fun _ _ h ↦
  Isogeny.ext <| (AlgHom.cancel_left φ.fieldPullback.toRingHom.injective).mp <| by
    simpa using congrArg Isogeny.pullback h
@[simp]
theorem comp_right_inj {φ : Isogeny W₁ W₂} {ψ₁ ψ₂ : Isogeny W₂ W₃} :
    ψ₁.comp φ = ψ₂.comp φ ↔ ψ₁ = ψ₂ :=
  (comp_right_injective φ).eq_iff
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
section
section
open Polynomial WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace TauCeti
variable {F K L : Type*} [Field F] [Field K] [Field L]
variable {W₁ W₂ W₃ : WeierstrassCurve.Affine F}
namespace CoordinatePullback
private theorem equation_map (φ : CoordinatePullback W₁ W₂) (f : F →+* K) :
    ((W₂.map f).map (algebraMap K (W₁.map f).FunctionField)).Equation
      (FunctionField.map W₁ f (φ (AdjoinRoot.of W₂.polynomial X)))
      (FunctionField.map W₁ f (φ (AdjoinRoot.root W₂.polynomial))) := by
  rw [← FunctionField.map_map_algebraMap]
  exact (CoordinateRing.equation_of_algHom φ).map _
noncomputable def map (φ : CoordinatePullback W₁ W₂) (f : F →+* K) :
    CoordinatePullback (W₁.map f) (W₂.map f) :=
  CoordinateRing.evalAlgHom (equation_map φ f)
@[simp]
theorem map_of_X (φ : CoordinatePullback W₁ W₂) (f : F →+* K) :
    φ.map f (AdjoinRoot.of (W₂.map f).polynomial X) =
      FunctionField.map W₁ f (φ (AdjoinRoot.of W₂.polynomial X)) :=
  CoordinateRing.evalAlgHom_of_X ..
@[simp]
theorem map_root (φ : CoordinatePullback W₁ W₂) (f : F →+* K) :
    φ.map f (AdjoinRoot.root (W₂.map f).polynomial) =
      FunctionField.map W₁ f (φ (AdjoinRoot.root W₂.polynomial)) :=
  CoordinateRing.evalAlgHom_root ..
@[simp]
theorem map_coordinateRingMap (φ : CoordinatePullback W₁ W₂) (f : F →+* K)
    (z : W₂.CoordinateRing) :
    φ.map f (CoordinateRing.map W₂ f z) = FunctionField.map W₁ f (φ z) := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    have hcoeff : (p.map (mapRingHom f)).map
          (mapRingHom (algebraMap K (W₁.map f).FunctionField)) =
        (p.map (mapRingHom (algebraMap F W₁.FunctionField))).map
          (mapRingHom (FunctionField.map W₁ f)) := by
      rw [Polynomial.map_map, Polynomial.map_map, mapRingHom_comp, mapRingHom_comp,
        FunctionField.map_comp_algebraMap]
    rw [CoordinateRing.map_mk, CoordinateRing.algHom_mk_eq_evalEval,
      CoordinateRing.algHom_mk_eq_evalEval, map_of_X, map_root, hcoeff,
      map_mapRingHom_evalEval]
theorem map_comp_coordinateRingMap (φ : CoordinatePullback W₁ W₂) (f : F →+* K) :
    (φ.map f).toRingHom.comp (CoordinateRing.map W₂ f) =
      (FunctionField.map W₁ f).comp φ.toRingHom :=
  RingHom.ext <| map_coordinateRingMap φ f
@[simp]
theorem id_map (W : WeierstrassCurve.Affine F) (f : F →+* K) :
    (id W).map f = id (W.map f) := by
  apply CoordinateRing.algHom_ext
  · rw [map_of_X, id_apply, id_apply, FunctionField.map_algebraMap_coordinateRing,
      CoordinateRing.map_of_X]
  · rw [map_root, id_apply, id_apply, FunctionField.map_algebraMap_coordinateRing,
      CoordinateRing.map_root]
@[simp]
theorem map_id (φ : CoordinatePullback W₁ W₂) : φ.map (RingHom.id F) = φ := by
  apply CoordinateRing.algHom_ext
  · rw [map_of_X, FunctionField.map_id]
    rfl
  · rw [map_root, FunctionField.map_id]
    rfl
@[simp]
theorem map_map (φ : CoordinatePullback W₁ W₂) (f : F →+* K) (g : K →+* L) :
    (φ.map f).map g = φ.map (g.comp f) := by
  apply CoordinateRing.algHom_ext
  · have h : ((φ.map f).map g) (AdjoinRoot.of ((W₂.map f).map g).polynomial X) =
        FunctionField.map W₁ (g.comp f) (φ (AdjoinRoot.of W₂.polynomial X)) := by
      rw [map_of_X, map_of_X, FunctionField.map_map]
    exact h.trans (map_of_X φ (g.comp f)).symm
  · have h : ((φ.map f).map g) (AdjoinRoot.root ((W₂.map f).map g).polynomial) =
        FunctionField.map W₁ (g.comp f) (φ (AdjoinRoot.root W₂.polynomial)) := by
      rw [map_root, map_root, FunctionField.map_map]
    exact h.trans (map_root φ (g.comp f)).symm
theorem isIntegral_map (φ : CoordinatePullback W₁ W₂) (f : F →+* K) {z : W₁.FunctionField}
    (hz : @IsIntegral W₂.CoordinateRing W₁.FunctionField _ _ φ.toRingHom.toAlgebra z) :
    @IsIntegral (W₂.map f).CoordinateRing (W₁.map f).FunctionField _ _
      (φ.map f).toRingHom.toAlgebra (FunctionField.map W₁ f z) := by
  let _ := φ.toRingHom.toAlgebra
  let _ := (φ.map f).toRingHom.toAlgebra
  apply hz.map_of_comp_eq (CoordinateRing.map W₂ f) (FunctionField.map W₁ f)
  rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
  exact map_comp_coordinateRingMap φ f
theorem MapsInfinity.map {φ : CoordinatePullback W₁ W₂} (hφ : φ.MapsInfinity) (f : F →+* K) :
    (φ.map f).MapsInfinity := by
  rw [mapsInfinity_iff_isIntegralElem_genericX]
  have h := isIntegral_map φ f ((mapsInfinity_iff_isIntegralElem_genericX φ).1 hφ)
  rwa [FunctionField.map_genericX] at h
end CoordinatePullback
namespace Isogeny
noncomputable def map (φ : Isogeny W₁ W₂) (f : F →+* K) : Isogeny (W₁.map f) (W₂.map f) where
  pullback := φ.pullback.map f
  mapsInfinity := φ.mapsInfinity.map f
@[simp]
theorem map_pullback (φ : Isogeny W₁ W₂) (f : F →+* K) :
    (φ.map f).pullback = φ.pullback.map f := (rfl)
theorem map_fieldPullback_comp_map (φ : Isogeny W₁ W₂) (f : F →+* K) :
    ((φ.map f).fieldPullback : (W₂.map f).FunctionField →+* (W₁.map f).FunctionField).comp
        (FunctionField.map W₂ f) =
      (FunctionField.map W₁ f).comp (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField) :=
  IsFractionRing.ringHom_ext (A := W₂.CoordinateRing) fun z ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, FunctionField.map_algebraMap_coordinateRing]
    simp
@[simp]
theorem map_fieldPullback_map (φ : Isogeny W₁ W₂) (f : F →+* K) (z : W₂.FunctionField) :
    (φ.map f).fieldPullback (FunctionField.map W₂ f z) =
      FunctionField.map W₁ f (φ.fieldPullback z) :=
  RingHom.congr_fun (map_fieldPullback_comp_map φ f) z
@[simp]
theorem id_map (W : WeierstrassCurve.Affine F) (f : F →+* K) :
    (Isogeny.id W).map f = Isogeny.id (W.map f) := by
  apply Isogeny.ext
  rw [map_pullback, id_pullback, id_pullback]
  exact CoordinatePullback.id_map W f
@[simp]
theorem comp_map (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) (f : F →+* K) :
    (ψ.comp φ).map f = (ψ.map f).comp (φ.map f) := by
  refine Isogeny.ext (CoordinateRing.algHom_ext ?_ ?_) <;>
  · simp only [map_pullback, comp_pullback, AlgHom.comp_apply,
      CoordinatePullback.map_of_X, CoordinatePullback.map_root]
    exact (map_fieldPullback_map φ f _).symm
@[simp]
theorem map_id (φ : Isogeny W₁ W₂) : φ.map (RingHom.id F) = φ :=
  Isogeny.ext <| by
    rw [map_pullback]
    exact CoordinatePullback.map_id φ.pullback
@[simp]
theorem map_map (φ : Isogeny W₁ W₂) (f : F →+* K) (g : K →+* L) :
    (φ.map f).map g = φ.map (g.comp f) := by
  apply Isogeny.ext
  rw [map_pullback, map_pullback, map_pullback]
  exact CoordinatePullback.map_map φ.pullback f g
open WeierstrassCurve in
variable (K) in
noncomputable abbrev baseChange [Algebra F K] {W₁ W₂ : WeierstrassCurve F}
    (φ : Isogeny W₁.toAffine W₂.toAffine) : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine :=
  φ.map (algebraMap F K)
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Norm
section
section
open Polynomial WeierstrassCurve
open scoped Polynomial.Bivariate
open scoped RatFunc
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
@[simp]
theorem intDegree_norm_algebraMap_coordinateRing (u : W.CoordinateRing) :
    (Algebra.norm (RatFunc F) (algebraMap W.CoordinateRing W.FunctionField u)).intDegree =
      (Algebra.norm F[X] u).natDegree := by
  rw [Algebra.norm_localization (R := F[X]) (M := nonZeroDivisors F[X]) (S := W.CoordinateRing),
    RatFunc.intDegree_polynomial]
private theorem norm_algebraMap_polynomial' (d : F[X]) :
    Algebra.norm (RatFunc F) (algebraMap F[X] W.FunctionField d) =
      (algebraMap F[X] (RatFunc F) d) ^ 2 := by
  rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) W.FunctionField, Algebra.norm_algebraMap,
    finrank_functionField W (RatFunc F)]
theorem intDegree_norm_of_mul_eq {f : W.FunctionField} (hf : f ≠ 0) {u : W.CoordinateRing}
    {d : F[X]} (hd : d ≠ 0)
    (h : f * algebraMap F[X] W.FunctionField d = algebraMap W.CoordinateRing W.FunctionField u) :
    (Algebra.norm (RatFunc F) f).intDegree
      = (Algebra.norm F[X] u).natDegree - 2 * d.natDegree := by
  have hNf : Algebra.norm (RatFunc F) f ≠ 0 :=
    fun hz => hf ((Algebra.norm_eq_zero_iff (R := RatFunc F)).mp hz)
  have hdR : algebraMap F[X] (RatFunc F) d ≠ 0 := RatFunc.algebraMap_ne_zero hd
  have hnorm := congrArg (Algebra.norm (RatFunc F)) h
  rw [map_mul, norm_algebraMap_polynomial',
    Algebra.norm_localization (R := F[X]) (M := nonZeroDivisors F[X])
      (S := W.CoordinateRing)] at hnorm
  have := congrArg RatFunc.intDegree hnorm
  rw [RatFunc.intDegree_mul hNf (pow_ne_zero _ hdR), ← map_pow,
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, natDegree_pow] at this
  omega
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.Basic
section
section
open Polynomial WeierstrassCurve
open scoped Polynomial.Bivariate RatFunc
namespace WeierstrassCurve.Affine
section Nontrivial
variable {R : Type*} [CommRing R] [Nontrivial R] (W : WeierstrassCurve.Affine R)
private theorem natDegree_norm_X :
    (Algebra.norm R[X] (algebraMap R[X] W.CoordinateRing Polynomial.X)).natDegree = 2 := by
  rw [Algebra.norm_algebraMap, finrank_coordinateRing, natDegree_X_pow]
private theorem natDegree_norm_mk_Y :
    (Algebra.norm R[X] (CoordinateRing.mk W Y)).natDegree = 3 := by
  have hY : CoordinateRing.mk W Y = (0 : R[X]) • 1 + (1 : R[X]) • CoordinateRing.mk W Y := by simp
  rw [hY, CoordinateRing.norm_smul_basis]
  compute_degree!
end Nontrivial
section DomainCore
variable {R : Type*} [CommRing R] [IsDomain R] (W : WeierstrassCurve.Affine R)
private theorem degree_norm_add_le (a₁ b₁ a₂ b₂ : R[X]) :
    (Algebra.norm R[X] ((a₁ + a₂) • (1 : W.CoordinateRing)
        + (b₁ + b₂) • CoordinateRing.mk W Y)).degree
      ≤ max (Algebra.norm R[X] (a₁ • 1 + b₁ • CoordinateRing.mk W Y)).degree
            (Algebra.norm R[X] (a₂ • 1 + b₂ • CoordinateRing.mk W Y)).degree := by
  rw [CoordinateRing.degree_norm_smul_basis, CoordinateRing.degree_norm_smul_basis,
    CoordinateRing.degree_norm_smul_basis, max_max_max_comm, max_add_add_right,
    ← smul_max_of_nonneg (Nat.zero_le 2), ← smul_max_of_nonneg (Nat.zero_le 2)]
  gcongr <;> exact degree_add_le _ _
private theorem natDegree_norm_add_le (a₁ b₁ a₂ b₂ : R[X]) :
    (Algebra.norm R[X] ((a₁ + a₂) • (1 : W.CoordinateRing)
        + (b₁ + b₂) • CoordinateRing.mk W Y)).natDegree
      ≤ max (Algebra.norm R[X] (a₁ • 1 + b₁ • CoordinateRing.mk W Y)).natDegree
            (Algebra.norm R[X] (a₂ • 1 + b₂ • CoordinateRing.mk W Y)).natDegree :=
  le_max_iff.2 <| (le_max_iff.1 <| degree_norm_add_le W a₁ b₁ a₂ b₂).imp natDegree_le_natDegree
    natDegree_le_natDegree
end DomainCore
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
private theorem exists_common_smul_basis_div (f g : W.FunctionField) :
    ∃ a₁ b₁ a₂ b₂ p : F[X], p ≠ 0 ∧
      f * algebraMap F[X] W.FunctionField p =
        algebraMap W.CoordinateRing W.FunctionField (a₁ • 1 + b₁ • CoordinateRing.mk W Y) ∧
      g * algebraMap F[X] W.FunctionField p =
        algebraMap W.CoordinateRing W.FunctionField (a₂ • 1 + b₂ • CoordinateRing.mk W Y) := by
  obtain ⟨u₁, u₂, ⟨-, p, hp, rfl⟩, h₁, h₂⟩ := IsLocalization.surj₂
    (Algebra.algebraMapSubmonoid W.CoordinateRing (nonZeroDivisors F[X])) W.FunctionField f g
  obtain ⟨a₁, b₁, rfl⟩ := CoordinateRing.exists_smul_basis_eq u₁
  obtain ⟨a₂, b₂, rfl⟩ := CoordinateRing.exists_smul_basis_eq u₂
  rw [← IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField] at h₁ h₂
  exact ⟨a₁, b₁, a₂, b₂, p, nonZeroDivisors.ne_zero hp, h₁, h₂⟩
private theorem intDegree_norm_add_le {f g : W.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0)
    (hfg : f + g ≠ 0) : (Algebra.norm (RatFunc F) (f + g)).intDegree
      ≤ max (Algebra.norm (RatFunc F) f).intDegree (Algebra.norm (RatFunc F) g).intDegree := by
  obtain ⟨a₁, b₁, a₂, b₂, p, hp, h₁, h₂⟩ := exists_common_smul_basis_div W f g
  have h₃ : (f + g) * algebraMap F[X] W.FunctionField p =
      algebraMap W.CoordinateRing W.FunctionField
        ((a₁ + a₂) • 1 + (b₁ + b₂) • CoordinateRing.mk W Y) := by grind [add_smul]
  rw [intDegree_norm_of_mul_eq W hf hp h₁, intDegree_norm_of_mul_eq W hg hp h₂,
    intDegree_norm_of_mul_eq W hfg hp h₃]
  grind [natDegree_norm_add_le]
open scoped Classical in
private theorem infinityPlace_add_le_max (x y : W.FunctionField) :
    RatFunc.inftyValuation F (Algebra.norm (RatFunc F) (x + y))
      ≤ max (RatFunc.inftyValuation F (Algebra.norm (RatFunc F) x))
            (RatFunc.inftyValuation F (Algebra.norm (RatFunc F) y)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · simp [hxy]
  have hN {f : W.FunctionField} (hf : f ≠ 0) : Algebra.norm (RatFunc F) f ≠ 0 :=
    (Algebra.norm_ne_zero_iff (R := RatFunc F)).mpr hf
  simp only [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero F (hN hx),
    RatFunc.inftyValuation_of_ne_zero F (hN hy), RatFunc.inftyValuation_of_ne_zero F (hN hxy)]
  exact le_max_iff.2 <| (le_max_iff.1 <| intDegree_norm_add_le W hx hy hxy).imp
    WithZero.exp_le_exp.2 WithZero.exp_le_exp.2
open scoped Classical in
noncomputable def infinityPlace : Valuation W.FunctionField (WithZero (Multiplicative ℤ)) where
  toFun f := RatFunc.inftyValuation F (Algebra.norm (RatFunc F) f)
  map_zero' := by rw [Algebra.norm_zero, map_zero]
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  map_add_le_max' := infinityPlace_add_le_max W
open scoped Classical in
theorem infinityPlace_apply (f : W.FunctionField) :
    infinityPlace W f = RatFunc.inftyValuation F (Algebra.norm (RatFunc F) f) := (rfl)
open scoped Classical in
private theorem infinityPlace_algebraMap_of_natDegree_norm {u : W.CoordinateRing} {n : ℕ}
    (hn : n ≠ 0) (h : (Algebra.norm F[X] u).natDegree = n) :
    infinityPlace W (algebraMap W.CoordinateRing W.FunctionField u) = WithZero.exp (n : ℤ) := by
  rw [infinityPlace_apply, RatFunc.inftyValuation_apply,
    Algebra.norm_localization (M := nonZeroDivisors F[X]),
    RatFunc.inftyValuation.polynomial F (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero (h ▸ hn))),
    h]
theorem infinityPlace.X :
    infinityPlace W (algebraMap W.CoordinateRing W.FunctionField
      (algebraMap F[X] W.CoordinateRing Polynomial.X)) = WithZero.exp 2 := by
  simpa using infinityPlace_algebraMap_of_natDegree_norm W two_ne_zero (natDegree_norm_X W)
theorem infinityPlace.mk_Y :
    infinityPlace W (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y))
      = WithZero.exp 3 := by
  simpa using infinityPlace_algebraMap_of_natDegree_norm W three_ne_zero (natDegree_norm_mk_Y W)
open scoped Classical in
@[simp]
theorem infinityPlace.algebraMap_eq_sq (r : RatFunc F) :
    infinityPlace W (algebraMap (RatFunc F) W.FunctionField r)
      = RatFunc.inftyValuation F r ^ 2 := by
  rw [infinityPlace_apply, Algebra.norm_algebraMap, finrank_functionField, map_pow]
open scoped Classical in
theorem infinityPlace_algebraMap_ratFunc {r : RatFunc F} (hr : r ≠ 0) :
    infinityPlace W (algebraMap (RatFunc F) W.FunctionField r) =
      WithZero.exp (2 * r.intDegree) := by
  rw [infinityPlace.algebraMap_eq_sq, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation_of_ne_zero F hr, ← WithZero.exp_nsmul]
  ring_nf
open scoped Classical in
theorem infinityPlace_algebraMap_polynomial {p : F[X]} (hp : p ≠ 0) :
    infinityPlace W (algebraMap F[X] W.FunctionField p) =
      WithZero.exp (2 * (p.natDegree : ℤ)) := by
  rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) W.FunctionField,
    infinityPlace_algebraMap_ratFunc W (by simpa using hp), RatFunc.intDegree_polynomial]
open scoped Classical in
theorem infinityPlace.C {c : F} (hc : c ≠ 0) :
    infinityPlace W (algebraMap (RatFunc F) W.FunctionField (RatFunc.C c)) = 1 := by
  rw [infinityPlace.algebraMap_eq_sq, RatFunc.inftyValuation.C F hc, one_pow]
instance : (infinityPlace W).IsTrivialOn F where
  eq_one c hc :=
    IsScalarTower.algebraMap_apply F (RatFunc F) W.FunctionField c ▸ infinityPlace.C W hc
instance : (infinityPlace W).IsNontrivial :=
  ⟨algebraMap W.CoordinateRing W.FunctionField (algebraMap F[X] W.CoordinateRing Polynomial.X),
    infinityPlace.X W ▸ ⟨WithZero.exp_ne_zero, by simp⟩⟩
@[simp]
theorem infinityPlace.adjoinRoot_of_X :
    infinityPlace W (algebraMap W.CoordinateRing W.FunctionField
      (AdjoinRoot.of W.polynomial Polynomial.X)) = WithZero.exp 2 :=
  infinityPlace.X W
@[simp]
theorem infinityPlace.adjoinRoot_root :
    infinityPlace W (algebraMap W.CoordinateRing W.FunctionField
      (AdjoinRoot.root W.polynomial)) = WithZero.exp 3 :=
  infinityPlace.mk_Y W
theorem infinityPlace.X_div_mk_Y :
    infinityPlace W (algebraMap W.CoordinateRing W.FunctionField
        (algebraMap F[X] W.CoordinateRing Polynomial.X) /
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)) = WithZero.exp (-1) := by
  rw [map_div₀, infinityPlace.X, infinityPlace.mk_Y, ← WithZero.exp_sub]
  norm_num
theorem infinityPlace.isUniformizer_X_div_mk_Y :
    (infinityPlace W).IsUniformizer (algebraMap W.CoordinateRing W.FunctionField
        (algebraMap F[X] W.CoordinateRing Polynomial.X) /
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)) := by
  rw [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range
      ⟨_, infinityPlace.X_div_mk_Y W⟩]
  exact infinityPlace.X_div_mk_Y W
@[simp]
theorem infinityPlace_ne_heightOneSpectrum_valuation [IsDedekindDomain W.CoordinateRing]
    (P : IsDedekindDomain.HeightOneSpectrum W.CoordinateRing) :
    infinityPlace W ≠ P.valuation W.FunctionField := by
  intro heq
  have hx := P.valuation_le_one (K := W.FunctionField)
    (algebraMap F[X] W.CoordinateRing Polynomial.X)
  rw [← heq, infinityPlace.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hx
  lia
end WeierstrassCurve.Affine
end
end

-- TauCeti.RingTheory.Valuation.RootMonic
section
section
namespace Valuation
open Polynomial
variable {L Γ : Type*} [Ring L] [LinearOrderedCommMonoidWithZero Γ] (ν : Valuation L Γ)
  {t a b : L}
lemma eq_one_of_mul_eq_one (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hab : ν (a * b) = 1) :
    ν a = 1 := by
  refine le_antisymm ha ?_
  calc (1 : Γ) = ν a * ν b := by rw [← map_mul, hab]
    _ ≤ ν a * 1 := by gcongr
    _ = ν a := mul_one _
lemma map_eval_eq_of_one_lt {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, ν (p.coeff i) ≤ 1) (ht : 1 < ν t) :
    ν (p.eval t) = ν t ^ p.natDegree := by
  nontriviality Γ
  set n := p.natDegree with _
  have h0 : ν t ≠ 0 := (zero_lt_one.trans ht).ne'
  have heval : p.eval t = (∑ i ∈ Finset.range n, p.coeff i * t ^ i) + t ^ n := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul]
  have hlt : ν (∑ i ∈ Finset.range n, p.coeff i * t ^ i) < ν (t ^ n) := by
    rw [map_pow]
    refine ν.map_sum_lt (pow_ne_zero n h0) fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    calc ν (p.coeff i * t ^ i) ≤ 1 * ν t ^ i := by
          rw [map_mul, map_pow]; gcongr; exact hcoeff i hi
      _ = ν t ^ i := one_mul _
      _ < ν t ^ n := pow_lt_pow_right₀ ht hi
  rw [heval, ν.map_add_eq_of_lt_right hlt, map_pow]
lemma le_one_of_root_monic {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, ν (p.coeff i) ≤ 1) (heq : p.eval t = 0) :
    ν t ≤ 1 := by
  nontriviality Γ
  by_contra! ht
  have h := ν.map_eval_eq_of_one_lt hp hcoeff ht
  rw [heq, map_zero] at h
  exact (pow_ne_zero _ (zero_lt_one.trans ht).ne') h.symm
section Quadratic
variable {c : L}
lemma map_quadratic_eq_of_one_lt (ha : ν a ≤ 1) (hc : ν c ≤ 1) (ht : 1 < ν t) :
    ν (t ^ 2 + a * t + c) = ν t ^ 2 := by
  nontriviality Γ
  have := domain_nontrivial ν ν.map_zero ν.map_one
  have hp : (X ^ 2 + C a * X + C c).Monic := by monicity!
  have hdeg : (X ^ 2 + C a * X + C c).natDegree = 2 := by compute_degree!
  have h := ν.map_eval_eq_of_one_lt hp (fun i hi ↦ by
    rw [hdeg] at hi
    interval_cases i <;> simp [ha, hc]) ht
  rw [hdeg] at h
  simpa [eval_X_pow] using h
lemma one_lt_map_sq_add_mul_sub_iff (ha : ν a ≤ 1) (hc : ν c ≤ 1) :
    1 < ν (t ^ 2 + a * t - c) ↔ 1 < ν t := by
  refine ⟨fun h ↦ ?_, fun ht ↦ ?_⟩
  · by_contra ht
    push Not at ht
    refine h.not_ge (ν.map_sub_le (ν.map_add_le ?_ ?_) hc)
    · rw [map_pow]
      exact pow_le_one₀ zero_le ht
    · rw [map_mul]
      exact mul_le_one' ha ht
  · rw [sub_eq_add_neg, map_quadratic_eq_of_one_lt ν ha (by rwa [Valuation.map_neg]) ht]
    exact lt_of_lt_of_le ht (by simpa using pow_le_pow_right₀ ht.le one_le_two)
end Quadratic
section Cubic
variable {c : L}
private lemma cubic_coeff_le_one (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hc : ν c ≤ 1) :
    ∀ i < (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree,
      ν ((X ^ 3 + C a * X ^ 2 + C b * X + C c).coeff i) ≤ 1 := by
  nontriviality Γ
  have := domain_nontrivial ν ν.map_zero ν.map_one
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  intro i hi
  rw [hdeg] at hi
  interval_cases i <;> simp [ha, hb, hc]
lemma map_cubic_eq_of_one_lt (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hc : ν c ≤ 1) (ht : 1 < ν t) :
    ν (t ^ 3 + a * t ^ 2 + b * t + c) = ν t ^ 3 := by
  nontriviality Γ
  have := domain_nontrivial ν ν.map_zero ν.map_one
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  have h := ν.map_eval_eq_of_one_lt hp (cubic_coeff_le_one ν ha hb hc) ht
  rw [hdeg] at h
  simpa [eval_X_pow] using h
lemma le_one_of_root_cubic (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hc : ν c ≤ 1)
    (heq : t ^ 3 + a * t ^ 2 + b * t + c = 0) :
    ν t ≤ 1 := by
  nontriviality Γ
  have := domain_nontrivial ν ν.map_zero ν.map_one
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  refine ν.le_one_of_root_monic hp (cubic_coeff_le_one ν ha hb hc) ?_
  simpa [eval_X_pow] using heq
end Cubic
section CubicDerivative
variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (ν : Valuation L Γ)
  {t a b c : L}
lemma map_cubic_deriv_eq_one (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hc : ν c ≤ 1)
    (heq : t ^ 3 + a * t ^ 2 + b * t + c = 0)
    (hd : ν (a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c) = 1) :
    ν (3 * t ^ 2 + 2 * a * t + b) = 1 := by
  have ht : t ∈ ν.integer := ν.le_one_of_root_cubic ha hb hc heq
  have ha' : a ∈ ν.integer := ha
  have hb' : b ∈ ν.integer := hb
  have hc' : c ∈ ν.integer := hc
  refine ν.eq_one_of_mul_eq_one (b := (2 * a ^ 2 - 6 * b) * t ^ 2
      + (2 * a ^ 3 - 7 * a * b + 9 * c) * t + (a ^ 2 * b - 4 * b ^ 2 + 3 * a * c))
    (add_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem ht 2))
      (mul_mem (mul_mem (ofNat_mem _ 2) ha') ht)) hb') ?_ ?_
  · refine add_mem (add_mem (mul_mem ?_ (pow_mem ht 2)) (mul_mem ?_ ht)) ?_
    · exact sub_mem (mul_mem (ofNat_mem _ 2) (pow_mem ha' 2)) (mul_mem (ofNat_mem _ 6) hb')
    · exact add_mem (sub_mem (mul_mem (ofNat_mem _ 2) (pow_mem ha' 3))
        (mul_mem (mul_mem (ofNat_mem _ 7) ha') hb')) (mul_mem (ofNat_mem _ 9) hc')
    · exact add_mem (sub_mem (mul_mem (pow_mem ha' 2) hb')
        (mul_mem (ofNat_mem _ 4) (pow_mem hb' 2))) (mul_mem (mul_mem (ofNat_mem _ 3) ha') hc')
  · convert hd using 2
    linear_combination (-(18 * b - 6 * a ^ 2) * t - (15 * a * b - 4 * a ^ 3 - 27 * c)) * heq
end CubicDerivative
end Valuation
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ValuationIntegrality
section
section
open WithZero
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F]
section TrivialBase
variable {F : Type*} [CommRing F]
variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Algebra F K]
  (v : Valuation K Γ₀) [v.IsTrivialOn F]
instance isIntegral_baseChange (W : WeierstrassCurve F) :
    WeierstrassCurve.IsIntegral v.valuationSubring (W⁄K) where
  integral :=
    ⟨{ a₁ := ⟨algebraMap F K W.a₁,
         Valuation.IsTrivialOn.valuation_algebraMap_le_one (A := F) v W.a₁⟩
       a₂ := ⟨algebraMap F K W.a₂,
         Valuation.IsTrivialOn.valuation_algebraMap_le_one (A := F) v W.a₂⟩
       a₃ := ⟨algebraMap F K W.a₃,
         Valuation.IsTrivialOn.valuation_algebraMap_le_one (A := F) v W.a₃⟩
       a₄ := ⟨algebraMap F K W.a₄,
         Valuation.IsTrivialOn.valuation_algebraMap_le_one (A := F) v W.a₄⟩
       a₆ := ⟨algebraMap F K W.a₆,
         Valuation.IsTrivialOn.valuation_algebraMap_le_one (A := F) v W.a₆⟩ }, rfl⟩
end TrivialBase
section Equation
variable {F Γ₀ : Type*} [CommRing F] [LinearOrderedCommMonoidWithZero Γ₀]
  (v : Valuation F Γ₀) {W : Affine F}
private lemma valuation_lhs_eq_rhs {x y : F} (hxy : W.Equation x y) :
    v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) = v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) :=
  congrArg v (by simpa only [add_assoc] using (W.equation_iff x y).mp hxy)
end Equation
section Coefficients
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) {W : Affine F}
section Integral
variable [WeierstrassCurve.IsIntegral v.valuationSubring W]
@[simp]
theorem coe_integralModel_a₁ : ((integralModel v.valuationSubring W).a₁ : F) = W.a₁ := by
  simpa using integralModel_a₁_eq v.valuationSubring W
@[simp]
theorem coe_integralModel_a₂ : ((integralModel v.valuationSubring W).a₂ : F) = W.a₂ := by
  simpa using integralModel_a₂_eq v.valuationSubring W
@[simp]
theorem coe_integralModel_a₃ : ((integralModel v.valuationSubring W).a₃ : F) = W.a₃ := by
  simpa using integralModel_a₃_eq v.valuationSubring W
@[simp]
theorem coe_integralModel_a₄ : ((integralModel v.valuationSubring W).a₄ : F) = W.a₄ := by
  simpa using integralModel_a₄_eq v.valuationSubring W
@[simp]
theorem coe_integralModel_a₆ : ((integralModel v.valuationSubring W).a₆ : F) = W.a₆ := by
  simpa using integralModel_a₆_eq v.valuationSubring W
theorem valuation_a₁_le_one : v W.a₁ ≤ 1 := by
  rw [← coe_integralModel_a₁ v]; exact (integralModel v.valuationSubring W).a₁.2
theorem valuation_a₂_le_one : v W.a₂ ≤ 1 := by
  rw [← coe_integralModel_a₂ v]; exact (integralModel v.valuationSubring W).a₂.2
theorem valuation_a₃_le_one : v W.a₃ ≤ 1 := by
  rw [← coe_integralModel_a₃ v]; exact (integralModel v.valuationSubring W).a₃.2
theorem valuation_a₄_le_one : v W.a₄ ≤ 1 := by
  rw [← coe_integralModel_a₄ v]; exact (integralModel v.valuationSubring W).a₄.2
theorem valuation_a₆_le_one : v W.a₆ ≤ 1 := by
  rw [← coe_integralModel_a₆ v]; exact (integralModel v.valuationSubring W).a₆.2
private lemma valuation_rhs_eq {x : F} (hA1 : 1 < v x) :
    v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) = v x ^ 3 := by
  convert v.map_cubic_eq_of_one_lt (valuation_a₂_le_one (W := W) v)
    (valuation_a₄_le_one (W := W) v) (valuation_a₆_le_one (W := W) v) hA1 using 2
  ring
private lemma valuation_lhs_eq {x y : F} (hAB : v x < v y) (hB1 : 1 < v y) :
    v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) = v y ^ 2 := by
  set B := v y
  have h2 : v (W.a₁ * x * y) < B ^ 2 := by
    rw [map_mul, map_mul]
    calc v W.a₁ * v x * B ≤ 1 * v x * B :=
        mul_le_mul' (mul_le_mul' (valuation_a₁_le_one v) le_rfl) le_rfl
      _ = v x * B := by rw [one_mul]
      _ < B * B := mul_lt_mul_of_pos_right hAB (zero_lt_one.trans hB1)
      _ = B ^ 2 := (sq B).symm
  have h3 : v (W.a₃ * y) < B ^ 2 := by
    rw [map_mul]
    calc v W.a₃ * B ≤ 1 * B := mul_le_mul' (valuation_a₃_le_one v) le_rfl
      _ = B ^ 1 := by rw [one_mul, pow_one]
      _ < B ^ 2 := pow_lt_pow_right₀ hB1 (by lia)
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_pow]; exact v.map_add_lt h2 h3), map_pow]
private lemma valuation_lhs_le {x y : F} {C : Γ₀} (hxC : v x ≤ C) (hyC : v y ≤ C) (h1C : 1 ≤ C) :
    v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) ≤ C ^ 2 := by
  refine v.map_add_le ?_ (v.map_add_le ?_ ?_)
  · rw [map_pow]
    exact pow_le_pow_left' hyC 2
  · rw [map_mul, map_mul]
    calc v W.a₁ * v x * v y ≤ 1 * C * C :=
        mul_le_mul' (mul_le_mul' (valuation_a₁_le_one v) hxC) hyC
      _ = C ^ 2 := by rw [one_mul, sq]
  · rw [map_mul]
    calc v W.a₃ * v y ≤ 1 * C := mul_le_mul' (valuation_a₃_le_one v) hyC
      _ = C := one_mul C
      _ ≤ C ^ 2 := le_self_pow h1C (by lia)
theorem valuation_x_lt_valuation_y {x y : F} (hxy : W.Equation x y) (hx : 1 < v x) :
    v x < v y := by
  by_contra hle
  rw [not_lt] at hle
  have hbound := valuation_lhs_le (W := W) v le_rfl hle hx.le
  rw [valuation_lhs_eq_rhs v hxy, valuation_rhs_eq (W := W) v hx] at hbound
  exact absurd hbound (not_le.2 (pow_lt_pow_right₀ hx (by lia)))
theorem valuation_y_sq_eq_valuation_x_cube {x y : F} (hxy : W.Equation x y) (hx : 1 < v x) :
    v y ^ 2 = v x ^ 3 := by
  have hlt := valuation_x_lt_valuation_y v hxy hx
  rw [← valuation_lhs_eq (W := W) v hlt (hx.trans hlt), valuation_lhs_eq_rhs v hxy,
    valuation_rhs_eq (W := W) v hx]
@[simp]
theorem equation_integralModel_iff {x y : v.valuationSubring} :
    (integralModel v.valuationSubring W).toAffine.Equation x y ↔ W.Equation x y := by
  have h : ((integralModel v.valuationSubring W).baseChange F).toAffine.Equation x y ↔
      W.Equation x y := by
    rw [baseChange_integralModel_eq]
  exact (map_equation _ Subtype.val_injective x y).symm.trans h
@[simp]
theorem nonsingular_integralModel_iff {x y : v.valuationSubring} :
    (integralModel v.valuationSubring W).toAffine.Nonsingular x y ↔ W.Nonsingular x y := by
  have h : ((integralModel v.valuationSubring W).baseChange F).toAffine.Nonsingular x y ↔
      W.Nonsingular x y := by
    rw [baseChange_integralModel_eq]
  exact (map_nonsingular _ Subtype.val_injective x y).symm.trans h
theorem coe_negY_integralModel (x y : v.valuationSubring) :
    (((integralModel v.valuationSubring W).toAffine.negY x y : v.valuationSubring) : F) =
      W.negY x y := by
  conv_rhs => rw [← baseChange_integralModel_eq v.valuationSubring W]
  exact (map_negY (algebraMap v.valuationSubring F) x y).symm
theorem coe_addX_integralModel (x₁ x₂ ℓ : v.valuationSubring) :
    (((integralModel v.valuationSubring W).toAffine.addX x₁ x₂ ℓ : v.valuationSubring) : F) =
      W.addX x₁ x₂ ℓ := by
  conv_rhs => rw [← baseChange_integralModel_eq v.valuationSubring W]
  exact (map_addX (algebraMap v.valuationSubring F) x₁ x₂ ℓ).symm
@[simp]
theorem coe_addY_integralModel (x₁ x₂ y₁ ℓ : v.valuationSubring) :
    (((integralModel v.valuationSubring W).toAffine.addY x₁ x₂ y₁ ℓ : v.valuationSubring) : F) =
      W.addY x₁ x₂ y₁ ℓ := by
  conv_rhs => rw [← baseChange_integralModel_eq v.valuationSubring W]
  exact (map_addY (algebraMap v.valuationSubring F) x₁ y₁ x₂ ℓ).symm
theorem valuation_le_one_of_valuation_addX_le_one {x₁ x₂ ℓ : F} (h₁ : v x₁ ≤ 1)
    (h₂ : v x₂ ≤ 1) (h₃ : v (W.addX x₁ x₂ ℓ) ≤ 1) : v ℓ ≤ 1 := by
  by_contra! hℓ
  have hsum : ℓ * (ℓ + W.a₁) = W.addX x₁ x₂ ℓ + W.a₂ + x₁ + x₂ := by
    rw [addX]
    ring
  have hle : v (ℓ * (ℓ + W.a₁)) ≤ 1 := by
    rw [hsum]
    exact v.map_add_le (v.map_add_le (v.map_add_le h₃ (valuation_a₂_le_one v)) h₁) h₂
  rw [map_mul, v.map_add_eq_of_lt_left ((valuation_a₁_le_one v).trans_lt hℓ)] at hle
  exact hle.not_gt (one_lt_mul_self_iff.mpr hℓ)
theorem valuation_y_le_one_of_valuation_x_le_one {x y : F} (hxy : W.Equation x y)
    (hx : v x ≤ 1) : v y ≤ 1 := by
  have hxy' : ((integralModel v.valuationSubring W).baseChange F).toAffine.Equation x y := by
    rw [baseChange_integralModel_eq]; exact hxy
  have hy :=
    WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x _ hxy'
      (isIntegral_algebraMap
        (x := (⟨x, (Valuation.mem_valuationSubring_iff v x).mpr hx⟩ : v.valuationSubring)))
  exact (Valuation.valuationSubring.integers v).isIntegral_iff_v_le_one.mp hy
end Integral
end Coefficients
section Discrete
variable (v : Valuation F ℤᵐ⁰) {W : Affine F}
section Integral
variable [WeierstrassCurve.IsIntegral v.valuationSubring W]
private lemma valuation_ne_exp_one {x y : F} (hxy : W.Equation x y) : v x ≠ exp (1 : ℤ) := by
  intro hx
  have h := congrArg log (valuation_y_sq_eq_valuation_x_cube v hxy (by simp [hx]))
  simp only [hx, log_pow, log_exp, nsmul_eq_mul] at h
  omega
private lemma valuation_x_le_one_of_lt_exp_two {x y : F} (hxy : W.Equation x y)
    (hx : v x < exp (2 : ℤ)) : v x ≤ 1 := by
  rcases eq_or_ne (v x) 0 with h0 | h0
  · exact h0 ▸ zero_le
  · obtain ⟨a, ha⟩ : ∃ a : ℤ, v x = exp a := ⟨_, (exp_log h0).symm⟩
    have ha1 : a ≤ 1 := by
      by_contra hlt
      exact absurd (ha ▸ exp_le_exp.mpr (by lia : (2 : ℤ) ≤ a)) (not_le.mpr hx)
    rcases eq_or_lt_of_le ha1 with h1 | h1
    · exact absurd (by rw [ha, h1]) (valuation_ne_exp_one v hxy)
    · rw [ha]
      exact exp_le_one_iff.mpr (by lia)
theorem valuation_x_le_one_and_valuation_y_le_one_of_valuation_x_lt_exp_two {x y : F}
    (hxy : W.Equation x y) (hx : v x < exp (2 : ℤ)) : v x ≤ 1 ∧ v y ≤ 1 := by
  have hA1 := valuation_x_le_one_of_lt_exp_two v hxy hx
  exact ⟨hA1, valuation_y_le_one_of_valuation_x_le_one v hxy hA1⟩
end Integral
end Discrete
end WeierstrassCurve.Affine
end
end

-- TauCeti.RingTheory.Valuation.ValuationSubring
section
section
open IsLocalRing
namespace ValuationSubring
variable {K L : Type*} [Field K] [Field L]
@[simp]
theorem mem_nonunits_comap {A : ValuationSubring L} {f : K →+* L} {x : K} :
    x ∈ (A.comap f).nonunits ↔ f x ∈ A.nonunits := by
  simp [mem_nonunits_iff_or, map_inv₀]
theorem valuation_map_eq_one {O : ValuationSubring K} {W : ValuationSubring L} {f : K →+* L}
    (hW : O ≤ W.comap f) {a : K} (ha : O.valuation a = 1) : W.valuation (f a) = 1 := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have h₁ : W.valuation (f a) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr (hW ((O.valuation_le_one_iff a).mp ha.le))
  have h₂ : W.valuation (f a⁻¹) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr
      (hW ((O.valuation_le_one_iff _).mp (by rw [map_inv₀, ha, inv_one])))
  have hmul : W.valuation (f a) * W.valuation (f a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
  by_contra hne
  exact (mul_lt_one_of_lt_of_le (lt_of_le_of_ne h₁ hne) h₂).ne hmul
theorem exists_ne_zero_and_div_mem (O : ValuationSubring K) {ι : Type*} {s : Finset ι}
    {g : ι → K} (h : ∃ i ∈ s, g i ≠ 0) : ∃ k ∈ s, g k ≠ 0 ∧ ∀ i ∈ s, g i / g k ∈ O := by
  obtain ⟨i₀, hi₀s, hi₀⟩ := h
  obtain ⟨k, hks, hkmax⟩ := s.exists_max_image (fun i ↦ O.valuation (g i)) ⟨i₀, hi₀s⟩
  have hgk : g k ≠ 0 := by
    intro hk
    have := hkmax i₀ hi₀s
    rw [hk, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hi₀ this
  refine ⟨k, hks, hgk, fun i hi ↦ ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (hkmax i hi) zero_le
theorem eq_of_le_of_nonunits_le {A B : ValuationSubring K} (h : A ≤ B)
    (h' : A.nonunits ≤ B.nonunits) : A = B :=
  nonunits_injective (le_antisymm h' (nonunits_le_nonunits.mpr h))
theorem isLocalHom_restrict (A : ValuationSubring L) (f : K →+* L) {B : ValuationSubring K}
    (hB : B = A.comap f) : IsLocalHom (f.restrict B A fun _ hx ↦ mem_comap.mp (hB ▸ hx)) := by
  refine ⟨fun ⟨x, hx⟩ ha ↦ ?_⟩
  subst hB
  rw [← notMem_maximalIdeal, ← coe_mem_nonunits_iff] at ha ⊢
  exact mem_nonunits_comap.not.mpr ha
theorem comap_eq_of_map_maximalIdeal_le {S : Type*} [CommRing S]
    {V : ValuationSubring K} {W : ValuationSubring L} (ι : V →+* S) (ψ : S →+* L) {Q : Ideal S}
    (hQ : (maximalIdeal V).map ι ≤ Q) (hmem : ∀ s, ψ s ∈ W) (hnon : ∀ s ∈ Q, ψ s ∈ W.nonunits)
    (g : K →+* L) (hg : ∀ v : V, g v = ψ (ι v)) : W.comap g = V := by
  refine (eq_of_le_of_nonunits_le (fun x hx ↦ ?_) fun x hx ↦ ?_).symm
  · simpa only [mem_comap, hg ⟨x, hx⟩] using hmem (ι ⟨x, hx⟩)
  · simpa only [mem_nonunits_comap, hg ⟨x, nonunits_subset hx⟩] using
      hnon _ (hQ (Ideal.mem_map_of_mem _ (coe_mem_nonunits_iff.mp hx)))
end ValuationSubring
end
end

-- TauCeti.RingTheory.Valuation.LinearIndependent
section
section
namespace Valuation
variable {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]
theorem linearIndependent_of_map_smul_ne {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    (v : Valuation B Γ₀) {ι : Type*} {f : ι → B} (hf : ∀ i (a : A), a ≠ 0 → v (a • f i) ≠ 0)
    (hne : ∀ i j, i ≠ j → ∀ a b : A, a ≠ 0 → b ≠ 0 → v (a • f i) ≠ v (b • f j)) :
    LinearIndependent A f := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  set t := s.filter fun i ↦ g i ≠ 0 with ht
  have hit : i ∈ t := Finset.mem_filter.mpr ⟨hi, hgi⟩
  have hsum' : ∑ i ∈ t, g i • f i = 0 := by
    rw [← hsum, ht]
    exact Finset.sum_filter_of_ne fun i _ h hg ↦ h (by rw [hg, zero_smul])
  obtain ⟨j, hjt, hmax⟩ := t.exists_max_image (fun i ↦ v (g i • f i)) ⟨i, hit⟩
  have hgj : g j ≠ 0 := (Finset.mem_filter.mp hjt).2
  have hlt : ∀ i ∈ t \ {j}, v (g i • f i) < v (g j • f j) := fun i hi ↦ by
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    exact lt_of_le_of_ne (hmax i hi.1) (hne i j hi.2 _ _ (Finset.mem_filter.mp hi.1).2 hgj)
  have h := v.map_sum_eq_of_lt hjt hlt
  rw [hsum', v.map_zero] at h
  exact hf j (g j) hgj h.symm
theorem linearIndependent_of_map_lt {K C : Type*} [Field K] [Ring C] [Algebra K C]
    {O : ValuationSubring K} {ι : Type*} {Γ : ι → Type*}
    [∀ i, LinearOrderedCommMonoidWithZero (Γ i)] (v : ∀ i, Valuation C (Γ i))
    (hO : ∀ i, ∀ a ∈ O, v i (algebraMap K C a) ≤ 1) {e : ι → C} (he : ∀ i, v i (e i) ≠ 0)
    (hlt : ∀ i j, j ≠ i → v i (e j) < v i (e i)) : LinearIndependent K e := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i₀ hi₀
  by_contra hne
  obtain ⟨k, hks, hgk, hO'⟩ := O.exists_ne_zero_and_div_mem ⟨i₀, hi₀, hne⟩
  have hsum : e k + ∑ i ∈ s.erase k, (g i / g k) • e i = 0 := by
    have h := congrArg ((g k)⁻¹ • ·) hg
    simp only [smul_zero, Finset.smul_sum, smul_smul] at h
    rw [← Finset.add_sum_erase _ _ hks, inv_mul_cancel₀ hgk, one_smul] at h
    simpa only [div_eq_inv_mul] using h
  have hlt' : v k (∑ i ∈ s.erase k, (g i / g k) • e i) < v k (e k) := by
    refine Valuation.map_sum_lt _ (he k) fun i hi ↦ ?_
    rw [Algebra.smul_def, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hO k _ (hO' i (Finset.mem_of_mem_erase hi))))
      (hlt k i (Finset.ne_of_mem_erase hi))
  have := (v k).map_add_eq_of_lt_left hlt'
  rw [hsum, map_zero] at this
  exact he k this.symm
end Valuation
end
end

-- TauCeti.RingTheory.Valuation.IsTrivialOn
section
section
namespace Valuation
variable {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]
instance IsTrivialOn.comap {A B C : Type*} [CommSemiring A] [Ring B] [Ring C] [Algebra A B]
    [Algebra A C] (v : Valuation C Γ₀) (f : B →ₐ[A] C) [v.IsTrivialOn A] :
    (v.comap f.toRingHom).IsTrivialOn A where
  eq_one a ha := by simpa using Valuation.IsTrivialOn.eq_one (v := v) a ha
theorem linearIndependent_of_injective {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    (v : Valuation B Γ₀) [v.IsTrivialOn A] {ι : Type*} {f : ι → B} (hf : ∀ i, v (f i) ≠ 0)
    (hinj : Function.Injective (v ∘ f)) : LinearIndependent A f := by
  have hval : ∀ i (a : A), a ≠ 0 → v (a • f i) = v (f i) := fun i a ha ↦ by
    rw [Algebra.smul_def, v.map_mul, IsTrivialOn.eq_one (v := v) a ha, one_mul]
  refine v.linearIndependent_of_map_smul_ne (fun i a ha ↦ by rw [hval i a ha]; exact hf i)
    fun i j hij a b ha hb ↦ ?_
  rw [hval i a ha, hval j b hb]
  exact fun h ↦ hij (hinj h)
end Valuation
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.Unique
section
section
open Polynomial WeierstrassCurve
open scoped Polynomial.Bivariate RatFunc
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  {W : WeierstrassCurve.Affine F} (v : Valuation W.FunctionField Γ)
private theorem comap_ratFuncX :
    (v.comap (algebraMap (RatFunc F) W.FunctionField)) RatFunc.X
      = v (algebraMap F[X] W.FunctionField Polynomial.X) := by
  rw [Valuation.comap_apply, ← RatFunc.algebraMap_X,
    ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) W.FunctionField]
section Trivial
variable [v.IsTrivialOn F]
local instance : (v.comap (algebraMap (RatFunc F) W.FunctionField)).IsTrivialOn F :=
  Valuation.IsTrivialOn.comap v (IsScalarTower.toAlgHom F (RatFunc F) W.FunctionField)
variable (hx : 1 < v (algebraMap F[X] W.FunctionField Polynomial.X))
include hx
theorem val_algebraMap_eq_zpow_intDegree {A : RatFunc F} (hA : A ≠ 0) :
    v (algebraMap (RatFunc F) W.FunctionField A)
      = v (algebraMap F[X] W.FunctionField Polynomial.X) ^ A.intDegree := by
  have h := RatFunc.valuation_eq_valuation_X_zpow_intDegree_of_one_lt_valuation_X
    (v := v.comap (algebraMap (RatFunc F) W.FunctionField)) (by rw [comap_ratFuncX]; exact hx) hA
  rwa [Valuation.comap_apply, comap_ratFuncX] at h
theorem val_algebraMap_eq_pow_natDegree {p : F[X]} (hp : p ≠ 0) :
    v (algebraMap F[X] W.FunctionField p)
      = v (algebraMap F[X] W.FunctionField Polynomial.X) ^ p.natDegree := by
  have hA : algebraMap F[X] (RatFunc F) p ≠ 0 :=
    fun h ↦ hp (FaithfulSMul.algebraMap_injective F[X] (RatFunc F) (by simpa using h))
  have := val_algebraMap_eq_zpow_intDegree v hx hA
  rw [← IsScalarTower.algebraMap_apply F[X] (RatFunc F) W.FunctionField,
    RatFunc.intDegree_polynomial, zpow_natCast] at this
  exact this
theorem val_algebraMap_le_pow {p : F[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    v (algebraMap F[X] W.FunctionField p)
      ≤ v (algebraMap F[X] W.FunctionField Polynomial.X) ^ n := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · rw [val_algebraMap_eq_pow_natDegree v hx hp0]
    exact pow_le_pow_right₀ hx.le hp
end Trivial
section Relation
variable (W)
theorem mk_Y_mul_add_eq :
    algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) *
        (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)
          + algebraMap F[X] W.FunctionField (Polynomial.C W.a₁ * Polynomial.X + Polynomial.C W.a₃))
      = algebraMap F[X] W.FunctionField
          (Polynomial.X ^ 3 + Polynomial.C W.a₂ * Polynomial.X ^ 2
            + Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆) := by
  have hY : CoordinateRing.mk W Y * (CoordinateRing.mk W Y
      + algebraMap F[X] W.CoordinateRing (Polynomial.C W.a₁ * Polynomial.X + Polynomial.C W.a₃))
      = algebraMap F[X] W.CoordinateRing (Polynomial.X ^ 3 + Polynomial.C W.a₂ * Polynomial.X ^ 2
          + Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆) := by
    rw [← WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap,
      ← WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap, ← map_add, ← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr ⟨1, by rw [polynomial]; ring1⟩
  rw [IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField,
    IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField, ← map_add, ← map_mul, hY]
end Relation
section Decompose
variable (W)
theorem exists_ratFunc_add_mul_mk_Y (z : W.FunctionField) :
    ∃ A B : RatFunc F, algebraMap (RatFunc F) W.FunctionField A
      + algebraMap (RatFunc F) W.FunctionField B *
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) = z := by
  obtain ⟨⟨u, ⟨-, p, hp, rfl⟩⟩, h⟩ := IsLocalization.surj
    (Algebra.algebraMapSubmonoid W.CoordinateRing (nonZeroDivisors F[X])) z
  obtain ⟨a, b, rfl⟩ := CoordinateRing.exists_smul_basis_eq u
  have hp0 : algebraMap F[X] W.FunctionField p ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F[X] W.FunctionField)).2
      (nonZeroDivisors.ne_zero hp)
  rw [← IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField, Algebra.smul_def,
    Algebra.smul_def, map_add, map_mul, map_mul, map_one, mul_one,
    ← IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField,
    ← IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField] at h
  refine ⟨algebraMap F[X] (RatFunc F) a / algebraMap F[X] (RatFunc F) p,
    algebraMap F[X] (RatFunc F) b / algebraMap F[X] (RatFunc F) p, ?_⟩
  rw [map_div₀, map_div₀, ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) W.FunctionField,
    ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) W.FunctionField,
    ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) W.FunctionField]
  field_simp
  linear_combination -h
end Decompose
section PoleOrders
variable [v.IsTrivialOn F]
  (hx : 1 < v (algebraMap F[X] W.FunctionField Polynomial.X))
include hx
theorem val_X_lt_val_mk_Y :
    v (algebraMap F[X] W.FunctionField Polynomial.X)
      < v (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)) := by
  have h := valuation_x_lt_valuation_y (W := (W⁄W.FunctionField).toAffine) v
    (equation_genericX_genericY W) (by rwa [genericX_eq_algebraMap])
  rwa [genericX_eq_algebraMap, genericY_def] at h
theorem val_mk_Y_sq :
    v (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)) ^ 2
      = v (algebraMap F[X] W.FunctionField Polynomial.X) ^ 3 := by
  have h := valuation_y_sq_eq_valuation_x_cube (W := (W⁄W.FunctionField).toAffine) v
    (equation_genericX_genericY W) (by rwa [genericX_eq_algebraMap])
  rwa [genericX_eq_algebraMap, genericY_def] at h
omit [v.IsTrivialOn F] in
private theorem ne_zero_val_X : v (algebraMap F[X] W.FunctionField Polynomial.X) ≠ 0 :=
  (zero_lt_one.trans hx).ne'
private theorem val_mul_mk_Y_sq {B : RatFunc F} (hB : B ≠ 0) :
    v (algebraMap (RatFunc F) W.FunctionField B *
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)) ^ 2
      = v (algebraMap F[X] W.FunctionField Polynomial.X) ^ (2 * B.intDegree + 3) := by
  rw [map_mul, mul_pow, val_algebraMap_eq_zpow_intDegree v hx hB, val_mk_Y_sq v hx,
    ← zpow_natCast (v (algebraMap F[X] W.FunctionField Polynomial.X)) 3,
    ← zpow_natCast (v (algebraMap F[X] W.FunctionField Polynomial.X) ^ B.intDegree) 2,
    ← zpow_mul, ← zpow_add₀ (ne_zero_val_X v hx)]
  congr 1
  push_cast
  ring
private theorem val_mul_mk_Y_le_one_iff {B : RatFunc F} (hB : B ≠ 0) :
    v (algebraMap (RatFunc F) W.FunctionField B *
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)) ≤ 1
      ↔ 2 * B.intDegree + 3 ≤ 0 := by
  rw [← sq_le_one_iff₀ zero_le, val_mul_mk_Y_sq v hx hB, zpow_le_one_iff_right₀ hx]
private theorem val_algebraMap_le_one_iff {A : RatFunc F} (hA : A ≠ 0) :
    v (algebraMap (RatFunc F) W.FunctionField A) ≤ 1 ↔ A.intDegree ≤ 0 := by
  rw [val_algebraMap_eq_zpow_intDegree v hx hA, zpow_le_one_iff_right₀ hx]
theorem val_add_mul_mk_Y (A B : RatFunc F) :
    v (algebraMap (RatFunc F) W.FunctionField A
        + algebraMap (RatFunc F) W.FunctionField B *
          algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y))
      = max (v (algebraMap (RatFunc F) W.FunctionField A))
          (v (algebraMap (RatFunc F) W.FunctionField B *
            algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y))) := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  refine v.map_add_of_distinct_val fun heq ↦ ?_
  have hsq : v (algebraMap F[X] W.FunctionField Polynomial.X) ^ (2 * A.intDegree)
      = v (algebraMap F[X] W.FunctionField Polynomial.X) ^ (2 * B.intDegree + 3) := by
    rw [← val_mul_mk_Y_sq v hx hB, ← heq, val_algebraMap_eq_zpow_intDegree v hx hA,
      ← zpow_natCast (v (algebraMap F[X] W.FunctionField Polynomial.X) ^ A.intDegree) 2,
      ← zpow_mul]
    congr 1
    push_cast
    ring
  have := zpow_right_injective₀ (zero_lt_one.trans hx) hx.ne' hsq
  omega
theorem val_add_mul_mk_Y_le_one_iff (A B : RatFunc F) :
    v (algebraMap (RatFunc F) W.FunctionField A
        + algebraMap (RatFunc F) W.FunctionField B *
          algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)) ≤ 1
      ↔ (A = 0 ∨ A.intDegree ≤ 0) ∧ (B = 0 ∨ 2 * B.intDegree + 3 ≤ 0) := by
  rw [val_add_mul_mk_Y v hx, max_le_iff]
  refine and_congr ?_ ?_
  · rcases eq_or_ne A 0 with rfl | hA
    · simp
    · simpa [hA] using val_algebraMap_le_one_iff v hx hA
  · rcases eq_or_ne B 0 with rfl | hB
    · simp
    · simpa [hB] using val_mul_mk_Y_le_one_iff v hx hB
end PoleOrders
section Main
variable (W)
theorem one_lt_infinityPlace_X :
    1 < infinityPlace W (algebraMap F[X] W.FunctionField Polynomial.X) := by
  rw [IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField, infinityPlace.X,
    ← WithZero.exp_zero]
  exact WithZero.exp_lt_exp.2 (by norm_num)
variable {W}
theorem isEquiv_infinityPlace_of_one_lt [v.IsTrivialOn F]
    (hx : 1 < v (algebraMap F[X] W.FunctionField Polynomial.X)) :
    v.IsEquiv (infinityPlace W) := by
  refine Valuation.isEquiv_iff_val_le_one.mpr fun {z} ↦ ?_
  obtain ⟨A, B, rfl⟩ := exists_ratFunc_add_mul_mk_Y W z
  rw [val_add_mul_mk_Y_le_one_iff v hx, val_add_mul_mk_Y_le_one_iff _ (one_lt_infinityPlace_X W)]
end Main
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.XYIdealMaximal
section
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
section
namespace TauCeti
end TauCeti
open TauCeti
section
section CommRing
variable {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R}
@[simp]
lemma WeierstrassCurve.Affine.CoordinateRing.XYIdeal_ne_bot [Nontrivial R]
    (x : R) (y : R[X]) : CoordinateRing.XYIdeal W x y ≠ ⊥ := fun hbot => by
  have hmem : CoordinateRing.XClass W x ∈ CoordinateRing.XYIdeal W x y :=
    Ideal.subset_span (Set.mem_insert _ _)
  rw [hbot, Ideal.mem_bot] at hmem
  exact CoordinateRing.XClass_ne_zero x hmem
@[simp]
theorem WeierstrassCurve.Affine.CoordinateRing.mk_mem_XYIdeal_iff
    {x : R} {y : R[X]} (h : (W.polynomial.eval y).eval x = 0) (p : R[X][Y]) :
    CoordinateRing.mk W p ∈ CoordinateRing.XYIdeal W x y ↔ (p.eval y).eval x = 0 := by
  have hle : Ideal.span {W.polynomial} ≤ Ideal.span {C (X - C x), Y - C y} :=
    (Ideal.span_singleton_le_iff_mem _).mpr
      (mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero.mpr h)
  rw [CoordinateRing.XYIdeal, CoordinateRing.XClass, CoordinateRing.YClass,
    ← Set.image_pair, ← Ideal.map_span]
  exact (Ideal.mem_quotient_iff_mem hle).trans
    mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero
section EvalKernel
variable {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} {x : R}
@[simp]
theorem WeierstrassCurve.Affine.CoordinateRing.ker_evalAlgHom_eq_XYIdeal {y : R}
    (h : (W⁄R).toAffine.Equation x y) :
    RingHom.ker (CoordinateRing.evalAlgHom h : W.CoordinateRing →+* R) =
      CoordinateRing.XYIdeal W x (C y) := by
  have hself : (W⁄R) = W := WeierstrassCurve.map_id W
  have h' : W.Equation x y := by rw [← hself]; exact h
  ext f
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective f
  rw [RingHom.mem_ker, RingHom.coe_coe, CoordinateRing.evalAlgHom_mk,
    CoordinateRing.mk_mem_XYIdeal_iff h']
  simp only [Algebra.algebraMap_self, Polynomial.mapRingHom_id, Polynomial.map_id]
theorem WeierstrassCurve.Affine.CoordinateRing.mem_XYIdeal_iff_evalAlgHom_eq_zero {y : R}
    (h : (W⁄R).toAffine.Equation x y) {f : W.CoordinateRing} :
    f ∈ CoordinateRing.XYIdeal W x (C y) ↔ CoordinateRing.evalAlgHom h f = 0 := by
  rw [← CoordinateRing.ker_evalAlgHom_eq_XYIdeal h, RingHom.mem_ker, RingHom.coe_coe]
end EvalKernel
@[simp]
theorem WeierstrassCurve.Affine.CoordinateRing.XYIdeal_eq_iff
    {x₁ x₂ : R} {y₁ y₂ : R[X]} (h₁ : (W.polynomial.eval y₁).eval x₁ = 0) :
    CoordinateRing.XYIdeal W x₁ y₁ = CoordinateRing.XYIdeal W x₂ y₂ ↔
      x₁ = x₂ ∧ y₁.eval x₁ = y₂.eval x₂ := by
  constructor
  · intro h
    have hx : CoordinateRing.XClass W x₂ ∈ CoordinateRing.XYIdeal W x₁ y₁ :=
      h ▸ Ideal.subset_span (Set.mem_insert _ _)
    have hy : CoordinateRing.YClass W y₂ ∈ CoordinateRing.XYIdeal W x₁ y₁ :=
      h ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [CoordinateRing.XClass, CoordinateRing.mk_mem_XYIdeal_iff h₁] at hx
    rw [CoordinateRing.YClass, CoordinateRing.mk_mem_XYIdeal_iff h₁] at hy
    simp only [eval_C, eval_sub, eval_X, sub_eq_zero] at hx hy
    exact ⟨hx, by rw [← hx]; exact hy⟩
  · rintro ⟨rfl, hy⟩
    simp only [CoordinateRing.XYIdeal, CoordinateRing.XClass, CoordinateRing.YClass,
      ← Set.image_pair, ← Ideal.map_span]
    congr 1
    ext p
    simp only [mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero]
    have heval (y : R[X]) : (p.eval y).eval x₁ = p.eval₂ (evalRingHom x₁) (y.eval x₁) :=
      (eval₂_at_apply (evalRingHom x₁) y).symm
    rw [heval, heval, hy]
end CommRing
variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} {x : F}
theorem WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal
    {y : F[X]} (h : (W.polynomial.eval y).eval x = 0) :
    (CoordinateRing.XYIdeal W x y).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _
    ((CoordinateRing.quotientXYIdealEquiv h).toRingEquiv.isField (Field.toIsField F))
theorem WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal_of_equation
    {y : F} (h : W.Equation x y) :
    (CoordinateRing.XYIdeal W x (C y)).IsMaximal :=
  WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal h
@[simp]
theorem WeierstrassCurve.Affine.CoordinateRing.mk_mem_XYIdeal_iff_of_ne_top
    {y : F[X]} (hI : CoordinateRing.XYIdeal W x y ≠ ⊤) (p : F[X][Y]) :
    CoordinateRing.mk W p ∈ CoordinateRing.XYIdeal W x y ↔ (p.eval y).eval x = 0 := by
  let J : Ideal F[X][Y] := Ideal.span {C (X - C x), Y - C y}
  have hmap : J.map (CoordinateRing.mk W) = CoordinateRing.XYIdeal W x y := by
    rw [Ideal.map_span, Set.image_pair]
    rfl
  have : J.IsMaximal := Ideal.Quotient.maximal_of_isField _
    ((quotientSpanCXSubCXSubCAlgEquiv (x := x) (y := y)).toRingEquiv.isField (Field.toIsField F))
  have hcomap := Ideal.comap_map_eq_self_of_isMaximal (CoordinateRing.mk W) (hmap ▸ hI)
  rw [← hmap, ← Ideal.mem_comap, hcomap]
  exact mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero
theorem WeierstrassCurve.Affine.CoordinateRing.XYIdeal_eq_iff_of_ne_top
    {x₁ x₂ : F} {y₁ y₂ : F[X]}
    (hI : CoordinateRing.XYIdeal W x₁ y₁ ≠ ⊤) :
    CoordinateRing.XYIdeal W x₁ y₁ = CoordinateRing.XYIdeal W x₂ y₂ ↔
      x₁ = x₂ ∧ y₁.eval x₁ = y₂.eval x₂ := by
  apply CoordinateRing.XYIdeal_eq_iff
  exact (CoordinateRing.mk_mem_XYIdeal_iff_of_ne_top hI W.polynomial).mp (by
    rw [AdjoinRoot.mk_self]
    exact Ideal.zero_mem _)
theorem WeierstrassCurve.Affine.CoordinateRing.finrank_quotient_eq_one_iff
    {I : Ideal W.CoordinateRing} :
    Module.finrank F (W.CoordinateRing ⧸ I) = 1 ↔
      ∃ x y : F, W.Equation x y ∧ I = CoordinateRing.XYIdeal W x (C y) := by
  constructor
  · intro hdeg
    have hbij : Function.Bijective (algebraMap F (W.CoordinateRing ⧸ I)) :=
      Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdeg
    let e : (W.CoordinateRing ⧸ I) ≃ₐ[F] F :=
      (AlgEquiv.ofBijective (Algebra.ofId F _) hbij).symm
    let ρ : W.CoordinateRing →ₐ[F] F := e.toAlgHom.comp (Ideal.Quotient.mkₐ F I)
    have hρmem : ∀ a, ρ a = 0 ↔ a ∈ I := fun a ↦ by
      simp only [ρ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk]
      rw [map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]
    have hker := WeierstrassCurve.Affine.CoordinateRing.ker_evalAlgHom_eq_XYIdeal
      (WeierstrassCurve.Affine.CoordinateRing.equation_of_algHom ρ)
    rw [WeierstrassCurve.Affine.CoordinateRing.evalAlgHom_equation_ofAlgHom] at hker
    have hIker : I = RingHom.ker (ρ : W.CoordinateRing →+* F) :=
      Ideal.ext fun a ↦ by simpa only [RingHom.mem_ker, RingHom.coe_coe] using (hρmem a).symm
    have heq : W.Equation (ρ (AdjoinRoot.of W.polynomial X))
        (ρ (AdjoinRoot.root W.polynomial)) := by
      simpa only [Algebra.algebraMap_self, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_id] using
        WeierstrassCurve.Affine.CoordinateRing.equation_of_algHom ρ
    exact ⟨_, _, heq, hIker.trans hker⟩
  · rintro ⟨x, y, h, rfl⟩
    rw [(CoordinateRing.quotientXYIdealEquiv h).toLinearEquiv.finrank_eq, Module.finrank_self]
end
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Place
section
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain
open scoped Polynomial.Bivariate
section
namespace TauCeti
end TauCeti
open TauCeti
section
variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} {x : F}
variable [IsDedekindDomain W.CoordinateRing]
noncomputable def WeierstrassCurve.Affine.CoordinateRing.pointPlace
    {y : F} (h : W.Equation x y) :
    HeightOneSpectrum W.CoordinateRing :=
  HeightOneSpectrum.ofPrime
    (Ideal.prime_of_isPrime (WeierstrassCurve.Affine.CoordinateRing.XYIdeal_ne_bot x (C y))
      (WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal_of_equation h).isPrime)
@[simp]
theorem WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal
    {y : F} (h : W.Equation x y) :
    (WeierstrassCurve.Affine.CoordinateRing.pointPlace h).asIdeal = CoordinateRing.XYIdeal W x (C
        y) := by
  simp [WeierstrassCurve.Affine.CoordinateRing.pointPlace]
@[simp]
theorem WeierstrassCurve.Affine.CoordinateRing.pointPlace_eq_iff
    {x₁ x₂ y₁ y₂ : F} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂) :
    WeierstrassCurve.Affine.CoordinateRing.pointPlace h₁ =
        WeierstrassCurve.Affine.CoordinateRing.pointPlace h₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  rw [HeightOneSpectrum.ext_iff, WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal,
      WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal]
  simpa only [eval_C] using
    (WeierstrassCurve.Affine.CoordinateRing.XYIdeal_eq_iff (x₂ := x₂) (y₂ := C y₂) h₁)
theorem WeierstrassCurve.Affine.CoordinateRing.eq_pointPlace_of_mem_asIdeal {y : F}
    (h : W.Equation x y) {Q : HeightOneSpectrum W.CoordinateRing}
    (hX : CoordinateRing.XClass W x ∈ Q.asIdeal) (hY : CoordinateRing.YClass W (C y) ∈ Q.asIdeal) :
    Q = WeierstrassCurve.Affine.CoordinateRing.pointPlace h := by
  have hle : CoordinateRing.XYIdeal W x (C y) ≤ Q.asIdeal := by
    rw [CoordinateRing.XYIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hX, hY⟩
  refine HeightOneSpectrum.ext ?_
  rw [WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal,
    (WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal_of_equation h).eq_of_le
      Q.isPrime.ne_top hle]
section Valuation
variable (K : Type*) [Field K] [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
theorem WeierstrassCurve.Affine.CoordinateRing.valuation_pointPlace_div_le_one {y : F}
    (h : W.Equation x y) {p q : F[X][Y]} (hq : q.evalEval x y ≠ 0) :
    (WeierstrassCurve.Affine.CoordinateRing.pointPlace h).valuation K
      (algebraMap W.CoordinateRing K (CoordinateRing.mk W p) /
        algebraMap W.CoordinateRing K (CoordinateRing.mk W q)) ≤ 1 := by
  have hq1 : (WeierstrassCurve.Affine.CoordinateRing.pointPlace h).intValuation
      (CoordinateRing.mk W q) = 1 := HeightOneSpectrum.intValuation_eq_one_iff.mpr (by
    rwa [WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal,
      CoordinateRing.mk_mem_XYIdeal_iff h])
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hq1, div_one]
  exact HeightOneSpectrum.intValuation_le_one _ _
theorem WeierstrassCurve.Affine.CoordinateRing.valuation_pointPlace_div_lt_one {y : F}
    (h : W.Equation x y) {p q : F[X][Y]} (hq : q.evalEval x y ≠ 0) (hp : p.evalEval x y = 0) :
    (WeierstrassCurve.Affine.CoordinateRing.pointPlace h).valuation K
      (algebraMap W.CoordinateRing K (CoordinateRing.mk W p) /
        algebraMap W.CoordinateRing K (CoordinateRing.mk W q)) < 1 := by
  have hq1 : (WeierstrassCurve.Affine.CoordinateRing.pointPlace h).intValuation
      (CoordinateRing.mk W q) = 1 := HeightOneSpectrum.intValuation_eq_one_iff.mpr (by
    rwa [WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal,
      CoordinateRing.mk_mem_XYIdeal_iff h])
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hq1, div_one]
  refine (HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).mpr ?_
  rwa [WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal,
    CoordinateRing.mk_mem_XYIdeal_iff h]
theorem WeierstrassCurve.Affine.CoordinateRing.one_lt_valuation_pointPlace_div {y : F}
    (h : W.Equation x y) {p q : F[X][Y]} (hp : p.evalEval x y ≠ 0) (hq : q.evalEval x y = 0)
    (hq0 : CoordinateRing.mk W q ≠ 0) :
    1 < (WeierstrassCurve.Affine.CoordinateRing.pointPlace h).valuation K
      (algebraMap W.CoordinateRing K (CoordinateRing.mk W p) /
        algebraMap W.CoordinateRing K (CoordinateRing.mk W q)) := by
  have hp1 : (WeierstrassCurve.Affine.CoordinateRing.pointPlace h).intValuation
      (CoordinateRing.mk W p) = 1 := HeightOneSpectrum.intValuation_eq_one_iff.mpr (by
    rwa [WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal,
      CoordinateRing.mk_mem_XYIdeal_iff h])
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hp1, one_div,
    one_lt_inv₀ (zero_lt_iff.mpr (HeightOneSpectrum.intValuation_ne_zero _ _ hq0))]
  refine (HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).mpr ?_
  rwa [WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal,
    CoordinateRing.mk_mem_XYIdeal_iff h]
end Valuation
@[simp]
theorem WeierstrassCurve.Affine.CoordinateRing.pointPlace.finrank_residueField_eq_one
    {y : F} (h : W.Equation x y) :
    Module.finrank F (W.CoordinateRing ⧸ (WeierstrassCurve.Affine.CoordinateRing.pointPlace
        h).asIdeal) = 1 := by
  rw [WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal]
  rw [(CoordinateRing.quotientXYIdealEquiv h).toLinearEquiv.finrank_eq, Module.finrank_self]
theorem WeierstrassCurve.Affine.CoordinateRing.exists_pointPlace_eq
    {v : HeightOneSpectrum W.CoordinateRing}
    (hv : Module.finrank F (W.CoordinateRing ⧸ v.asIdeal) = 1) :
    ∃ (x y : F) (h : W.Equation x y), WeierstrassCurve.Affine.CoordinateRing.pointPlace h = v := by
  obtain ⟨x, y, h, hI⟩ := WeierstrassCurve.Affine.CoordinateRing.finrank_quotient_eq_one_iff.mp hv
  exact ⟨x, y, h, by rw [HeightOneSpectrum.ext_iff,
      WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal, hI]⟩
variable (W) in
private noncomputable def WeierstrassCurve.Affine.CoordinateRing.equationToDegreeOnePlace
    (p : {xy : F × F // W.Equation xy.1 xy.2}) :
    {v : HeightOneSpectrum W.CoordinateRing //
      Module.finrank F (W.CoordinateRing ⧸ v.asIdeal) = 1} :=
  ⟨WeierstrassCurve.Affine.CoordinateRing.pointPlace p.2,
      WeierstrassCurve.Affine.CoordinateRing.pointPlace.finrank_residueField_eq_one p.2⟩
variable (W) in
private theorem WeierstrassCurve.Affine.CoordinateRing.equationToDegreeOnePlace_bijective :
    Function.Bijective (WeierstrassCurve.Affine.CoordinateRing.equationToDegreeOnePlace W) :=
  ⟨fun p q h ↦ Subtype.ext <| Prod.ext_iff.mpr <|
      (WeierstrassCurve.Affine.CoordinateRing.pointPlace_eq_iff p.2 q.2).mp (Subtype.ext_iff.mp h),
    fun v ↦ by
      obtain ⟨x, y, h, hv⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_pointPlace_eq v.2
      exact ⟨⟨(x, y), h⟩, Subtype.ext hv⟩⟩
variable (W) in
noncomputable def WeierstrassCurve.Affine.CoordinateRing.equationEquivDegreeOnePlace :
    {xy : F × F // W.Equation xy.1 xy.2} ≃
      {v : HeightOneSpectrum W.CoordinateRing //
        Module.finrank F (W.CoordinateRing ⧸ v.asIdeal) = 1} :=
  Equiv.ofBijective (WeierstrassCurve.Affine.CoordinateRing.equationToDegreeOnePlace W)
      (WeierstrassCurve.Affine.CoordinateRing.equationToDegreeOnePlace_bijective W)
@[simp]
theorem WeierstrassCurve.Affine.CoordinateRing.equationEquivDegreeOnePlace_apply_coe
    (p : {xy : F × F // W.Equation xy.1 xy.2}) :
    (WeierstrassCurve.Affine.CoordinateRing.equationEquivDegreeOnePlace W p : HeightOneSpectrum
        W.CoordinateRing) = WeierstrassCurve.Affine.CoordinateRing.pointPlace p.2 := by
  rw [WeierstrassCurve.Affine.CoordinateRing.equationEquivDegreeOnePlace, Equiv.ofBijective_apply]
  rfl
@[simp]
theorem WeierstrassCurve.Affine.CoordinateRing.pointPlace_equationEquivDegreeOnePlace_symm_apply
    (v : {v : HeightOneSpectrum W.CoordinateRing //
      Module.finrank F (W.CoordinateRing ⧸ v.asIdeal) = 1}) :
    WeierstrassCurve.Affine.CoordinateRing.pointPlace
        ((WeierstrassCurve.Affine.CoordinateRing.equationEquivDegreeOnePlace W).symm v).2 = v.1 :=
            by
  rw [← WeierstrassCurve.Affine.CoordinateRing.equationEquivDegreeOnePlace_apply_coe]
  exact congrArg Subtype.val ((WeierstrassCurve.Affine.CoordinateRing.equationEquivDegreeOnePlace
      W).apply_symm_apply v)
end
end
end
end

-- TauCeti.Compat.B_ValuationDiscrete
section
section
namespace Valuation
variable {R Γ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ)
instance instNontrivialValueGroupOfClass [Nontrivial v.valueGroup] :
    Nontrivial (MonoidWithZeroHom.valueGroup (MonoidWithZeroHom.ofClass v)) :=
  ‹Nontrivial v.valueGroup›
end Valuation
end
end
