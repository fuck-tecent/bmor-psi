import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.Relrank
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Module.Torsion.Basic
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T31

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.RatFunc.PowerTower
section
open IntermediateField
section
open Polynomial
namespace TauCeti.RatFunc
@[simp]
theorem finrank_adjoin_X_pow (K : Type*) [Field K] (n : ℕ) :
    Module.finrank (IntermediateField.adjoin K {(RatFunc.X : RatFunc K) ^ n})
      (RatFunc K) = n := by
  rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.finrank_eq_max_natDegree,
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_X_pow,
    natDegree_one, Nat.max_zero]
instance isPurelyInseparable_adjoin_X_pow (K : Type*) [Field K] (q : ℕ) [ExpChar K q] :
    IsPurelyInseparable K⟮(RatFunc.X : RatFunc K) ^ q⟯ (RatFunc K) := by
  set E := K⟮(RatFunc.X : RatFunc K) ^ q⟯
  have : IsPurelyInseparable E E⟮(RatFunc.X : RatFunc K)⟯ :=
    (isPurelyInseparable_adjoin_simple_iff_pow_mem E (RatFunc K) q).mpr
      ⟨1, AdjoinSimple.gen K _, by rw [pow_one, AdjoinSimple.algebraMap_gen]⟩
  exact (RatFunc.IntermediateField.adjoinXEquiv E).isPurelyInseparable
end TauCeti.RatFunc
open scoped IntermediateField
theorem Transcendental.relfinrank_adjoin_pow_adjoin {k : Type*} [Field k] {F : Type*}
    [Field F] [Algebra k F] {x : F} (hx : Transcendental k x) (n : ℕ) :
    IntermediateField.relfinrank k⟮x ^ n⟯ k⟮x⟯ = n := by
  let φ := k⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom
  have hφ : φ RatFunc.X = x := RatFunc.algEquivOfTranscendental_X x hx
  calc IntermediateField.relfinrank k⟮x ^ n⟯ k⟮x⟯
      = IntermediateField.relfinrank (k⟮RatFunc.X ^ n⟯.map φ)
          (k⟮(RatFunc.X : RatFunc k)⟯.map φ) := by
        simp only [IntermediateField.adjoin_map, Set.image_singleton, map_pow, hφ]
    _ = n := by
      rw [IntermediateField.relfinrank_map_map, RatFunc.adjoin_X,
        IntermediateField.relfinrank_top_right, TauCeti.RatFunc.finrank_adjoin_X_pow]
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PowerTower
section
section
open Polynomial WeierstrassCurve IntermediateField
open scoped RatFunc
namespace WeierstrassCurve.Affine
variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
private theorem algebraMap_X_pow_eq_algebraMap_ratFuncX_pow (n : ℕ) :
    algebraMap K[X] W.FunctionField X ^ n
      = algebraMap (RatFunc K) W.FunctionField ((RatFunc.X : RatFunc K) ^ n) := by
  rw [map_pow, ← toAlgHom_ratFuncX, IsScalarTower.coe_toAlgHom']
noncomputable def ratFuncAdjoinXPowRange (n : ℕ) : IntermediateField K W.FunctionField :=
  (adjoin K {(RatFunc.X : RatFunc K) ^ n}).extendRight W.FunctionField
theorem algebraMap_X_pow_mem_ratFuncAdjoinXPowRange (n : ℕ) :
    algebraMap K[X] W.FunctionField X ^ n ∈ ratFuncAdjoinXPowRange W n := by
  rw [ratFuncAdjoinXPowRange, algebraMap_X_pow_eq_algebraMap_ratFuncX_pow]
  exact IntermediateField.extendRight_adjoin_simple_le_iff.mp le_rfl
@[simp]
theorem ratFuncAdjoinXPowRange_le_iff {n : ℕ} {L : IntermediateField K W.FunctionField} :
    ratFuncAdjoinXPowRange W n ≤ L ↔ algebraMap K[X] W.FunctionField X ^ n ∈ L := by
  rw [ratFuncAdjoinXPowRange, IntermediateField.extendRight_adjoin_simple_le_iff,
    algebraMap_X_pow_eq_algebraMap_ratFuncX_pow]
@[simp]
theorem relfinrank_ratFuncAdjoinXPowRange (n : ℕ) :
    relfinrank (ratFuncAdjoinXPowRange W n) (ratFuncRange W) = n := by
  rw [ratFuncAdjoinXPowRange, relfinrank_extendRight,
    TauCeti.RatFunc.finrank_adjoin_X_pow]
@[simp]
theorem finrank_ratFuncAdjoinXPowRange (n : ℕ) :
    Module.finrank (ratFuncAdjoinXPowRange W n) W.FunctionField = 2 * n := by
  rw [ratFuncAdjoinXPowRange, finrank_extendRight,
    TauCeti.RatFunc.finrank_adjoin_X_pow]
theorem ratFuncAdjoinXPowRange_eq_map_ratFuncRange {W' : WeierstrassCurve.Affine K} {n : ℕ}
    (f : W'.FunctionField →ₐ[K] W.FunctionField)
    (hf : f (algebraMap K[X] W'.FunctionField X) = algebraMap K[X] W.FunctionField X ^ n) :
    ratFuncAdjoinXPowRange W n = (ratFuncRange W').map f := by
  refine extendRight_adjoin_eq_map_ratFuncRange W f ?_
  rw [hf, algebraMap_X_pow_eq_algebraMap_ratFuncX_pow]
theorem finrank_fieldRange_of_apply_X_eq_pow {W' : WeierstrassCurve.Affine K} {n : ℕ}
    (f : W'.FunctionField →ₐ[K] W.FunctionField)
    (hf : f (algebraMap K[X] W'.FunctionField X) = algebraMap K[X] W.FunctionField X ^ n) :
    Module.finrank f.fieldRange W.FunctionField = n := by
  rw [finrank_fieldRange_of_apply_X_eq W f (g := (RatFunc.X : RatFunc K) ^ n)
      (by rw [hf, algebraMap_X_pow_eq_algebraMap_ratFuncX_pow]),
    TauCeti.RatFunc.finrank_adjoin_X_pow]
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.RelativeFrobenius
section
section
open Polynomial
namespace WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
  (W : WeierstrassCurve.Affine R)
instance expChar_coordinateRing : ExpChar W.CoordinateRing p :=
  ExpChar.of_injective_algebraMap' R p
namespace CoordinateRing
private theorem expand_map_frobenius (g : R[X]) : expand R p (g.map (frobenius R p)) = g ^ p := by
  rw [← Polynomial.map_expand, Polynomial.map_frobenius_expand]
private theorem eval₂_relativeFrobenius_eq_zero :
    Polynomial.eval₂ ((AdjoinRoot.of W.polynomial).comp (expand R p).toRingHom)
      (AdjoinRoot.root W.polynomial ^ p) (W.map (frobenius R p)).polynomial = 0 := by
  have hcomp : ((AdjoinRoot.of W.polynomial).comp (expand R p).toRingHom).comp
      (mapRingHom (frobenius R p)) =
      (frobenius W.CoordinateRing p).comp (AdjoinRoot.of W.polynomial) := by
    apply RingHom.ext
    intro g
    simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      AlgHom.coe_toRingHom, frobenius_def, expand_map_frobenius, map_pow]
  rw [WeierstrassCurve.Affine.map_polynomial, Polynomial.eval₂_map, hcomp,
    ← frobenius_def, ← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
noncomputable def relativeFrobenius :
    (W.map (frobenius R p)).CoordinateRing →ₐ[R] W.CoordinateRing :=
  { AdjoinRoot.lift ((AdjoinRoot.of W.polynomial).comp (expand R p).toRingHom)
      (AdjoinRoot.root W.polynomial ^ p) (eval₂_relativeFrobenius_eq_zero p W) with
    commutes' := fun c ↦ by
      rw [IsScalarTower.algebraMap_apply R R[X] (W.map (frobenius R p)).CoordinateRing,
        IsScalarTower.algebraMap_apply R R[X] W.CoordinateRing]
      simp [AdjoinRoot.algebraMap_eq] }
@[simp]
theorem relativeFrobenius_of (g : R[X]) :
    relativeFrobenius p W (AdjoinRoot.of (W.map (frobenius R p)).polynomial g) =
      AdjoinRoot.of W.polynomial (expand R p g) :=
  AdjoinRoot.lift_of (eval₂_relativeFrobenius_eq_zero p W)
@[simp]
theorem relativeFrobenius_root :
    relativeFrobenius p W (AdjoinRoot.root (W.map (frobenius R p)).polynomial) =
      AdjoinRoot.root W.polynomial ^ p :=
  AdjoinRoot.lift_root (eval₂_relativeFrobenius_eq_zero p W)
theorem relativeFrobenius_comp_map :
    (relativeFrobenius p W).toRingHom.comp
        (WeierstrassCurve.Affine.CoordinateRing.map W (frobenius R p)) =
      frobenius W.CoordinateRing p := by
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · apply Polynomial.ringHom_ext
    · intro r
      change relativeFrobenius p W
          (map W (frobenius R p) (algebraMap R W.CoordinateRing r)) =
        algebraMap R W.CoordinateRing r ^ p
      rw [map_algebraMap]
      simp [frobenius_def]
    · simp [frobenius_def]
  · simp [frobenius_def]
@[simp]
theorem relativeFrobenius_map (z : W.CoordinateRing) :
    relativeFrobenius p W
      (WeierstrassCurve.Affine.CoordinateRing.map W (frobenius R p) z) = z ^ p := by
  simpa [frobenius_def] using
    congrArg (fun f : W.CoordinateRing →+* W.CoordinateRing ↦ f z)
      (relativeFrobenius_comp_map p W)
private theorem expand_map_iterateFrobenius (n : ℕ) (g : R[X]) :
    expand R (p ^ n) (g.map (iterateFrobenius R p n)) = g ^ p ^ n := by
  rw [← Polynomial.map_expand, Polynomial.map_iterateFrobenius_expand]
private theorem eval₂_iterateRelativeFrobenius_eq_zero (n : ℕ) :
    Polynomial.eval₂
        ((AdjoinRoot.of W.polynomial).comp (expand R (p ^ n)).toRingHom)
        (AdjoinRoot.root W.polynomial ^ p ^ n)
        (W.map (iterateFrobenius R p n)).polynomial = 0 := by
  have hcomp : ((AdjoinRoot.of W.polynomial).comp
      (expand R (p ^ n)).toRingHom).comp
        (mapRingHom (iterateFrobenius R p n)) =
      (iterateFrobenius W.CoordinateRing p n).comp (AdjoinRoot.of W.polynomial) := by
    apply RingHom.ext
    intro g
    simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      AlgHom.coe_toRingHom, iterateFrobenius_def, expand_map_iterateFrobenius, map_pow]
  rw [WeierstrassCurve.Affine.map_polynomial, Polynomial.eval₂_map, hcomp,
    ← iterateFrobenius_def, ← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
noncomputable def iterateRelativeFrobenius (n : ℕ) :
    (W.map (iterateFrobenius R p n)).CoordinateRing →ₐ[R] W.CoordinateRing :=
  { AdjoinRoot.lift
      ((AdjoinRoot.of W.polynomial).comp (expand R (p ^ n)).toRingHom)
      (AdjoinRoot.root W.polynomial ^ p ^ n)
      (eval₂_iterateRelativeFrobenius_eq_zero p W n) with
    commutes' := fun c ↦ by
      rw [IsScalarTower.algebraMap_apply R R[X]
          (W.map (iterateFrobenius R p n)).CoordinateRing,
        IsScalarTower.algebraMap_apply R R[X] W.CoordinateRing]
      simp [AdjoinRoot.algebraMap_eq] }
@[simp]
theorem iterateRelativeFrobenius_of (n : ℕ) (g : R[X]) :
    iterateRelativeFrobenius p W n
        (AdjoinRoot.of (W.map (iterateFrobenius R p n)).polynomial g) =
      AdjoinRoot.of W.polynomial (expand R (p ^ n) g) :=
  AdjoinRoot.lift_of (eval₂_iterateRelativeFrobenius_eq_zero p W n)
@[simp]
theorem iterateRelativeFrobenius_root (n : ℕ) :
    iterateRelativeFrobenius p W n
        (AdjoinRoot.root (W.map (iterateFrobenius R p n)).polynomial) =
      AdjoinRoot.root W.polynomial ^ p ^ n :=
  AdjoinRoot.lift_root (eval₂_iterateRelativeFrobenius_eq_zero p W n)
theorem iterateRelativeFrobenius_comp_map (n : ℕ) :
    (iterateRelativeFrobenius p W n).toRingHom.comp
        (WeierstrassCurve.Affine.CoordinateRing.map W
          (iterateFrobenius R p n)) =
      iterateFrobenius W.CoordinateRing p n := by
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · apply Polynomial.ringHom_ext
    · intro r
      change iterateRelativeFrobenius p W n
          (map W (iterateFrobenius R p n) (algebraMap R W.CoordinateRing r)) =
        algebraMap R W.CoordinateRing r ^ p ^ n
      rw [map_algebraMap]
      simp [iterateFrobenius_def]
    · simp [iterateFrobenius_def]
  · simp [iterateFrobenius_def]
@[simp]
theorem iterateRelativeFrobenius_map (n : ℕ) (z : W.CoordinateRing) :
    iterateRelativeFrobenius p W n
        (WeierstrassCurve.Affine.CoordinateRing.map W
          (iterateFrobenius R p n) z) =
      z ^ p ^ n := by
  simpa [iterateFrobenius_def] using
    congrArg (fun f : W.CoordinateRing →+* W.CoordinateRing ↦ f z)
      (iterateRelativeFrobenius_comp_map p W n)
end CoordinateRing
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Basic
section
section
open Polynomial WeierstrassCurve
namespace TauCeti
open WeierstrassCurve.Affine
namespace Isogeny
variable {F : Type*} [Field F] (p : ℕ) [ExpChar F p] (W : WeierstrassCurve.Affine F)
noncomputable def relativeFrobeniusPullback :
    CoordinatePullback W (W.map (frobenius F p)) :=
  (IsScalarTower.toAlgHom F W.CoordinateRing W.FunctionField).comp
    (CoordinateRing.relativeFrobenius p W)
@[simp]
theorem relativeFrobeniusPullback_apply (z : (W.map (frobenius F p)).CoordinateRing) :
    relativeFrobeniusPullback p W z =
      algebraMap W.CoordinateRing W.FunctionField
        (CoordinateRing.relativeFrobenius p W z) := by
  rw [relativeFrobeniusPullback, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
theorem mapsInfinity_relativeFrobeniusPullback :
    (relativeFrobeniusPullback p W).MapsInfinity := by
  refine CoordinatePullback.mapsInfinity_of_pow (relativeFrobeniusPullback p W)
    (expChar_pos F p) fun z ↦ ?_
  exact ⟨WeierstrassCurve.Affine.CoordinateRing.map W (frobenius F p) z, by
    rw [relativeFrobeniusPullback_apply,
      CoordinateRing.relativeFrobenius_map, map_pow]⟩
noncomputable def relativeFrobeniusIsogeny : Isogeny W (W.map (frobenius F p)) where
  pullback := relativeFrobeniusPullback p W
  mapsInfinity := mapsInfinity_relativeFrobeniusPullback p W
@[simp]
theorem relativeFrobeniusIsogeny_pullback :
    (relativeFrobeniusIsogeny p W).pullback = relativeFrobeniusPullback p W := (rfl)
theorem fieldPullback_relativeFrobeniusIsogeny_coordinateRingMap (z : W.CoordinateRing) :
    (relativeFrobeniusIsogeny p W).fieldPullback
        (algebraMap (W.map (frobenius F p)).CoordinateRing
          (W.map (frobenius F p)).FunctionField
          (WeierstrassCurve.Affine.CoordinateRing.map W (frobenius F p) z)) =
      algebraMap W.CoordinateRing W.FunctionField z ^ p := by
  rw [Isogeny.fieldPullback_algebraMap, relativeFrobeniusIsogeny_pullback,
    relativeFrobeniusPullback_apply, CoordinateRing.relativeFrobenius_map,
    map_pow]
theorem pow_mem_fieldRange_relativeFrobeniusIsogeny (z : W.FunctionField) :
    z ^ p ∈ (relativeFrobeniusIsogeny p W).fieldPullback.fieldRange := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := W.CoordinateRing) z
  rw [div_pow]
  exact div_mem ⟨_, fieldPullback_relativeFrobeniusIsogeny_coordinateRingMap p W a⟩
    ⟨_, fieldPullback_relativeFrobeniusIsogeny_coordinateRingMap p W b⟩
instance isPurelyInseparable_relativeFrobeniusIsogeny :
    IsPurelyInseparable (relativeFrobeniusIsogeny p W).fieldPullback.fieldRange
      W.FunctionField := by
  rw [isPurelyInseparable_iff_pow_mem _ p]
  exact fun z ↦ ⟨1, by simpa using pow_mem_fieldRange_relativeFrobeniusIsogeny p W z⟩
section Degree
@[simp]
theorem fieldPullback_relativeFrobeniusIsogeny_X :
    (relativeFrobeniusIsogeny p W).fieldPullback
        (algebraMap F[X] (W.map (frobenius F p)).FunctionField X) =
      algebraMap F[X] W.FunctionField X ^ p := by
  rw [IsScalarTower.algebraMap_apply F[X] (W.map (frobenius F p)).CoordinateRing
      (W.map (frobenius F p)).FunctionField,
    Isogeny.fieldPullback_algebraMap]
  simp [IsScalarTower.algebraMap_apply F[X] W.CoordinateRing]
@[simp]
theorem degree_relativeFrobeniusIsogeny : (relativeFrobeniusIsogeny p W).degree = p := by
  rw [Isogeny.degree_def]
  exact WeierstrassCurve.Affine.finrank_fieldRange_of_apply_X_eq_pow W _
    (fieldPullback_relativeFrobeniusIsogeny_X p W)
end Degree
theorem separableDegree_relativeFrobeniusIsogeny :
    (relativeFrobeniusIsogeny p W).separableDegree = 1 :=
  separableDegree_eq_one_of_isPurelyInseparable (relativeFrobeniusIsogeny p W)
theorem inseparableDegree_relativeFrobeniusIsogeny :
    (relativeFrobeniusIsogeny p W).inseparableDegree = p := by
  rw [inseparableDegree_eq_degree_of_isPurelyInseparable, degree_relativeFrobeniusIsogeny]
@[simp]
theorem fieldPullback_relativeFrobeniusIsogeny_genericX :
    (relativeFrobeniusIsogeny p W).fieldPullback (W.map (frobenius F p)).genericX =
      W.genericX ^ p := by
  rw [genericX_eq_algebraMap, genericX_eq_algebraMap, fieldPullback_relativeFrobeniusIsogeny_X]
@[simp]
theorem fieldPullback_relativeFrobeniusIsogeny_genericY :
    (relativeFrobeniusIsogeny p W).fieldPullback (W.map (frobenius F p)).genericY =
      W.genericY ^ p := by
  rw [genericY_def, genericY_def, AdjoinRoot.mk_X, AdjoinRoot.mk_X, ← CoordinateRing.map_root,
    fieldPullback_relativeFrobeniusIsogeny_coordinateRingMap]
theorem fieldRange_relativeFrobeniusIsogeny :
    (relativeFrobeniusIsogeny p W).fieldPullback.fieldRange =
      IntermediateField.adjoin F (Set.range fun z : W.FunctionField ↦ z ^ p) :=
  fieldRange_eq_adjoin_range_pow W _ (fieldPullback_relativeFrobeniusIsogeny_genericX p W)
    (fieldPullback_relativeFrobeniusIsogeny_genericY p W)
    (pow_mem_fieldRange_relativeFrobeniusIsogeny p W)
@[simp]
theorem fieldRange_relativeFrobeniusIsogeny_le_iff {N : IntermediateField F W.FunctionField} :
    (relativeFrobeniusIsogeny p W).fieldPullback.fieldRange ≤ N ↔
      ∀ z : W.FunctionField, z ^ p ∈ N := by
  simp only [fieldRange_relativeFrobeniusIsogeny, IntermediateField.adjoin_le_iff,
    Set.range_subset_iff, SetLike.mem_coe]
noncomputable def iterateRelativeFrobeniusPullback (n : ℕ) :
    CoordinatePullback W (W.map (iterateFrobenius F p n)) :=
  (IsScalarTower.toAlgHom F W.CoordinateRing W.FunctionField).comp
    (CoordinateRing.iterateRelativeFrobenius p W n)
@[simp]
theorem iterateRelativeFrobeniusPullback_apply (n : ℕ)
    (z : (W.map (iterateFrobenius F p n)).CoordinateRing) :
    iterateRelativeFrobeniusPullback p W n z =
      algebraMap W.CoordinateRing W.FunctionField
        (CoordinateRing.iterateRelativeFrobenius p W n z) := by
  rw [iterateRelativeFrobeniusPullback, AlgHom.comp_apply,
    IsScalarTower.toAlgHom_apply]
theorem mapsInfinity_iterateRelativeFrobeniusPullback (n : ℕ) :
    (iterateRelativeFrobeniusPullback p W n).MapsInfinity := by
  refine CoordinatePullback.mapsInfinity_of_pow (iterateRelativeFrobeniusPullback p W n)
    (expChar_pow_pos F p n) fun z ↦ ?_
  exact ⟨WeierstrassCurve.Affine.CoordinateRing.map W
    (iterateFrobenius F p n) z, by
      rw [iterateRelativeFrobeniusPullback_apply,
        CoordinateRing.iterateRelativeFrobenius_map, map_pow]⟩
noncomputable def iterateRelativeFrobeniusIsogeny (n : ℕ) :
    Isogeny W (W.map (iterateFrobenius F p n)) where
  pullback := iterateRelativeFrobeniusPullback p W n
  mapsInfinity := mapsInfinity_iterateRelativeFrobeniusPullback p W n
@[simp]
theorem iterateRelativeFrobeniusIsogeny_pullback (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).pullback =
      iterateRelativeFrobeniusPullback p W n := (rfl)
@[simp]
theorem iterateRelativeFrobeniusIsogeny_one :
    iterateRelativeFrobeniusIsogeny p W 1 =
      (congrArg W.map (iterateFrobenius_one (R := F) p).symm ▸
        relativeFrobeniusIsogeny p W) := by
  symm
  apply eq_of_pullback_coords
  · simp [iterateRelativeFrobeniusPullback_apply, relativeFrobeniusPullback_apply,
      CoordinateRing.iterateRelativeFrobenius_of, CoordinateRing.relativeFrobenius_of]
  · simp [iterateRelativeFrobeniusPullback_apply, relativeFrobeniusPullback_apply]
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_coordinateRingMap (n : ℕ)
    (z : W.CoordinateRing) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback
        (algebraMap (W.map (iterateFrobenius F p n)).CoordinateRing
          (W.map (iterateFrobenius F p n)).FunctionField
          (WeierstrassCurve.Affine.CoordinateRing.map W
            (iterateFrobenius F p n) z)) =
      algebraMap W.CoordinateRing W.FunctionField z ^ p ^ n := by
  rw [Isogeny.fieldPullback_algebraMap, iterateRelativeFrobeniusIsogeny_pullback,
    iterateRelativeFrobeniusPullback_apply,
    CoordinateRing.iterateRelativeFrobenius_map, map_pow]
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_comp_map
    (W : WeierstrassCurve.Affine F) (n : ℕ) :
    let := expChar_of_injective_algebraMap (algebraMap F W.FunctionField).injective p
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.toRingHom.comp
        (FunctionField.map W (iterateFrobenius F p n)) =
      iterateFrobenius W.FunctionField p n := by
  let := expChar_of_injective_algebraMap (algebraMap F W.FunctionField).injective p
  apply IsFractionRing.ringHom_ext (A := W.CoordinateRing)
  intro z
  simp [iterateFrobenius_def]
@[simp]
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_map
    (W : WeierstrassCurve.Affine F) (n : ℕ) (z : W.FunctionField) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback
        (FunctionField.map W (iterateFrobenius F p n) z) = z ^ p ^ n :=
  RingHom.congr_fun (fieldPullback_iterateRelativeFrobeniusIsogeny_comp_map p W n) z
theorem fieldPullback_relativeFrobeniusIsogeny_comp_map
    (W : WeierstrassCurve.Affine F) :
    let := expChar_of_injective_algebraMap (algebraMap F W.FunctionField).injective p
    (relativeFrobeniusIsogeny p W).fieldPullback.toRingHom.comp
        (FunctionField.map W (frobenius F p)) = frobenius W.FunctionField p := by
  let := expChar_of_injective_algebraMap (algebraMap F W.FunctionField).injective p
  have h := fieldPullback_iterateRelativeFrobeniusIsogeny_comp_map p W 1
  dsimp only at h
  rw [iterateFrobenius_one (R := W.FunctionField) p] at h
  simp only [iterateRelativeFrobeniusIsogeny_one] at h
  have e := iterateFrobenius_one (R := F) p
  change (congrArg W.map e.symm ▸ relativeFrobeniusIsogeny p W).fieldPullback.toRingHom.comp
    (FunctionField.map W (iterateFrobenius F p 1)) = frobenius W.FunctionField p at h
  generalize hf : iterateFrobenius F p 1 = f at e h
  cases e
  exact h
@[simp]
theorem fieldPullback_relativeFrobeniusIsogeny_map
    (W : WeierstrassCurve.Affine F) (z : W.FunctionField) :
    (relativeFrobeniusIsogeny p W).fieldPullback
        (FunctionField.map W (frobenius F p) z) = z ^ p :=
  RingHom.congr_fun (fieldPullback_relativeFrobeniusIsogeny_comp_map p W) z
theorem pow_mem_fieldRange_iterateRelativeFrobeniusIsogeny (n : ℕ)
    (z : W.FunctionField) :
    z ^ p ^ n ∈ (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.fieldRange := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := W.CoordinateRing) z
  rw [div_pow]
  exact div_mem
    ⟨_, fieldPullback_iterateRelativeFrobeniusIsogeny_coordinateRingMap p W n a⟩
    ⟨_, fieldPullback_iterateRelativeFrobeniusIsogeny_coordinateRingMap p W n b⟩
instance isPurelyInseparable_iterateRelativeFrobeniusIsogeny (n : ℕ) :
    IsPurelyInseparable
      (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.fieldRange W.FunctionField := by
  rw [isPurelyInseparable_iff_pow_mem _ p]
  exact fun z ↦ ⟨n, by
    simpa using pow_mem_fieldRange_iterateRelativeFrobeniusIsogeny p W n z⟩
@[simp]
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_X (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback
        (algebraMap F[X] (W.map (iterateFrobenius F p n)).FunctionField X) =
      algebraMap F[X] W.FunctionField X ^ p ^ n := by
  rw [IsScalarTower.algebraMap_apply F[X]
      (W.map (iterateFrobenius F p n)).CoordinateRing
      (W.map (iterateFrobenius F p n)).FunctionField,
    Isogeny.fieldPullback_algebraMap]
  simp [IsScalarTower.algebraMap_apply F[X] W.CoordinateRing]
@[simp]
theorem degree_iterateRelativeFrobeniusIsogeny (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).degree = p ^ n := by
  rw [Isogeny.degree_def]
  exact WeierstrassCurve.Affine.finrank_fieldRange_of_apply_X_eq_pow W _
    (fieldPullback_iterateRelativeFrobeniusIsogeny_X p W n)
@[simp]
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_genericX (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback
        (W.map (iterateFrobenius F p n)).genericX =
      W.genericX ^ p ^ n := by
  rw [genericX_eq_algebraMap, genericX_eq_algebraMap,
    fieldPullback_iterateRelativeFrobeniusIsogeny_X]
@[simp]
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_genericY (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback
        (W.map (iterateFrobenius F p n)).genericY =
      W.genericY ^ p ^ n := by
  rw [genericY_def, genericY_def, AdjoinRoot.mk_X, AdjoinRoot.mk_X, ← CoordinateRing.map_root,
    fieldPullback_iterateRelativeFrobeniusIsogeny_coordinateRingMap]
theorem fieldRange_iterateRelativeFrobeniusIsogeny (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.fieldRange =
      IntermediateField.adjoin F (Set.range fun z : W.FunctionField ↦ z ^ p ^ n) :=
  fieldRange_eq_adjoin_range_pow W _
    (fieldPullback_iterateRelativeFrobeniusIsogeny_genericX p W n)
    (fieldPullback_iterateRelativeFrobeniusIsogeny_genericY p W n)
    (pow_mem_fieldRange_iterateRelativeFrobeniusIsogeny p W n)
@[simp]
theorem fieldRange_iterateRelativeFrobeniusIsogeny_le_iff (n : ℕ)
    {N : IntermediateField F W.FunctionField} :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.fieldRange ≤ N ↔
      ∀ z : W.FunctionField, z ^ p ^ n ∈ N := by
  simp only [fieldRange_iterateRelativeFrobeniusIsogeny, IntermediateField.adjoin_le_iff,
    Set.range_subset_iff, SetLike.mem_coe]
theorem fieldRange_iterateRelativeFrobeniusIsogeny_antitone :
    Antitone fun n ↦ (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.fieldRange := by
  intro m n h
  rw [fieldRange_iterateRelativeFrobeniusIsogeny_le_iff]
  intro z
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_mul]
  exact pow_mem (pow_mem_fieldRange_iterateRelativeFrobeniusIsogeny p W m z) _
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] (p : ℕ) [ExpChar F p] {W₁ W₂ : WeierstrassCurve.Affine F}
  (φ : Isogeny W₁ W₂)
private theorem fieldRange_le_of_inseparableDegree_eq_pow {r : ℕ}
    (hr : φ.inseparableDegree = p ^ r) :
    φ.fieldPullback.fieldRange ≤
      (iterateRelativeFrobeniusIsogeny p W₁ r).fieldPullback.fieldRange := by
  set S : IntermediateField F W₁.FunctionField :=
    (separableClosure φ.fieldPullback.fieldRange W₁.FunctionField).restrictScalars F with hS_def
  have hS : Module.finrank (separableClosure φ.fieldPullback.fieldRange W₁.FunctionField)
      W₁.FunctionField = p ^ r := by
    rwa [inseparableDegree_def] at hr
  have hle : (iterateRelativeFrobeniusIsogeny p W₁ r).fieldPullback.fieldRange ≤ S := by
    rw [fieldRange_iterateRelativeFrobeniusIsogeny_le_iff]
    intro z
    obtain ⟨y, hy⟩ := TauCeti.IsPurelyInseparable.pow_mem_of_finrank_le_pow _ _ p hS.le z
    rw [hS_def, IntermediateField.mem_restrictScalars, ← hy]
    exact y.2
  have heq : (iterateRelativeFrobeniusIsogeny p W₁ r).fieldPullback.fieldRange = S :=
    IntermediateField.eq_of_le_of_finrank_eq' hle <| by
      rw [← degree_def, degree_iterateRelativeFrobeniusIsogeny]
      exact hS.symm
  rw [heq]
  intro z hz
  exact (separableClosure _ _).algebraMap_mem (⟨z, hz⟩ : φ.fieldPullback.fieldRange)
theorem fieldRange_le_fieldRange_iterateRelativeFrobeniusIsogeny_iff {n : ℕ} :
    φ.fieldPullback.fieldRange ≤
        (iterateRelativeFrobeniusIsogeny p W₁ n).fieldPullback.fieldRange ↔
      p ^ n ∣ φ.inseparableDegree := by
  constructor
  ·
    intro h
    obtain ⟨χ, hχ, -⟩ := (existsUnique_comp_eq_iff_fieldRange_le _ φ).2 h
    exact ⟨χ.inseparableDegree, by
      rw [← hχ, inseparableDegree_comp,
        inseparableDegree_eq_degree_of_isPurelyInseparable (iterateRelativeFrobeniusIsogeny p W₁ n),
        degree_iterateRelativeFrobeniusIsogeny, mul_comm]⟩
  · intro h
    obtain ⟨r, hr⟩ : ∃ r : ℕ, φ.inseparableDegree = p ^ r :=
      φ.inseparableDegree_def ▸ finInsepDegree_eq_pow _ _ p
    rcases ‹ExpChar F p› with _ | ⟨hp⟩
    ·
      exact fieldRange_le_of_inseparableDegree_eq_pow 1 φ (by rw [hr, one_pow, one_pow])
    ·
      rw [hr] at h
      exact (fieldRange_le_of_inseparableDegree_eq_pow p φ hr).trans
        (fieldRange_iterateRelativeFrobeniusIsogeny_antitone p W₁
          ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h))
theorem existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq_iff {n : ℕ} :
    (∃! χ : Isogeny (W₁.map (iterateFrobenius F p n)) W₂,
        χ.comp (iterateRelativeFrobeniusIsogeny p W₁ n) = φ) ↔
      p ^ n ∣ φ.inseparableDegree := by
  rw [existsUnique_comp_eq_iff_fieldRange_le,
    fieldRange_le_fieldRange_iterateRelativeFrobeniusIsogeny_iff]
theorem existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq {r : ℕ}
    (hr : φ.inseparableDegree = p ^ r) :
    ∃! χ : Isogeny (W₁.map (iterateFrobenius F p r)) W₂,
      χ.comp (iterateRelativeFrobeniusIsogeny p W₁ r) = φ :=
  (existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq_iff p φ).2 (by rw [hr])
section Factor
variable {p φ} {r : ℕ} {χ : Isogeny (W₁.map (iterateFrobenius F p r)) W₂}
theorem separableDegree_eq_of_comp_iterateRelativeFrobeniusIsogeny_eq
    (hχ : χ.comp (iterateRelativeFrobeniusIsogeny p W₁ r) = φ) :
    χ.separableDegree = φ.separableDegree := by
  rw [← hχ, separableDegree_comp,
    separableDegree_eq_one_of_isPurelyInseparable (iterateRelativeFrobeniusIsogeny p W₁ r), mul_one]
theorem isSeparable_of_comp_iterateRelativeFrobeniusIsogeny_eq (hr : φ.inseparableDegree = p ^ r)
    (hχ : χ.comp (iterateRelativeFrobeniusIsogeny p W₁ r) = φ) :
    Algebra.IsSeparable χ.fieldPullback.fieldRange
      (W₁.map (iterateFrobenius F p r)).FunctionField := by
  rw [← inseparableDegree_eq_one_iff_isSeparable]
  have h := congrArg inseparableDegree hχ
  rw [inseparableDegree_comp,
    inseparableDegree_eq_degree_of_isPurelyInseparable (iterateRelativeFrobeniusIsogeny p W₁ r),
    degree_iterateRelativeFrobeniusIsogeny, hr] at h
  exact Nat.eq_of_mul_eq_mul_right (expChar_pow_pos F p r) (h.trans (one_mul _).symm)
theorem inseparableDegree_eq_pow_of_comp_iterateRelativeFrobeniusIsogeny_eq
    [Algebra.IsSeparable χ.fieldPullback.fieldRange (W₁.map (iterateFrobenius F p r)).FunctionField]
    (hχ : χ.comp (iterateRelativeFrobeniusIsogeny p W₁ r) = φ) :
    φ.inseparableDegree = p ^ r := by
  rw [← hχ, inseparableDegree_comp, inseparableDegree_eq_one_of_isSeparable, one_mul,
    inseparableDegree_eq_degree_of_isPurelyInseparable (iterateRelativeFrobeniusIsogeny p W₁ r),
    degree_iterateRelativeFrobeniusIsogeny]
theorem isSeparable_iff_inseparableDegree_eq_pow_of_comp_iterateRelativeFrobeniusIsogeny_eq
    (hχ : χ.comp (iterateRelativeFrobeniusIsogeny p W₁ r) = φ) :
    Algebra.IsSeparable χ.fieldPullback.fieldRange
        (W₁.map (iterateFrobenius F p r)).FunctionField ↔
      φ.inseparableDegree = p ^ r :=
  ⟨fun _ ↦ inseparableDegree_eq_pow_of_comp_iterateRelativeFrobeniusIsogeny_eq hχ,
    fun hr ↦ isSeparable_of_comp_iterateRelativeFrobeniusIsogeny_eq hr hχ⟩
theorem degree_eq_separableDegree_of_comp_iterateRelativeFrobeniusIsogeny_eq
    [Algebra.IsSeparable χ.fieldPullback.fieldRange (W₁.map (iterateFrobenius F p r)).FunctionField]
    (hχ : χ.comp (iterateRelativeFrobeniusIsogeny p W₁ r) = φ) :
    χ.degree = φ.separableDegree := by
  rw [← separableDegree_eq_degree_of_isSeparable,
    separableDegree_eq_of_comp_iterateRelativeFrobeniusIsogeny_eq hχ]
end Factor
theorem exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq :
    ∃ r : ℕ, ∃ χ : Isogeny (W₁.map (iterateFrobenius F p r)) W₂,
      Algebra.IsSeparable χ.fieldPullback.fieldRange
          (W₁.map (iterateFrobenius F p r)).FunctionField ∧
        χ.comp (iterateRelativeFrobeniusIsogeny p W₁ r) = φ := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, φ.inseparableDegree = p ^ r :=
    φ.inseparableDegree_def ▸ finInsepDegree_eq_pow _ _ p
  obtain ⟨χ, hχ, -⟩ := existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p φ hr
  exact ⟨r, χ, isSeparable_of_comp_iterateRelativeFrobeniusIsogeny_eq hr hχ, hχ⟩
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
section
open Polynomial
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] (p : ℕ) [ExpChar F p] (W : WeierstrassCurve.Affine F)
private theorem algebraMap_of_expand_X (q : ℕ) :
    algebraMap W.CoordinateRing W.FunctionField (AdjoinRoot.of W.polynomial (expand F q X)) =
      W.genericX ^ q := by
  rw [Polynomial.expand_X, map_pow, map_pow, ← AdjoinRoot.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField,
    ← W.genericX_eq_algebraMap]
theorem xCoord_tautologicalPoint_relativeFrobeniusIsogeny [W.IsElliptic] :
    Point.xCoord (CoordinatePullback.tautologicalPoint
      (relativeFrobeniusIsogeny p W).pullback) = W.genericX ^ p := by
  rw [CoordinatePullback.xCoord_tautologicalPoint, relativeFrobeniusIsogeny_pullback,
    relativeFrobeniusPullback_apply, CoordinateRing.relativeFrobenius_of,
    algebraMap_of_expand_X]
theorem yCoord_tautologicalPoint_relativeFrobeniusIsogeny [W.IsElliptic] :
    Point.yCoord (CoordinatePullback.tautologicalPoint
      (relativeFrobeniusIsogeny p W).pullback) = W.genericY ^ p := by
  rw [CoordinatePullback.yCoord_tautologicalPoint, relativeFrobeniusIsogeny_pullback,
    relativeFrobeniusPullback_apply, CoordinateRing.relativeFrobenius_root]
  rw [WeierstrassCurve.Affine.genericY_def, map_pow, AdjoinRoot.mk_X]
theorem xCoord_tautologicalPoint_iterateRelativeFrobeniusIsogeny [W.IsElliptic] (n : ℕ) :
    Point.xCoord (CoordinatePullback.tautologicalPoint
      (iterateRelativeFrobeniusIsogeny p W n).pullback) =
      W.genericX ^ p ^ n := by
  rw [CoordinatePullback.xCoord_tautologicalPoint, iterateRelativeFrobeniusIsogeny_pullback,
    iterateRelativeFrobeniusPullback_apply, CoordinateRing.iterateRelativeFrobenius_of,
    algebraMap_of_expand_X]
theorem yCoord_tautologicalPoint_iterateRelativeFrobeniusIsogeny [W.IsElliptic] (n : ℕ) :
    Point.yCoord (CoordinatePullback.tautologicalPoint
      (iterateRelativeFrobeniusIsogeny p W n).pullback) =
      W.genericY ^ p ^ n := by
  rw [CoordinatePullback.yCoord_tautologicalPoint, iterateRelativeFrobeniusIsogeny_pullback,
    iterateRelativeFrobeniusPullback_apply, CoordinateRing.iterateRelativeFrobenius_root]
  rw [WeierstrassCurve.Affine.genericY_def, map_pow, AdjoinRoot.mk_X]
@[simp]
theorem pointMap_iterateRelativeFrobeniusIsogeny [DecidableEq F] [W.IsElliptic] (r : ℕ)
    (P : W.Point) :
    (Hom.ofIsogeny (iterateRelativeFrobeniusIsogeny p W r)).pointMap P =
      Point.mapAlong (iterateFrobenius F p r) (iterateFrobenius F p r).injective P := by
  rcases P with _ | ⟨a, b, h⟩
  · exact (Hom.pointMap_zero _).trans (Point.mapAlong_zero _ _).symm
  have := expChar_of_injective_algebraMap (algebraMap F W.FunctionField).injective p
  rw [Hom.pointMap_eq_iff, Hom.tautologicalPoint_ofIsogeny,
    ← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero _),
    Point.mapAlong_some, Point.equivBaseChangeSelf_some,
    some_sub_baseChange_mem_polePoints_iff, coe_pointEquivDegreeOnePlace_some,
    xCoord_tautologicalPoint_iterateRelativeFrobeniusIsogeny,
    yCoord_tautologicalPoint_iterateRelativeFrobeniusIsogeny, iterateFrobenius_def,
    iterateFrobenius_def, map_pow, map_pow, ← sub_pow_expChar_pow, ← sub_pow_expChar_pow,
    map_pow, map_pow]
  have hr : p ^ r ≠ 0 := pow_ne_zero r (expChar_ne_zero F p)
  exact ⟨pow_lt_one₀ zero_le (valuation_pointPlace_genericX_sub_lt_one W h.1) hr,
    pow_lt_one₀ zero_le (valuation_pointPlace_genericY_sub_lt_one W h.1) hr⟩
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
section
private theorem addPointHom {A B H : Type*} [Add A] [Add B] [FunLike H A B]
    [AddHomClass H A B] (g : H) (a b : A) : g (a+b) = g a + g b := map_add g a b
section
open WeierstrassCurve.Affine
namespace TauCeti.Isogeny.Hom
variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic]
section PointMap
variable [DecidableEq F]
private theorem pointMap_ofIsogeny_add_of_isSeparable [IsSepClosed F] (φ : Isogeny W₁ W₂)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] (P Q : W₁.Point) :
    (ofIsogeny φ).pointMap (P + Q) = (ofIsogeny φ).pointMap P + (ofIsogeny φ).pointMap Q := by
  rw [pointMap_ofIsogeny_eq_toPointHom, addPointHom, ← pointMap_ofIsogeny_eq_toPointHom,
    ← pointMap_ofIsogeny_eq_toPointHom]
private theorem pointMap_add_of_isSepClosed [IsSepClosed F] (f : Hom W₁ W₂) (P Q : W₁.Point) :
    f.pointMap (P + Q) = f.pointMap P + f.pointMap Q := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp only [zero_pointMap, add_zero]
  obtain ⟨r, χ, hχ, rfl⟩ :=
    exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq (ringExpChar F) φ
  simp only [← ofIsogeny_comp_ofIsogeny, comp_pointMap, pointMap_iterateRelativeFrobeniusIsogeny,
    Point.mapAlong_add, pointMap_ofIsogeny_add_of_isSeparable]
@[simp]
theorem pointMap_add (f : Hom W₁ W₂) (P Q : W₁.Point) :
    f.pointMap (P + Q) = f.pointMap P + f.pointMap Q := by
  classical
  let ι := algebraMap F (SeparableClosure F)
  apply Point.mapAlong_injective ι ι.injective
  rw [Point.mapAlong_add, ← pointMap_map, ← pointMap_map, ← pointMap_map, Point.mapAlong_add,
    pointMap_add_of_isSepClosed]
noncomputable def pointMapHom (f : Hom W₁ W₂) : W₁.Point →+ W₂.Point :=
  AddMonoidHom.mk' f.pointMap (pointMap_add f)
@[simp]
theorem pointMapHom_apply (f : Hom W₁ W₂) (P : W₁.Point) : f.pointMapHom P = f.pointMap P :=
  (rfl)
theorem mem_ker_pointMapHom_iff (f : Hom W₁ W₂) (P : W₁.Point) :
    P ∈ f.pointMapHom.ker ↔ f.pointMap P = 0 := by
  rw [AddMonoidHom.mem_ker, pointMapHom_apply]
theorem coe_pointMapHom (f : Hom W₁ W₂) : ⇑f.pointMapHom = f.pointMap :=
  funext f.pointMapHom_apply
@[simp]
theorem pointMap_neg (f : Hom W₁ W₂) (P : W₁.Point) : f.pointMap (-P) = -f.pointMap P :=
  f.pointMapHom.map_neg P
@[simp]
theorem pointMap_sub (f : Hom W₁ W₂) (P Q : W₁.Point) :
    f.pointMap (P - Q) = f.pointMap P - f.pointMap Q :=
  f.pointMapHom.map_sub P Q
@[simp]
theorem pointMap_nsmul (f : Hom W₁ W₂) (n : ℕ) (P : W₁.Point) :
    f.pointMap (n • P) = n • f.pointMap P :=
  f.pointMapHom.map_nsmul n P
@[simp]
theorem pointMap_zsmul (f : Hom W₁ W₂) (n : ℤ) (P : W₁.Point) :
    f.pointMap (n • P) = n • f.pointMap P :=
  f.pointMapHom.map_zsmul n P
theorem pointMap_surjective [IsAlgClosed F] {f : Hom W₁ W₂} (hf : f ≠ 0) :
    Function.Surjective f.pointMap := by
  obtain ⟨φ, rfl⟩ := (eq_zero_or_exists_ofIsogeny f).resolve_left hf
  obtain ⟨r, χ, hχ, rfl⟩ :=
    exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq (ringExpChar F) φ
  intro Q
  obtain ⟨P, rfl⟩ := χ.toPointHom_surjective Q
  obtain ⟨P, rfl⟩ := Point.mapAlong_surjective _ (iterateFrobenius F (ringExpChar F) r).injective
    (by rw [coe_iterateFrobenius]; exact (surjective_frobenius F _).iterate r) P
  refine ⟨P, ?_⟩
  rw [← ofIsogeny_comp_ofIsogeny, comp_pointMap, pointMap_iterateRelativeFrobeniusIsogeny,
    pointMap_ofIsogeny_eq_toPointHom]
end PointMap
@[simp]
theorem comp_add [W₃.IsElliptic] (h : Hom W₂ W₃) (f g : Hom W₁ W₂) :
    h.comp (f + g) = h.comp f + h.comp g := by
  classical
  refine map_injective (algebraMap F (SeparableClosure F)) ?_
  simp only [comp_map, map_add]
  exact comp_add_of_pointMap_add _ (pointMap_add _) _ _
noncomputable def compLeftHom [W₃.IsElliptic] (h : Hom W₂ W₃) :
    Hom W₁ W₂ →+ Hom W₁ W₃ :=
  AddMonoidHom.mk' h.comp (comp_add h)
@[simp]
theorem compLeftHom_apply [W₃.IsElliptic] (h : Hom W₂ W₃) (f : Hom W₁ W₂) :
    compLeftHom h f = h.comp f := (rfl)
@[simp]
theorem comp_neg [W₃.IsElliptic] (h : Hom W₂ W₃) (f : Hom W₁ W₂) :
    h.comp (-f) = -h.comp f :=
  (compLeftHom h).map_neg f
@[simp]
theorem comp_sub [W₃.IsElliptic] (h : Hom W₂ W₃) (f g : Hom W₁ W₂) :
    h.comp (f - g) = h.comp f - h.comp g :=
  (compLeftHom h).map_sub f g
@[simp]
theorem comp_zsmul [W₃.IsElliptic] (h : Hom W₂ W₃) (n : ℤ) (f : Hom W₁ W₂) :
    h.comp (n • f) = n • h.comp f :=
  (compLeftHom h).map_zsmul n f
@[simp]
theorem comp_nsmul [W₃.IsElliptic] (h : Hom W₂ W₃) (n : ℕ) (f : Hom W₁ W₂) :
    h.comp (n • f) = n • h.comp f :=
  (compLeftHom h).map_nsmul n f
noncomputable instance : Ring (Hom W₁ W₁) where
  __ := (inferInstance : MonoidWithZero (Hom W₁ W₁))
  __ := (inferInstance : AddCommGroup (Hom W₁ W₁))
  left_distrib := comp_add
  right_distrib g g' f := add_comp g g' f
instance : IsDomain (Hom W₁ W₁) :=
  NoZeroDivisors.to_isDomain _
instance : CharZero (Hom W₁ W₁) :=
  ⟨fun m n h ↦ Int.ofNat_inj.mp <| zsmul_id_injective (W₁ := W₁) <| by
    simpa only [← one_def, natCast_zsmul, nsmul_one] using h⟩
section BaseChange
variable {K : Type*} [Field K]
theorem map_one (f : F →+* K) : (1 : Hom W₁ W₁).map f = 1 :=
  id_map W₁ f
noncomputable def mapRingHom (f : F →+* K) : Hom W₁ W₁ →+* Hom (W₁.map f) (W₁.map f) where
  toFun h := h.map f
  map_zero' := zero_map f
  map_one' := map_one f
  map_add' h h' := map_add h h' f
  map_mul' h h' := comp_map h h' f
@[simp]
theorem mapRingHom_apply (f : F →+* K) (h : Hom W₁ W₁) : mapRingHom f h = h.map f := (rfl)
@[simp]
theorem map_pow (h : Hom W₁ W₁) (n : ℕ) (f : F →+* K) : (h ^ n).map f = h.map f ^ n :=
  (mapRingHom f).map_pow h n
end BaseChange
end TauCeti.Isogeny.Hom
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Differential
section
section
namespace WeierstrassCurve.Affine.FunctionField
variable {F K : Type*} [Field F] [Field K]
noncomputable def mapDifferential (W : WeierstrassCurve.Affine F) (f : F →+* K) :
    KaehlerDifferential F W.FunctionField →ₛₗ[FunctionField.map W f]
      KaehlerDifferential K (W.map f).FunctionField := by
  letI : Algebra F K := f.toAlgebra
  letI : Algebra W.FunctionField (W.map f).FunctionField :=
    (FunctionField.map W f).toAlgebra
  letI : Algebra F (W.map f).FunctionField :=
    ((algebraMap K (W.map f).FunctionField).comp f).toAlgebra
  letI : SMul F (W.map f).FunctionField :=
    (inferInstance : Algebra F (W.map f).FunctionField).toSMul
  letI : IsScalarTower F K (W.map f).FunctionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower F W.FunctionField (W.map f).FunctionField :=
    IsScalarTower.of_algebraMap_eq'
      (WeierstrassCurve.Affine.FunctionField.map_comp_algebraMap W f).symm
  letI : SMulCommClass K W.FunctionField (W.map f).FunctionField :=
    SMulCommClass.of_commMonoid K W.FunctionField (W.map f).FunctionField
  exact
    { toFun := KaehlerDifferential.map F K W.FunctionField (W.map f).FunctionField
      map_add' := map_add _
      map_smul' := fun c η ↦ by
        rw [LinearMap.map_smul, ← IsScalarTower.algebraMap_smul (W.map f).FunctionField c,
          RingHom.algebraMap_toAlgebra] }
@[simp]
theorem mapDifferential_D (W : WeierstrassCurve.Affine F) (f : F →+* K)
    (z : W.FunctionField) :
    mapDifferential W f (KaehlerDifferential.D F W.FunctionField z) =
      KaehlerDifferential.D K (W.map f).FunctionField (FunctionField.map W f z) := by
  simp [mapDifferential, KaehlerDifferential.map_D, RingHom.algebraMap_toAlgebra]
@[simp]
theorem map_invariantDifferentialDenom (W : WeierstrassCurve.Affine F) (f : F →+* K) :
    FunctionField.map W f (invariantDifferentialDenom W) =
      invariantDifferentialDenom (W.map f) := by
  simp [invariantDifferentialDenom_def, map_ofNat]
@[simp]
theorem mapDifferential_invariantDifferential (W : WeierstrassCurve.Affine F) (f : F →+* K) :
    mapDifferential W f (invariantDifferential W) =
      invariantDifferential (W.map f) := by
  rw [invariantDifferential_def, invariantDifferential_def]
  rw [(mapDifferential W f).map_smulₛₗ, mapDifferential_D]
  simp
theorem mapDifferential_eq_zero_iff (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (f : F →+* K) (η : KaehlerDifferential F W.FunctionField) :
    mapDifferential W f η = 0 ↔ η = 0 := by
  obtain ⟨c, hc, -⟩ := existsUnique_smul_invariantDifferential W η
  rw [← hc, (mapDifferential W f).map_smulₛₗ, mapDifferential_invariantDifferential]
  constructor
  · intro h
    have hc₀ : FunctionField.map W f c = 0 :=
      (smul_eq_zero.mp h).resolve_right (invariantDifferential_ne_zero (W.map f))
    rw [map_eq_zero_iff _ (FunctionField.map W f).injective] at hc₀
    rw [hc₀, zero_smul]
  · intro h
    have hc₀ : c = 0 :=
      (smul_eq_zero.mp h).resolve_right (invariantDifferential_ne_zero W)
    rw [hc₀, map_zero, zero_smul]
end WeierstrassCurve.Affine.FunctionField
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
section
section
open WeierstrassCurve.Affine
namespace TauCeti
namespace Isogeny
variable {F K : Type*} [Field F] [Field K]
variable {W₁ W₂ : WeierstrassCurve.Affine F}
theorem mapDifferential_pullback_invariantDifferential (φ : Isogeny W₁ W₂)
    (f : F →+* K) :
    WeierstrassCurve.Affine.FunctionField.mapDifferential W₁ f
        (φ.pullbackDifferential (invariantDifferential W₂)) =
      (φ.map f).pullbackDifferential (invariantDifferential (W₂.map f)) := by
  rw [invariantDifferential_def, invariantDifferential_def]
  simp only [pullbackDifferential_smul, pullbackDifferential_D, map_inv₀,
    (WeierstrassCurve.Affine.FunctionField.mapDifferential W₁ f).map_smulₛₗ,
    WeierstrassCurve.Affine.FunctionField.mapDifferential_D]
  rw [← WeierstrassCurve.Affine.FunctionField.map_invariantDifferentialDenom W₂ f,
    ← WeierstrassCurve.Affine.FunctionField.map_genericX W₂ f,
    map_fieldPullback_map, map_fieldPullback_map]
theorem isSeparable_map_iff [W₁.IsElliptic] [W₂.IsElliptic] (φ : Isogeny W₁ W₂)
    (f : F →+* K) :
    Algebra.IsSeparable (φ.map f).fieldPullback.fieldRange (W₁.map f).FunctionField ↔
      Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField := by
  rw [isSeparable_iff_pullbackDifferential_ne_zero,
    isSeparable_iff_pullbackDifferential_ne_zero,
    ← mapDifferential_pullback_invariantDifferential]
  exact not_congr
    (WeierstrassCurve.Affine.FunctionField.mapDifferential_eq_zero_iff W₁ f _)
theorem isSeparable_map [W₁.IsElliptic] [W₂.IsElliptic] (φ : Isogeny W₁ W₂)
    (f : F →+* K) [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    Algebra.IsSeparable (φ.map f).fieldPullback.fieldRange (W₁.map f).FunctionField :=
  (isSeparable_map_iff φ f).2 inferInstance
theorem isSeparable_of_map [W₁.IsElliptic] [W₂.IsElliptic] (φ : Isogeny W₁ W₂)
    (f : F →+* K)
    [Algebra.IsSeparable (φ.map f).fieldPullback.fieldRange (W₁.map f).FunctionField] :
    Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField :=
  (isSeparable_map_iff φ f).1 inferInstance
open WeierstrassCurve in
instance isSeparable_baseChange [Algebra F K] {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic]
    [W₂.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField] :
    Algebra.IsSeparable (φ.baseChange K).fieldPullback.fieldRange (W₁⁄K).toAffine.FunctionField :=
  isSeparable_map φ (algebraMap F K)
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
section
section
open TauCeti
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F) [W.IsElliptic]
@[simp]
theorem translation_smul_pointEquivDegreeOnePlace (P Q : W.Point) :
    translation W (Point.equivBaseChangeSelf W P) • (pointEquivDegreeOnePlace W Q).1 =
      (pointEquivDegreeOnePlace W (Q - P)).1 := by
  set σ := translation W (Point.equivBaseChangeSelf W P)
  set v := pointEquivDegreeOnePlace W Q
  have hdeg : (σ • v.1).degree = 1 := (Place.degree_smul σ v.1).trans v.2
  set R := (pointEquivDegreeOnePlace W).symm ⟨σ • v.1, hdeg⟩ with hR
  suffices R = Q - P by rw [← this, hR, Equiv.apply_symm_apply]
  apply (Point.equivBaseChangeSelf W).injective
  have hgen : genericPoint W = Point.map (σ : W.FunctionField →ₐ[F] W.FunctionField)
      (translatedGenericPoint W (-Point.equivBaseChangeSelf W P)) := by
    rw [map_translation_translatedGenericPoint, neg_add_cancel,
      translatedGenericPoint_zero]
  rw [← reductionOfDegreeEqOne_genericPoint W R, hR, Equiv.apply_symm_apply, hgen,
    reductionOfDegreeEqOne_smul_map W σ v.2, translatedGenericPoint_def, map_add,
    reductionOfDegreeEqOne_genericPoint, reductionOfDegreeEqOne_baseChange, map_sub,
    sub_eq_add_neg]
end WeierstrassCurve.Affine
section
namespace TauCeti
end TauCeti
open TauCeti
open WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F) [W.IsElliptic]
theorem WeierstrassCurve.Affine.valuation_translation_le_one
    {P : (W⁄F).toAffine.Point} (hP : P ≠ 0)
    (r : W.CoordinateRing) :
    W.infinityPlace (translation W P (algebraMap W.CoordinateRing W.FunctionField r)) ≤ 1 := by
  let Q := (Point.equivBaseChangeSelf W).symm P
  have hQ : Q ≠ 0 := by
    intro h
    have := congrArg (Point.equivBaseChangeSelf W) h
    exact hP (by simpa [Q] using this)
  have hplace : (translation W P)⁻¹ • Place.infinity W ≠ Place.infinity W := by
    rw [← translation_neg, ← (Point.equivBaseChangeSelf W).apply_symm_apply P, ← map_neg,
      ← coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def,
      translation_smul_pointEquivDegreeOnePlace, zero_sub, neg_neg]
    intro h
    have := (pointEquivDegreeOnePlace W).injective (Subtype.ext h)
    exact hQ (by simpa [Q] using this)
  simpa only [Place.valuation_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm,
    Place.valuation_infinity] using
    Place.valuation_algebraMap_le_one_of_ne_infinity hplace r
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F]
  {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁ W₂) [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField]
private theorem translation_fieldPullback_of_forall_exists {P : W₁.Point} {z : W₂.FunctionField}
    (hz : ∀ (x' y' : F) (h' : W₂.Nonsingular x' y'), ∃ c : F,
      (Place.ofPrime F W₂.FunctionField (CoordinateRing.pointPlace h'.1)).valuation
        (z - algebraMap F W₂.FunctionField c) < 1) :
    translation W₁ (Point.equivBaseChangeSelf W₁ P) (φ.fieldPullback z) =
      φ.fieldPullback (translation W₂ (Point.equivBaseChangeSelf W₂ (φ.toPointHom P)) z) := by
  set σ := translation W₁ (Point.equivBaseChangeSelf W₁ P) with hσ
  set ρ := translation W₂ (Point.equivBaseChangeSelf W₂ (φ.toPointHom P)) with hρ
  set g := σ (φ.fieldPullback z) - φ.fieldPullback (ρ z) with hg
  have hzero : ∀ Q : W₁.Point, φ.toPointHom Q ≠ 0 → φ.toPointHom (Q + P) ≠ 0 →
      (pointEquivDegreeOnePlace W₁ Q).1.valuation g < 1 := by
    intro Q hQ hQP
    obtain ⟨x', y', h', hQP'⟩ : ∃ x' y' h', φ.toPointHom (Q + P) = .some x' y' h' := by
      cases h : φ.toPointHom (Q + P) with
      | zero => exact (hQP h).elim
      | some x' y' h' => exact ⟨x', y', h', rfl⟩
    obtain ⟨x'', y'', h'', hQ'⟩ : ∃ x' y' h', φ.toPointHom Q = .some x' y' h' := by
      cases h : φ.toPointHom Q with
      | zero => exact (hQ h).elim
      | some x' y' h' => exact ⟨x', y', h', rfl⟩
    obtain ⟨c, hc⟩ := hz x' y' h'
    have hσval : (pointEquivDegreeOnePlace W₁ Q).1.valuation
        (σ (φ.fieldPullback z) - algebraMap F W₁.FunctionField c) < 1 := by
      have hsmul : σ • (pointEquivDegreeOnePlace W₁ (Q + P)).1 =
          (pointEquivDegreeOnePlace W₁ Q).1 := by
        rw [hσ, translation_smul_pointEquivDegreeOnePlace, add_sub_cancel_right]
      have hval := φ.valuation_fieldPullback_lt_one_of_toPointHom_eq_some hQP' hc
      rw [map_sub, AlgHom.commutes] at hval
      rw [← σ.commutes c, ← map_sub, ← hsmul, Place.valuation_smul_apply]
      exact hval
    have hρval : (Place.ofPrime F W₂.FunctionField (CoordinateRing.pointPlace h''.1)).valuation
        (ρ z - algebraMap F W₂.FunctionField c) < 1 := by
      have hsmul : ρ • (pointEquivDegreeOnePlace W₂ (φ.toPointHom (Q + P))).1 =
          (pointEquivDegreeOnePlace W₂ (φ.toPointHom Q)).1 := by
        rw [hρ, translation_smul_pointEquivDegreeOnePlace, map_add, add_sub_cancel_right]
      rw [hQP', hQ', coe_pointEquivDegreeOnePlace_some, coe_pointEquivDegreeOnePlace_some]
        at hsmul
      rw [← ρ.commutes c, ← map_sub, ← hsmul, Place.valuation_smul_apply]
      exact hc
    have hval := φ.valuation_fieldPullback_lt_one_of_toPointHom_eq_some hQ' hρval
    rw [map_sub, AlgHom.commutes] at hval
    rw [hg, ← sub_sub_sub_cancel_right _ _ (algebraMap F W₁.FunctionField c)]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hσval hval)
  by_contra hne
  have hg0 : g ≠ 0 := sub_ne_zero.mpr hne
  have hfib : {Q : W₁.Point | φ.toPointHom Q = 0 ∨ φ.toPointHom (Q + P) = 0}.Finite :=
    (φ.finite_setOf_toPointHom_eq 0).union
      ((φ.finite_setOf_toPointHom_eq 0).preimage (add_left_injective P).injOn)
  have hf : Function.Injective fun Q : W₁.Point ↦ (pointEquivDegreeOnePlace W₁ Q).1 :=
    Subtype.val_injective.comp (pointEquivDegreeOnePlace W₁).injective
  refine ((Set.infinite_image_iff hf.injOn).mpr hfib.infinite_compl).mono ?_
    (Place.finite_setOf_ord_pos W₁.isFunctionField g)
  rintro _ ⟨Q, hQ, rfl⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hQ
  exact (Place.valuation_lt_one_iff_ord_pos _ hg0).mp (hzero Q hQ.1 hQ.2)
theorem translation_fieldPullback (P : W₁.Point) (z : W₂.FunctionField) :
    translation W₁ (Point.equivBaseChangeSelf W₁ P) (φ.fieldPullback z) =
      φ.fieldPullback (translation W₂ (Point.equivBaseChangeSelf W₂ (φ.toPointHom P)) z) := by
  set σ := translation W₁ (Point.equivBaseChangeSelf W₁ P)
  set ρ := translation W₂ (Point.equivBaseChangeSelf W₂ (φ.toPointHom P))
  have hcoord : (σ.toAlgHom.comp φ.fieldPullback).comp
      (IsScalarTower.toAlgHom F W₂.CoordinateRing W₂.FunctionField) =
      (φ.fieldPullback.comp ρ.toAlgHom).comp
        (IsScalarTower.toAlgHom F W₂.CoordinateRing W₂.FunctionField) := by
    refine CoordinateRing.algHom_ext ?_ ?_
    · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        ← AdjoinRoot.mk_C, ← genericX_def]
      exact φ.translation_fieldPullback_of_forall_exists fun x' _ h' ↦
        ⟨x', valuation_pointPlace_genericX_sub_lt_one W₂ h'.1⟩
    · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        ← AdjoinRoot.mk_X, ← genericY_def]
      exact φ.translation_fieldPullback_of_forall_exists fun _ y' h' ↦
        ⟨y', valuation_pointPlace_genericY_sub_lt_one W₂ h'.1⟩
  have hext := IsFractionRing.ringHom_ext (A := W₂.CoordinateRing) (K := W₂.FunctionField)
    (f1 := (σ.toAlgHom.comp φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField))
    (f2 := (φ.fieldPullback.comp ρ.toAlgHom : W₂.FunctionField →+* W₁.FunctionField))
    fun x ↦ AlgHom.congr_fun hcoord x
  exact RingHom.congr_fun hext z
theorem mem_ker_iff_toPointHom_eq_zero (P : W₁.Point) :
    Point.equivBaseChangeSelf W₁ P ∈ φ.ker ↔ φ.toPointHom P = 0 := by
  constructor
  · intro hP
    let _ := φ.fieldPullback.toRingHom.toAlgebra
    have := φ.isScalarTower_of_algebraMap_eq_fieldPullback fun _ ↦ rfl
    have := φ.finiteDimensional_functionField fun _ ↦ rfl
    set σ := translation W₁ (Point.equivBaseChangeSelf W₁ P)
    have hfix : ∀ z : W₂.FunctionField,
        σ.symm (algebraMap W₂.FunctionField W₁.FunctionField z) =
          algebraMap W₂.FunctionField W₁.FunctionField z := fun z ↦
      σ.symm_apply_eq.mpr (mem_ker_iff.mp hP _ ⟨z, rfl⟩).symm
    have hres : ∀ v : Place F W₁.FunctionField,
        (σ • v).restrict F W₂.FunctionField = v.restrict F W₂.FunctionField := fun v ↦ by
      rw [Place.restrict_eq_iff_isEquiv_comap]
      have : (σ • v).valuation.comap (algebraMap W₂.FunctionField W₁.FunctionField) =
          v.valuation.comap (algebraMap W₂.FunctionField W₁.FunctionField) :=
        Valuation.ext fun z ↦ by
          rw [Valuation.comap_apply, Valuation.comap_apply, Place.valuation_smul, hfix]
      rw [this]
      exact (Place.restrict_eq_iff_isEquiv_comap F W₂.FunctionField v _).mp rfl
    have h := φ.coe_pointEquivDegreeOnePlace_toPointHom (fun _ ↦ rfl) P
    rw [← hres (pointEquivDegreeOnePlace W₁ P).1, translation_smul_pointEquivDegreeOnePlace,
      sub_self, ← φ.coe_pointEquivDegreeOnePlace_toPointHom (fun _ ↦ rfl) 0, map_zero] at h
    exact (pointEquivDegreeOnePlace W₂).injective (Subtype.ext h)
  · intro hP
    refine mem_ker_iff.mpr fun _ hz ↦ ?_
    obtain ⟨z, rfl⟩ := AlgHom.mem_fieldRange.mp hz
    rw [translation_fieldPullback, hP, map_zero, translation_zero, AlgEquiv.one_apply]
theorem ker_eq_map_ker_toPointHom :
    φ.ker = φ.toPointHom.ker.map (Point.equivBaseChangeSelf W₁).toAddMonoidHom := by
  ext P
  rw [AddSubgroup.mem_map_equiv, AddMonoidHom.mem_ker, ← mem_ker_iff_toPointHom_eq_zero,
    AddEquiv.apply_symm_apply]
@[simp] theorem card_ker_eq_degree : Nat.card φ.ker = φ.degree := by
  rw [ker_eq_map_ker_toPointHom, ← φ.card_ker_toPointHom_eq_degree]
  exact (Nat.card_congr (φ.toPointHom.ker.equivMapOfInjective _
    (Point.equivBaseChangeSelf W₁).injective).toEquiv).symm
omit [DecidableEq F] in
instance isGalois_fieldRange : IsGalois φ.fieldPullback.fieldRange W₁.FunctionField := by
  classical
  exact (φ.card_ker_eq_degree_iff_isGalois_and_forall_exists_translation.mp
    φ.card_ker_eq_degree).1
theorem exists_mem_ker_translation_eq_of_mem_fixingSubgroup
    {σ : W₁.FunctionField ≃ₐ[F] W₁.FunctionField}
    (hσ : σ ∈ φ.fieldPullback.fieldRange.fixingSubgroup) :
    ∃ P ∈ φ.ker, translation W₁ P = σ := by
  obtain ⟨P, rfl⟩ :=
    (φ.card_ker_eq_degree_iff_isGalois_and_forall_exists_translation.mp φ.card_ker_eq_degree).2 σ hσ
  exact ⟨P, mem_ker_iff.mpr fun z hz ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ z hz,
    rfl⟩
theorem translationFixedField_ker :
    translationFixedField W₁ φ.ker = φ.fieldPullback.fieldRange :=
  le_antisymm (φ.card_ker_eq_degree_iff.mp φ.card_ker_eq_degree)
    (φ.ker_def ▸ le_translationFixedField_translationFixingSubgroup W₁ _)
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.BaseChange
section
section
open WeierstrassCurve.Affine
namespace TauCeti.Isogeny
variable {F K : Type*} [Field F] [Field K] (W : WeierstrassCurve.Affine F) (f : F →+* K)
@[simp]
theorem map_psiFunctionField (n : ℤ) :
    FunctionField.map W f (psiFunctionField W n) = psiFunctionField (W.map f) n := by
  rw [psiFunctionField_def, psiFunctionField_def, FunctionField.map_algebraMap_coordinateRing,
    CoordinateRing.map_mk, WeierstrassCurve.map_ψ]
@[simp]
theorem map_phiFunctionField (n : ℤ) :
    FunctionField.map W f (phiFunctionField W n) = phiFunctionField (W.map f) n := by
  rw [phiFunctionField_def, phiFunctionField_def, FunctionField.map_algebraMap_coordinateRing,
    CoordinateRing.map_mk, WeierstrassCurve.map_φ]
@[simp]
theorem map_omegaFunctionField (n : ℤ) :
    FunctionField.map W f (omegaFunctionField W n) = omegaFunctionField (W.map f) n := by
  rw [omegaFunctionField_def, omegaFunctionField_def,
    FunctionField.map_algebraMap_coordinateRing, CoordinateRing.map_mk, WeierstrassCurve.map_ω]
@[simp]
theorem map_mulByIntX (n : ℤ) :
    FunctionField.map W f (mulByIntX W n) = mulByIntX (W.map f) n := by
  rw [mulByIntX_def, mulByIntX_def, map_div₀, map_pow, map_phiFunctionField,
    map_psiFunctionField]
@[simp]
theorem map_mulByIntY (n : ℤ) :
    FunctionField.map W f (mulByIntY W n) = mulByIntY (W.map f) n := by
  rw [mulByIntY_def, mulByIntY_def, map_div₀, map_pow, map_omegaFunctionField,
    map_psiFunctionField]
@[simp]
theorem mulByIntIsogeny_map [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    (mulByIntIsogeny W hn).map f = mulByIntIsogeny (W.map f) (n := n)
      (map_psiFunctionField W f n ▸
        (map_ne_zero_iff _ (FunctionField.map W f).injective).2 hn) := by
  refine eq_of_pullback_coords rfl _ _ ?_ ?_
  · rw [map_pullback, CoordinatePullback.map_of_X, mulByIntIsogeny_pullback,
      mulByIntIsogeny_pullback, mulByIntPullback_X, mulByIntPullback_X, map_mulByIntX]
  · rw [map_pullback, CoordinatePullback.map_root, mulByIntIsogeny_pullback,
      mulByIntIsogeny_pullback, mulByIntPullback_Y, mulByIntPullback_Y, map_mulByIntY]
end TauCeti.Isogeny
end
end

-- TauCeti.Algebra.Module.Torsion.Basic
section
section
namespace AddSubgroup
theorem le_torsionBy_natCard {A : Type*} [AddCommGroup A] {H : AddSubgroup A} :
    H ≤ A[(Nat.card H : ℤ)] := fun x hx ↦
  torsionBy.nsmul_iff.mpr <| by
    have : Nat.card H • (⟨x, hx⟩ : H) = 0 := card_nsmul_eq_zero'
    exact congrArg Subtype.val this
theorem torsionBy_pow_succ_le_zmultiples {A : Type*} [AddCommGroup A] {n : ℤ} {y : A} {k : ℕ}
    (h : A[n] ≤ zmultiples (n ^ k • y)) : A[n ^ (k + 1)] ≤ zmultiples y := by
  have mem {m : ℤ} {z : A} : z ∈ A[m] ↔ m • z = 0 := Submodule.mem_torsionBy_iff m z
  induction k generalizing y with
  | zero => simpa using h
  | succ k ih =>
    intro x hx
    obtain ⟨m, hm⟩ : n • x ∈ zmultiples (n • y) := by
      refine ih (by rwa [smul_smul, ← pow_succ]) (mem.2 ?_)
      rw [smul_smul, ← pow_succ, mem.1 hx]
    have hxm : n • (x - m • y) = 0 := by rw [smul_sub, ← hm, smul_comm, sub_self]
    obtain ⟨m', hm'⟩ := h (mem.2 hxm)
    rw [← sub_add_cancel x (m • y), ← hm']
    exact add_mem (zsmul_mem (zsmul_mem_zmultiples y _) m') (zsmul_mem_zmultiples y m)
end AddSubgroup
namespace TauCeti
namespace AddSubgroup
def torsionByPiEquiv {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)] (n : ℤ) :
    AddSubgroup.torsionBy (∀ i, A i) n ≃+
      (∀ i, AddSubgroup.torsionBy (A i) n) where
  toFun x i := ⟨x.1 i, by
    have hx : n • (x.1 : ∀ i, A i) = 0 :=
      (Submodule.mem_torsionBy_iff _ _).mp x.2
    exact (Submodule.mem_torsionBy_iff _ _).2 <|
      by simpa only [Pi.smul_apply, Pi.zero_apply] using congrFun hx i⟩
  invFun x := ⟨fun i ↦ x i, by
    apply (Submodule.mem_torsionBy_iff _ _).2
    ext i
    simpa only [Pi.smul_apply, Pi.zero_apply] using
      (Submodule.mem_torsionBy_iff _ _).mp (x i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
@[simp]
theorem torsionByPiEquiv_apply_coe {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    (n : ℤ) (x : AddSubgroup.torsionBy (∀ i, A i) n) (i : ι) :
    ((torsionByPiEquiv A n x i : AddSubgroup.torsionBy (A i) n) : A i) = x.1 i :=
  by simp [torsionByPiEquiv]
@[simp]
theorem torsionByPiEquiv_symm_apply_coe {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    (n : ℤ) (x : ∀ i, AddSubgroup.torsionBy (A i) n) (i : ι) :
    (((torsionByPiEquiv A n).symm x : AddSubgroup.torsionBy (∀ i, A i) n) :
      ∀ i, A i) i = (x i).1 :=
  by simp [torsionByPiEquiv]
def torsionByTorsionByEquiv {A : Type*} [AddCommGroup A] {a b : ℤ} (hab : a ∣ b) :
    AddSubgroup.torsionBy (AddSubgroup.torsionBy A b) a ≃+
      AddSubgroup.torsionBy A a := by
  have ha (x : AddSubgroup.torsionBy A a) : a • (x.1 : A) = 0 :=
    (Submodule.mem_torsionBy_iff _ _).mp x.2
  exact
    { toFun := fun x ↦ ⟨x.1.1, (Submodule.mem_torsionBy_iff _ _).2 <| by
          have hx := (Submodule.mem_torsionBy_iff _ _).mp x.2
          exact congrArg Subtype.val hx⟩
      invFun := fun x ↦
        ⟨⟨x.1, (Submodule.mem_torsionBy_iff _ _).2 <| by
            obtain ⟨c, rfl⟩ := hab
            calc
              (a * c) • (x.1 : A) = c • (a • (x.1 : A)) := by rw [mul_comm a c, mul_zsmul]
              _ = 0 := by simp only [ha x, smul_zero]⟩,
          (Submodule.mem_torsionBy_iff _ _).2 <| Subtype.ext <| ha x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
@[simp]
theorem torsionByTorsionByEquiv_apply_coe {A : Type*} [AddCommGroup A] {a b : ℤ} (hab : a ∣ b)
    (x : AddSubgroup.torsionBy (AddSubgroup.torsionBy A b) a) :
    ((torsionByTorsionByEquiv hab x : AddSubgroup.torsionBy A a) : A) = x.1.1 :=
  by simp [torsionByTorsionByEquiv]
@[simp]
theorem torsionByTorsionByEquiv_symm_apply_coe {A : Type*} [AddCommGroup A] {a b : ℤ}
    (hab : a ∣ b) (x : AddSubgroup.torsionBy A a) :
    (((torsionByTorsionByEquiv hab).symm x :
      AddSubgroup.torsionBy (AddSubgroup.torsionBy A b) a) : A) = x.1 :=
  by simp [torsionByTorsionByEquiv]
end AddSubgroup
end TauCeti
namespace AddEquiv
def torsionByCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (n : ℤ) :
    AddSubgroup.torsionBy A n ≃+ AddSubgroup.torsionBy B n where
  toFun x := ⟨e x, by
    have hx : n • (x.1 : A) = 0 := (Submodule.mem_torsionBy_iff _ _).mp x.2
    apply (Submodule.mem_torsionBy_iff _ _).2
    calc
      n • e x = e (n • (x.1 : A)) := (map_zsmul e n x.1).symm
      _ = e 0 := congrArg e hx
      _ = 0 := map_zero e⟩
  invFun x := ⟨e.symm x, by
    have hx : n • (x.1 : B) = 0 := (Submodule.mem_torsionBy_iff _ _).mp x.2
    apply (Submodule.mem_torsionBy_iff _ _).2
    calc
      n • e.symm x = e.symm (n • (x.1 : B)) := (map_zsmul e.symm n x.1).symm
      _ = e.symm 0 := congrArg e.symm hx
      _ = 0 := map_zero e.symm⟩
  left_inv x := Subtype.ext (e.left_inv x)
  right_inv x := Subtype.ext (e.right_inv x)
  map_add' _ _ := Subtype.ext (e.map_add _ _)
@[simp]
theorem torsionByCongr_apply_coe {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    (n : ℤ) (x : AddSubgroup.torsionBy A n) :
    ((torsionByCongr e n x : AddSubgroup.torsionBy B n) : B) = e x.1 :=
  by simp [torsionByCongr]
@[simp]
theorem torsionByCongr_symm_apply_coe {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (n : ℤ) (x : AddSubgroup.torsionBy B n) :
    (((torsionByCongr e n).symm x : AddSubgroup.torsionBy A n) : A) = e.symm x.1 :=
  by simp [torsionByCongr]
end AddEquiv
open scoped nonZeroDivisors
section
namespace TauCeti
end TauCeti
open TauCeti
section
namespace TauCeti.Submodule
end TauCeti.Submodule
open TauCeti.Submodule
variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]
theorem TauCeti.Submodule.comap_torsion_le_of_comp_eq_smul {f : M →ₗ[R] N} {g : N →ₗ[R] M} {a : R} (ha : a ∈ R⁰)
    (hgf : ∀ x, g (f x) = a • x) :
    (Submodule.torsion R N).comap f ≤ Submodule.torsion R M := by
  intro x hx
  obtain ⟨b, hb⟩ := (Submodule.mem_torsion_iff _).mp
    (Submodule.mem_comap.mp hx)
  refine (Submodule.mem_torsion_iff x).mpr ⟨b * ⟨a, ha⟩, ?_⟩
  rw [mul_smul, Submonoid.smul_def ⟨a, ha⟩, ← hgf, Submonoid.smul_def, ← map_smul,
    ← Submonoid.smul_def, hb, map_zero]
theorem LinearMap.le_comap_torsion (f : M →ₗ[R] N) :
    Submodule.torsion R M ≤ (Submodule.torsion R N).comap f := fun x hx ↦ by
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hx
  exact (Submodule.mem_torsion_iff _).mpr
    ⟨a, by rw [← LinearMap.map_smul_of_tower, ha, map_zero]⟩
theorem TauCeti.Submodule.prodMk_mem_torsion {x : M} {y : N} (hx : x ∈ Submodule.torsion R M)
    (hy : y ∈ Submodule.torsion R N) : (x, y) ∈ Submodule.torsion R (M × N) := by
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp hx
  obtain ⟨b, hb⟩ := (Submodule.mem_torsion_iff _).mp hy
  refine (Submodule.mem_torsion_iff _).mpr ⟨a * b, Prod.ext ?_ ?_⟩
  · rw [Prod.smul_fst, mul_comm, mul_smul, ha, smul_zero, Prod.fst_zero]
  · rw [Prod.smul_snd, mul_smul, hb, smul_zero, Prod.snd_zero]
variable (R M N) in
def TauCeti.Submodule.torsionProdEquiv :
    Submodule.torsion R (M × N) ≃ₗ[R]
      Submodule.torsion R M × Submodule.torsion R N where
  toFun x := (⟨x.1.1, (LinearMap.fst R M N).le_comap_torsion x.2⟩,
    ⟨x.1.2, (LinearMap.snd R M N).le_comap_torsion x.2⟩)
  invFun x := ⟨(x.1, x.2), prodMk_mem_torsion x.1.2 x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp]
theorem TauCeti.Submodule.torsionProdEquiv_apply_fst_coe (x : Submodule.torsion R (M × N)) :
    ((torsionProdEquiv R M N x).1 : M) = (x : M × N).1 := by
  simp [torsionProdEquiv]
@[simp]
theorem TauCeti.Submodule.torsionProdEquiv_apply_snd_coe (x : Submodule.torsion R (M × N)) :
    ((torsionProdEquiv R M N x).2 : N) = (x : M × N).2 := by
  simp [torsionProdEquiv]
@[simp]
theorem TauCeti.Submodule.torsionProdEquiv_symm_apply_coe
    (x : Submodule.torsion R M × Submodule.torsion R N) :
    ((torsionProdEquiv R M N).symm x : M × N) = ((x.1 : M), (x.2 : N)) := by
  simp [torsionProdEquiv]
end
end
namespace Module.IsTorsion
variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]
theorem of_injective (hN : Module.IsTorsion R N) {f : M →ₗ[R] N} (hf : Function.Injective f) :
    Module.IsTorsion R M := fun x ↦ by
  obtain ⟨a, ha⟩ := @hN (f x)
  exact ⟨a, hf (by rw [LinearMap.map_smul_of_tower, ha, map_zero])⟩
theorem of_surjective (hM : Module.IsTorsion R M) {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Module.IsTorsion R N := fun y ↦ by
  obtain ⟨x, rfl⟩ := hf y
  exact (Submodule.mem_torsion_iff _).mp
    (f.le_comap_torsion ((Submodule.mem_torsion_iff x).mpr (@hM x)))
theorem prod (hM : Module.IsTorsion R M) (hN : Module.IsTorsion R N) :
    Module.IsTorsion R (M × N) := fun x ↦
  (Submodule.mem_torsion_iff _).mp (TauCeti.Submodule.prodMk_mem_torsion
    ((Submodule.mem_torsion_iff _).mpr (@hM x.1))
    ((Submodule.mem_torsion_iff _).mpr (@hN x.2)))
end Module.IsTorsion
namespace Submodule
variable {R M : Type*} [CommSemiring R] [NoZeroDivisors R] [Nontrivial R] [AddCommMonoid M]
  [Module R M]
theorem exists_smul_mem_of_forall_exists_smul_mem (N : Submodule R M) {ι : Type*}
    (s : Finset ι) {v : ι → M} (h : ∀ i ∈ s, ∃ r : R, r ≠ 0 ∧ r • v i ∈ N) :
    ∃ r : R, r ≠ 0 ∧ ∀ i ∈ s, r • v i ∈ N := by
  classical
  choose! r hr0 hr using h
  refine ⟨∏ i ∈ s, r i, Finset.prod_ne_zero_iff.mpr hr0, fun i hi ↦ ?_⟩
  rw [← Finset.prod_erase_mul _ _ hi, mul_smul]
  exact N.smul_mem _ (hr i hi)
end Submodule
namespace Ideal
theorem isTorsion_quotient_of_mem {R : Type*} [CommRing R] {I : Ideal R} {a : R}
    (haI : a ∈ I) (ha : a ∈ R⁰) : Module.IsTorsion R (R ⧸ I) := by
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I x
  refine ⟨⟨a, ha⟩, ?_⟩
  rw [Submonoid.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    smul_eq_mul]
  exact I.mul_mem_right y haI
end Ideal
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapEquiv
section
section
open scoped WeierstrassCurve
namespace WeierstrassCurve.Affine.Point
variable {F K L M : Type*} [Field F] [Field K] [Field L] [Field M]
  [DecidableEq K] [DecidableEq L] [DecidableEq M]
  [Algebra F K] [Algebra F L] [Algebra F M] (W : WeierstrassCurve F) [W.IsElliptic]
noncomputable def mapEquiv (e : K ≃ₐ[F] L) :
    (W⁄K).toAffine.Point ≃+ (W⁄L).toAffine.Point where
  toFun := Point.map e.toAlgHom
  invFun := Point.map e.symm.toAlgHom
  left_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp only [Point.map_some]
      congr <;> exact e.symm_apply_apply _
  right_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp only [Point.map_some]
      congr <;> exact e.apply_symm_apply _
  map_add' := map_add (Point.map e.toAlgHom)
omit [W.IsElliptic] in
@[simp]
theorem mapEquiv_apply (e : K ≃ₐ[F] L) (P : (W⁄K).toAffine.Point) :
    mapEquiv W e P = Point.map e.toAlgHom P :=
  by rw [mapEquiv]; rfl
omit [W.IsElliptic] in
theorem mapEquiv_symm_apply (e : K ≃ₐ[F] L) (P : (W⁄L).toAffine.Point) :
    (mapEquiv W e).symm P = Point.map e.symm.toAlgHom P :=
  by rw [mapEquiv]; rfl
omit [W.IsElliptic] in
@[simp]
theorem mapEquiv_refl : mapEquiv W (AlgEquiv.refl : K ≃ₐ[F] K) = AddEquiv.refl _ := by
  ext P
  exact Point.map_id P
omit [W.IsElliptic] in
@[simp]
theorem mapEquiv_trans (e : K ≃ₐ[F] L) (f : L ≃ₐ[F] M) :
    mapEquiv W (e.trans f) = (mapEquiv W e).trans (mapEquiv W f) := by
  ext P
  exact (Point.map_map e.toAlgHom f.toAlgHom P).symm
omit [W.IsElliptic] in
@[simp]
theorem mapEquiv_symm (e : K ≃ₐ[F] L) :
    (mapEquiv W e).symm = mapEquiv W e.symm :=
  by
    ext P
    rw [mapEquiv_symm_apply, mapEquiv_apply]
end WeierstrassCurve.Affine.Point
end
end
