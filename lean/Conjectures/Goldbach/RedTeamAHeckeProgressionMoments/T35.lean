import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.CharP.Defs
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T34

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Place
section
section
open Polynomial IsDedekindDomain TauCeti TauCeti.AlgebraicGeometry
open scoped WithZero
namespace WeierstrassCurve.Affine.FunctionField
variable {F K : Type*} [Field F] [Field K] (W : WeierstrassCurve.Affine F) (f : F →+* K)
theorem isTrivialOn_comap_valuation_map (w : Place K (W.map f).FunctionField) :
    (w.valuation.comap (map W f)).IsTrivialOn F where
  eq_one a ha := by
    rw [Valuation.comap_apply, map_algebraMap]
    exact Valuation.IsTrivialOn.eq_one (f a) ((map_ne_zero f).mpr ha)
private theorem comap_valuation_infinity_map :
    (Place.infinity (W.map f)).valuation.comap (map W f) = (Place.infinity W).valuation := by
  have hxy (V : WeierstrassCurve.Affine K) : V.infinityPlace (V.genericX / V.genericY) =
      WithZero.exp (-1) := by
    rw [genericX_eq_algebraMap, IsScalarTower.algebraMap_apply K[X] V.CoordinateRing
      V.FunctionField, genericY_def, infinityPlace.X_div_mk_Y]
  refine Valuation.eq_of_isEquiv_of_surjective (Valuation.surjective_of_map_eq_exp_neg_one _
    (t := W.genericX / W.genericY) ?_) (Place.valuation_surjective _) ?_
  · rw [Valuation.comap_apply, map_div₀, map_genericX, map_genericY, Place.valuation_infinity,
      hxy]
  · rw [Place.valuation_infinity, Place.valuation_infinity]
    exact isEquiv_comap_infinityPlace_map W f
variable [W.IsElliptic]
private theorem comap_valuation_ofPrime_pointPlace_map {x y : F} (h : W.Nonsingular x y) :
    (Place.ofPrime K (W.map f).FunctionField
        (CoordinateRing.pointPlace
          ((W.map_nonsingular f.injective x y).mpr h).left)).valuation.comap (map W f) =
      (Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h.left)).valuation := by
  have h' := (W.map_nonsingular f.injective x y).mpr h
  obtain ⟨r, hr, hr1⟩ := (CoordinateRing.pointPlace h'.left).exists_mem_intValuation_eq_exp_neg_one
    (s := {CoordinateRing.XClass (W.map f) (f x), CoordinateRing.YClass (W.map f) (C (f y))})
    (by rw [CoordinateRing.pointPlace_asIdeal, CoordinateRing.XYIdeal])
  obtain ⟨r₀, rfl⟩ : ∃ r₀, CoordinateRing.map W f r₀ = r := by
    rcases hr with rfl | rfl
    · exact ⟨_, CoordinateRing.map_XClass W f x⟩
    · exact ⟨CoordinateRing.YClass W (C y), by rw [CoordinateRing.map_YClass, Polynomial.map_C]⟩
  refine Valuation.eq_of_isEquiv_of_surjective (Valuation.surjective_of_map_eq_exp_neg_one _
    (t := algebraMap W.CoordinateRing W.FunctionField r₀) ?_) (Place.valuation_surjective _)
    (isEquiv_comap_pointPlace_map W f h.left)
  rw [Valuation.comap_apply, map_algebraMap_coordinateRing, Place.valuation_ofPrime_algebraMap, hr1]
theorem comap_valuation_pointEquivDegreeOnePlace_map (P : W.Point) :
    (pointEquivDegreeOnePlace (W.map f) (P.mapAlong f f.injective)).1.valuation.comap (map W f) =
      (pointEquivDegreeOnePlace W P).1.valuation := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, Point.mapAlong_zero, Point.zero_def, Point.zero_def,
      coe_pointEquivDegreeOnePlace_zero, coe_pointEquivDegreeOnePlace_zero]
    exact comap_valuation_infinity_map W f
  · rw [Point.mapAlong_some, coe_pointEquivDegreeOnePlace_some, coe_pointEquivDegreeOnePlace_some]
    exact comap_valuation_ofPrime_pointPlace_map W f h
@[simp]
theorem ord_pointEquivDegreeOnePlace_map (P : W.Point) (z : W.FunctionField) :
    (pointEquivDegreeOnePlace (W.map f) (P.mapAlong f f.injective)).1.ord (map W f z) =
      (pointEquivDegreeOnePlace W P).1.ord z := by
  rw [Place.ord_def, Place.ord_def, ← comap_valuation_pointEquivDegreeOnePlace_map W f P,
    Valuation.comap_apply]
theorem exists_isEquiv_comap_valuation_map (w : Place K (W.map f).FunctionField)
    {z : W.FunctionField} (hz : z ≠ 0) (hwz : w.valuation (map W f z) ≠ 1) :
    ∃ P : Place F W.FunctionField, (w.valuation.comap (map W f)).IsEquiv P.valuation := by
  set u := w.valuation.comap (map W f)
  have := isTrivialOn_comap_valuation_map W f w
  by_cases hx : 1 < u (algebraMap F[X] W.FunctionField X)
  · exact ⟨Place.infinity W, by
      rw [Place.valuation_infinity]
      exact isEquiv_infinityPlace_of_one_lt _ hx⟩
  · have : u.IsNontrivial := ⟨⟨z, (Valuation.ne_zero_iff u).mpr hz, hwz⟩⟩
    obtain ⟨Q, hQu, -⟩ := Valuation.exists_heightOneSpectrum_isEquiv_of_le_one W.CoordinateRing u
      (Valuation.algebraMap_coordinateRing_le_one u (not_lt.mp hx))
    exact ⟨Place.ofPrime F W.FunctionField Q, by rw [Place.valuation_ofPrime]; exact hQu.symm⟩
theorem eq_pointEquivDegreeOnePlace_mapAlong_of_isEquiv (w : Place K (W.map f).FunctionField)
    (P : W.Point)
    (h : (w.valuation.comap (map W f)).IsEquiv (pointEquivDegreeOnePlace W P).1.valuation) :
    w = (pointEquivDegreeOnePlace (W.map f) (P.mapAlong f f.injective)).1 := by
  have := isTrivialOn_comap_valuation_map W f w
  rcases P with _ | ⟨x, y, hP⟩
  ·
    rw [coe_pointEquivDegreeOnePlace_zero, Place.valuation_infinity] at h
    rw [← Point.zero_def, Point.mapAlong_zero, Point.zero_def, coe_pointEquivDegreeOnePlace_zero]
    have hx := h.one_lt_iff_one_lt.mpr (one_lt_infinityPlace_X W)
    rw [Valuation.comap_apply, map_algebraMap_X] at hx
    refine Place.eq_of_isEquiv ?_
    rw [Place.valuation_infinity]
    exact isEquiv_infinityPlace_of_one_lt _ hx
  ·
    rw [coe_pointEquivDegreeOnePlace_some] at h
    rw [Point.mapAlong_some, coe_pointEquivDegreeOnePlace_some]
    have hx := h.le_one_iff_le_one.mpr
      ((Place.exists_eq_ofPrime_iff_valuation_X_le_one _).mp ⟨_, rfl⟩)
    rw [Valuation.comap_apply, map_algebraMap_X] at hx
    have hX := h.lt_one_iff_lt_one.mpr (valuation_pointPlace_genericX_sub_lt_one W hP.left)
    have hY := h.lt_one_iff_lt_one.mpr (valuation_pointPlace_genericY_sub_lt_one W hP.left)
    rw [Valuation.comap_apply, map_sub, map_genericX, map_algebraMap, ← algebraMap_XClass] at hX
    rw [Valuation.comap_apply, map_sub, map_genericY, map_algebraMap, ← algebraMap_YClass] at hY
    obtain ⟨Q, rfl⟩ := (Place.exists_eq_ofPrime_iff_valuation_X_le_one w).mpr hx
    rw [CoordinateRing.eq_pointPlace_of_mem_asIdeal _
      ((Place.valuation_ofPrime_algebraMap_lt_one_iff _ _ _).mp hX)
      ((Place.valuation_ofPrime_algebraMap_lt_one_iff _ _ _).mp hY)]
theorem principal_map_eq_pushforward {g : W.FunctionFieldˣ} {D : WeilDivisor W.Point}
    (hg : Divisor.principal W.isFunctionField g =
      WeilDivisor.pushforward (fun P ↦ (pointEquivDegreeOnePlace W P).1) D) :
    Divisor.principal (W.map f).isFunctionField (Units.map (map W f).toMonoidHom g) =
      WeilDivisor.pushforward
        (fun P ↦ (pointEquivDegreeOnePlace (W.map f) (P.mapAlong f f.injective)).1) D := by
  classical
  have hρ : Function.Injective fun P ↦ (pointEquivDegreeOnePlace W P).1 :=
    Subtype.val_injective.comp (pointEquivDegreeOnePlace W).injective
  have hρ' : Function.Injective
      fun P : W.Point ↦ (pointEquivDegreeOnePlace (W.map f) (P.mapAlong f f.injective)).1 :=
    (Subtype.val_injective.comp (pointEquivDegreeOnePlace (W.map f)).injective).comp
      (Point.mapAlong_injective f f.injective)
  refine WeilDivisor.ext fun w ↦ ?_
  simp only [Divisor.coeff_principal, RingHom.toMonoidHom_eq_coe, Units.coe_map,
    MonoidHom.coe_ofClass]
  by_cases hw : w ∈ Set.range
      fun P : W.Point ↦ (pointEquivDegreeOnePlace (W.map f) (P.mapAlong f f.injective)).1
  ·
    obtain ⟨P, rfl⟩ := hw
    rw [ord_pointEquivDegreeOnePlace_map, ← WeilDivisor.coeff_pullback hρ',
      ← Divisor.coeff_principal W.isFunctionField,
      hg, ← WeilDivisor.coeff_pullback hρ, WeilDivisor.pullback_pushforward,
      WeilDivisor.pullback_pushforward]
  ·
    rw [WeilDivisor.coeff_pushforward, Finset.sum_eq_zero fun P hP ↦
      (hw ⟨P, (Finset.mem_filter.mp hP).2⟩).elim]
    by_contra hne
    have hwg : w.valuation (map W f g) ≠ 1 := fun h1 ↦ hne (by rw [Place.ord_def, h1]; simp)
    obtain ⟨Q, hQ⟩ := exists_isEquiv_comap_valuation_map W f w g.ne_zero hwg
    have hQg : Q ∈ (Divisor.principal W.isFunctionField g).support := by
      rw [Divisor.mem_support_principal_iff]
      intro h0
      refine hwg ((hQ.eq_one_iff_eq_one (x := (g : W.FunctionField))).mpr ?_)
      rw [Place.valuation_eq_exp_neg_ord _ g.ne_zero, h0, neg_zero, WithZero.exp_zero]
    rw [hg, WeilDivisor.pushforward_apply] at hQg
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hQg)
    exact hw ⟨P, (eq_pointEquivDegreeOnePlace_mapAlong_of_isEquiv W f w P hQ).symm⟩
end WeierstrassCurve.Affine.FunctionField
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Map
section
section
open Polynomial
namespace WeierstrassCurve.Affine.FunctionField
variable {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
  (W : WeierstrassCurve.Affine F) [W.IsElliptic] (f : F →+* K)
private theorem map_translation_genericX {x y : F} (h : W.Nonsingular x y) :
    map W f (translation W (Point.equivBaseChangeSelf W (.some x y h)) W.genericX) =
      translation (W.map f)
        (Point.equivBaseChangeSelf (W.map f) ((Point.some x y h).mapAlong f f.injective))
        (W.map f).genericX := by
  rw [Point.mapAlong_some, Point.equivBaseChangeSelf_some, Point.equivBaseChangeSelf_some,
    translation_apply_genericX_some, translation_apply_genericX_some,
    slope_of_X_ne (genericX_ne_algebraMap _ x), slope_of_X_ne (genericX_ne_algebraMap _ _)]
  simp [addX]
private theorem map_translation_genericY {x y : F} (h : W.Nonsingular x y) :
    map W f (translation W (Point.equivBaseChangeSelf W (.some x y h)) W.genericY) =
      translation (W.map f)
        (Point.equivBaseChangeSelf (W.map f) ((Point.some x y h).mapAlong f f.injective))
        (W.map f).genericY := by
  rw [Point.mapAlong_some, Point.equivBaseChangeSelf_some, Point.equivBaseChangeSelf_some,
    translation_apply_genericY_some, translation_apply_genericY_some,
    slope_of_X_ne (genericX_ne_algebraMap _ x), slope_of_X_ne (genericX_ne_algebraMap _ _)]
  simp [addY, negY, negAddY, addX]
theorem map_translation (P : W.Point) (z : W.FunctionField) :
    map W f (translation W (Point.equivBaseChangeSelf W P) z) =
      translation (W.map f) (Point.equivBaseChangeSelf (W.map f) (P.mapAlong f f.injective))
        (map W f z) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Point.zero_def]
  have key :
      (map W f).comp (translation W (Point.equivBaseChangeSelf W (.some x y h))).toRingHom =
        (translation (W.map f) (Point.equivBaseChangeSelf (W.map f)
          ((Point.some x y h).mapAlong f f.injective))).toRingHom.comp (map W f) :=
    ringHom_ext (fun a ↦ by simp) (by simpa using map_translation_genericX W f h)
      (by simpa using map_translation_genericY W f h)
  exact RingHom.congr_fun key z
end WeierstrassCurve.Affine.FunctionField
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.BaseChange
section
section
open TauCeti TauCeti.Isogeny AlgebraicGeometry
namespace WeierstrassCurve
open WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F)
  (f : F →+* K)
variable [W.IsElliptic] [IsSepClosed F] [IsSepClosed K]
omit [DecidableEq K] in
theorem principal_map_eq_weilPairingDivisor {n : ℤ} (hchar : (n : F) ≠ 0)
    {T : W.toAffine.Point} (hT : n • T = 0) {hψ : psiFunctionField W n ≠ 0}
    {hψ' : psiFunctionField (W.map f) n ≠ 0} {g : W.toAffine.FunctionFieldˣ}
    (hg : Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hψ T) :
    Divisor.principal (W.map f).toAffine.isFunctionField
        (Units.map (FunctionField.map W.toAffine f).toMonoidHom g) =
      weilPairingDivisor (W.map f) hψ' (T.mapAlong f f.injective) := by
  classical
  have hcharK : (n : K) ≠ 0 := by rwa [← map_intCast f, map_ne_zero]
  obtain ⟨R₀, hR₀⟩ := W.toAffine.exists_point_zsmul_eq_of_zsmul_eq_zero hchar hT
  rw [weilPairingDivisor_eq_sum W hchar hR₀] at hg
  rw [weilPairingDivisor_eq_sum (W.map f) hcharK
    (R₀ := R₀.mapAlong f f.injective) (by rw [← Point.mapAlong_zsmul, hR₀])]
  set s₀ := (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W hchar) 0).toFinset
  have hpush : ∑ S ∈ s₀, (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine (R₀ + S)).1 -
      WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine S).1) =
      WeilDivisor.pushforward (fun P ↦ (pointEquivDegreeOnePlace W.toAffine P).1)
        (∑ S ∈ s₀, (WeilDivisor.ofPoint (R₀ + S) - WeilDivisor.ofPoint S)) := by
    simp [map_sum]
  rw [hpush] at hg
  rw [FunctionField.principal_map_eq_pushforward W.toAffine f hg]
  simp only [map_sum, map_sub, WeilDivisor.pushforward_ofPoint, Point.mapAlong_add]
  refine Finset.sum_nbij (fun S ↦ S.mapAlong f f.injective) (fun S hS ↦ ?_)
    (Point.mapAlong_injective f f.injective).injOn (fun S' hS' ↦ ?_) fun _ _ ↦ rfl
  · simp only [s₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hS ⊢
    rw [← Point.mapAlong_zsmul, hS, Point.mapAlong_zero]
  · simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at hS'
    obtain ⟨S, hS⟩ := (W.torsionMapAlong_bijective f hchar).2
      ⟨S', (Submodule.mem_torsionBy_iff _ _).mpr hS'⟩
    refine ⟨S, ?_, by simpa using congrArg Subtype.val hS⟩
    simp [s₀]
@[simp]
theorem weilPairing_torsionMapAlong (N : ℕ) [NeZero N] (hN : (N : F) ≠ 0)
    (S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    weilPairing (W.map f) N (by rwa [← map_natCast f, map_ne_zero])
        (W.torsionMapAlong f N S) (W.torsionMapAlong f N T) =
      Additive.ofMul (restrictRootsOfUnity f N (weilPairing W N hN S T).toMul) := by
  have hchar : ((N : ℤ) : F) ≠ 0 := by rwa [Int.cast_natCast]
  have hT := (Submodule.mem_torsionBy_iff _ _).mp T.2
  obtain ⟨g, hg⟩ := exists_principal_eq_weilPairingDivisor W hchar hT
  have hg' : Divisor.principal (W.map f).toAffine.isFunctionField
      (Units.map (FunctionField.map W.toAffine f).toMonoidHom g) =
      weilPairingDivisor (W.map f) (psiFunctionField_ne_zero (W.map f)
        (by rwa [← map_intCast f, map_ne_zero])) (W.torsionMapAlong f N T) := by
    rw [coe_torsionMapAlong_apply]
    exact principal_map_eq_weilPairingDivisor W f hchar hT hg
  refine Additive.toMul.injective <| Subtype.val_injective <| Units.val_injective <|
    (algebraMap K (W.map f).toAffine.FunctionField).injective ?_
  rw [algebraMap_weilPairing (W.map f) N _ hg', toMul_ofMul, restrictRootsOfUnity_coe_apply,
    ← FunctionField.map_algebraMap, algebraMap_weilPairing W N hN hg, map_div₀,
    FunctionField.map_translation]
  simp
theorem weilPairing_torsionByCongr_cast {V₁ V₂ : WeierstrassCurve F} [V₁.IsElliptic]
    [V₂.IsElliptic] (h : V₁ = V₂) (N : ℕ) [NeZero N] (hN : (N : F) ≠ 0)
    (P Q : Submodule.torsionBy ℤ V₁.toAffine.Point (N : ℤ)) :
    weilPairing V₂ N hN
        (AddEquiv.torsionByCongr
          (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) h) N P)
        (AddEquiv.torsionByCongr
          (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) h) N Q) =
      weilPairing V₁ N hN P Q := by
  subst h
  have hc (R : Submodule.torsionBy ℤ V₁.toAffine.Point (N : ℤ)) :
      AddEquiv.torsionByCongr
        (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) rfl) N R = R :=
    Subtype.ext (by simp)
  rw [hc, hc]
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.WeilPairing
section
section
namespace TauCeti.Isogeny
open AlgebraicGeometry WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F]
  {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
section Separable
variable (φ : Isogeny W₁ W₂) [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField]
theorem exists_principal_eq_divisorPullback_sub (T : W₂.Point) :
    letI := φ.fieldPullback.toRingHom.toAlgebra
    ∃ h : W₁.FunctionFieldˣ, Divisor.principal W₁.isFunctionField h =
      φ.divisorPullback (fun _ ↦ rfl) (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W₂ T).1 -
          WeilDivisor.ofPoint (Place.infinity W₂)) -
        (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W₁ ((Hom.ofIsogeny φ.dual).pointMap T)).1 -
          WeilDivisor.ofPoint (Place.infinity W₁)) := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  obtain ⟨P₀, hP₀⟩ := φ.toPointHom_surjective T
  rw [← coe_pointEquivDegreeOnePlace_zero, ← coe_pointEquivDegreeOnePlace_zero,
    ← Point.zero_def, ← Point.zero_def, φ.divisorPullback_ofPoint_sub_eq_sum hP₀]
  set s₀ := (φ.finite_setOf_toPointHom_eq 0).toFinset with hs₀
  let D : (Divisor.degree (k := F) (F := W₁.FunctionField)).ker :=
    ∑ K ∈ s₀, ⟨_, W₁.ofPoint_sub_ofPoint_mem_ker_degree (P₀ + K) K⟩ -
      ⟨_, W₁.ofPoint_sub_ofPoint_mem_ker_degree ((Hom.ofIsogeny φ.dual).pointMap T) 0⟩
  have hσ : W₁.divisorSum D = 0 := by
    simp only [D, map_sub, map_sum, divisorSum_ofPoint_sub_ofPoint, add_sub_cancel_right,
      Finset.sum_const, sub_zero]
    rw [hs₀, ← Set.ncard_eq_toFinset_card _ (φ.finite_setOf_toPointHom_eq 0),
      φ.ncard_fiber_toPointHom_eq_degree, ← hP₀,
      ← Hom.pointMap_ofIsogeny_eq_toPointHom, pointMap_dual_pointMap, sub_self]
  obtain ⟨z, hz⟩ := W₁.divisorSum_eq_zero_iff.mp hσ
  exact ⟨z, hz.trans (by simp [D])⟩
section Pairing
variable (N : ℕ)
omit [DecidableEq F] [IsSepClosed F]
  [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] in
private theorem divisorPullback_divisorPullback_mulByIntIsogeny {hψ₁ : psiFunctionField W₁ N ≠ 0}
    {hψ₂ : psiFunctionField W₂ N ≠ 0} (hN : (N : F) ≠ 0) (D : Divisor F W₂.FunctionField) :
    letI := φ.fieldPullback.toRingHom.toAlgebra
    letI := (mulByIntIsogeny W₂ hψ₂).fieldPullback.toRingHom.toAlgebra
    letI := (mulByIntIsogeny W₁ hψ₁).fieldPullback.toRingHom.toAlgebra
    φ.divisorPullback (fun _ ↦ rfl) ((mulByIntIsogeny W₂ hψ₂).divisorPullback (fun _ ↦ rfl) D) =
      (mulByIntIsogeny W₁ hψ₁).divisorPullback (fun _ ↦ rfl)
        (φ.divisorPullback (fun _ ↦ rfl) D) := by
  have hcomm : φ.comp (mulByIntIsogeny W₁ hψ₁) = (mulByIntIsogeny W₂ hψ₂).comp φ :=
    φ.comp_mulByIntIsogenyOfNeZero (n := N) fun h ↦ hN (by
      rw [Int.natCast_eq_zero.mp h, Nat.cast_zero])
  rw [@divisorPullback_comp _ _ _ _ φ φ.fieldPullback.toRingHom.toAlgebra (fun _ ↦ rfl) _
      (mulByIntIsogeny W₂ hψ₂) (mulByIntIsogeny W₂ hψ₂).fieldPullback.toRingHom.toAlgebra
      ((mulByIntIsogeny W₂ hψ₂).comp φ).fieldPullback.toRingHom.toAlgebra (fun _ ↦ rfl)
      (fun _ ↦ rfl) D,
    @divisorPullback_comp _ _ _ _ (mulByIntIsogeny W₁ hψ₁)
      (mulByIntIsogeny W₁ hψ₁).fieldPullback.toRingHom.toAlgebra (fun _ ↦ rfl) _ φ
      φ.fieldPullback.toRingHom.toAlgebra
      (φ.comp (mulByIntIsogeny W₁ hψ₁)).fieldPullback.toRingHom.toAlgebra (fun _ ↦ rfl)
      (fun _ ↦ rfl) D]
  rw [hcomm]
variable [NeZero N] (hN : (N : F) ≠ 0)
private theorem weilPairing_eq_weilPairing_dual_of_isSeparable
    {S : Submodule.torsionBy ℤ W₁.Point (N : ℤ)} {T : Submodule.torsionBy ℤ W₂.Point (N : ℤ)}
    {S' : Submodule.torsionBy ℤ W₂.Point (N : ℤ)} {T' : Submodule.torsionBy ℤ W₁.Point (N : ℤ)}
    (hS : (Hom.ofIsogeny φ).pointMap S = S') (hT : (Hom.ofIsogeny φ.dual).pointMap T = T') :
    weilPairing W₂ N hN S' T = weilPairing W₁ N hN S T' := by
  have hchar : ((N : ℤ) : F) ≠ 0 := by rwa [Int.cast_natCast]
  have hψ₁ := psiFunctionField_ne_zero W₁ hchar
  have hψ₂ := psiFunctionField_ne_zero W₂ hchar
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  let _ := (mulByIntIsogeny W₁ hψ₁).fieldPullback.toRingHom.toAlgebra
  let _ := (mulByIntIsogeny W₂ hψ₂).fieldPullback.toRingHom.toAlgebra
  obtain ⟨g, hg⟩ := exists_principal_eq_weilPairingDivisor W₂ hchar
    ((Submodule.mem_torsionBy_iff _ _).mp T.2)
  obtain ⟨h, hh⟩ := φ.exists_principal_eq_divisorPullback_sub T
  rw [hT] at hh
  let g' : W₁.FunctionFieldˣ := Units.map (φ.fieldPullback : W₂.FunctionField →* _) g *
    (Units.map ((mulByIntIsogeny W₁ hψ₁).fieldPullback : W₁.FunctionField →* _) h)⁻¹
  have hg' : Divisor.principal W₁.isFunctionField g' = weilPairingDivisor W₁ hψ₁ T' := by
    have hφg : Divisor.principal W₁.isFunctionField
        (Units.map (φ.fieldPullback : W₂.FunctionField →* _) g) =
          φ.divisorPullback (fun _ ↦ rfl) (Divisor.principal W₂.isFunctionField g) :=
      (divisorPullback_principal φ (fun _ ↦ rfl) g).symm
    have hNh : Divisor.principal W₁.isFunctionField
        (Units.map ((mulByIntIsogeny W₁ hψ₁).fieldPullback : W₁.FunctionField →* _) h) =
          (mulByIntIsogeny W₁ hψ₁).divisorPullback (fun _ ↦ rfl)
            (Divisor.principal W₁.isFunctionField h) :=
      (divisorPullback_principal (mulByIntIsogeny W₁ hψ₁) (fun _ ↦ rfl) h).symm
    rw [Divisor.principal_mul, Divisor.principal_inv, hφg, hNh, hg, hh, weilPairingDivisor_def,
      weilPairingDivisor_def]
    simp only [map_sub, divisorPullback_divisorPullback_mulByIntIsogeny φ N (hψ₁ := hψ₁)
      (hψ₂ := hψ₂) hN]
    abel
  have hfix : translation W₁ (Point.equivBaseChangeSelf W₁ S)
      ((mulByIntIsogeny W₁ hψ₁).fieldPullback h) = (mulByIntIsogeny W₁ hψ₁).fieldPullback h :=
    mem_ker_iff.mp ((mem_ker_mulByIntIsogeny_iff W₁ hψ₁).mpr (by
      rw [← map_zsmul, (Submodule.mem_torsionBy_iff _ _).mp S.2, map_zero]))
      _ (AlgHom.mem_fieldRange.mpr ⟨h, rfl⟩)
  have hφS : φ.toPointHom S = S' := by rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, hS]
  have hmove := φ.translation_fieldPullback S g
  rw [hφS] at hmove
  refine Additive.toMul.injective (Subtype.ext (Units.ext ((algebraMap F W₁.FunctionField).injective
    ?_)))
  rw [algebraMap_weilPairing W₁ N hN hg', ← φ.fieldPullback.commutes,
    algebraMap_weilPairing W₂ N hN hg, map_div₀, ← hmove]
  simp only [g', Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_ofClass,
    map_mul, map_inv₀, hfix]
  field_simp
end Pairing
end Separable
section General
variable (N : ℕ) [NeZero N] (hN : (N : F) ≠ 0)
private def IsWeilAdjoint {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁ W₂) : Prop :=
  ∀ ⦃S : Submodule.torsionBy ℤ W₁.Point (N : ℤ)⦄ ⦃T : Submodule.torsionBy ℤ W₂.Point (N : ℤ)⦄
    ⦃S' : Submodule.torsionBy ℤ W₂.Point (N : ℤ)⦄ ⦃T' : Submodule.torsionBy ℤ W₁.Point (N : ℤ)⦄,
    (Hom.ofIsogeny φ).pointMap S = S' → (Hom.ofIsogeny φ.dual).pointMap T = T' →
      weilPairing W₂ N hN S' T = weilPairing W₁ N hN S T'
private theorem isWeilAdjoint_iterateRelativeFrobeniusIsogeny (p : ℕ) [ExpChar F p]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (r : ℕ) :
    IsWeilAdjoint N hN (iterateRelativeFrobeniusIsogeny p W r) := by
  intro S T S' T' hS hT
  have hchar : ((N : ℤ) : F) ≠ 0 := by rwa [Int.cast_natCast]
  obtain ⟨T₀, rfl⟩ :=
    (WeierstrassCurve.torsionMapAlong_bijective W (iterateFrobenius F p r) hchar).2 T
  have hmap (P : Submodule.torsionBy ℤ W.Point (N : ℤ)) :
      ((WeierstrassCurve.torsionMapAlong W (iterateFrobenius F p r) N P : _) : _) =
        (Hom.ofIsogeny (iterateRelativeFrobeniusIsogeny p W r)).pointMap P := by
    rw [WeierstrassCurve.coe_torsionMapAlong_apply, pointMap_iterateRelativeFrobeniusIsogeny]
  obtain rfl : S' = WeierstrassCurve.torsionMapAlong W (iterateFrobenius F p r) N S :=
    Subtype.ext (by rw [hmap, hS])
  obtain rfl : T' = (p ^ r) • T₀ := Subtype.ext (by
    rw [← hT, hmap, pointMap_dual_pointMap, degree_iterateRelativeFrobeniusIsogeny,
      Submodule.coe_smul_of_tower])
  rw [WeierstrassCurve.weilPairing_torsionMapAlong W _ N hN, map_nsmul]
  refine Additive.toMul.injective (Subtype.ext ?_)
  exact (TauCeti.map_iterateFrobenius_unit_eq_pow F p r _).trans (by simp)
private theorem IsWeilAdjoint.comp {W₁ W₂ W₃ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
    [W₂.IsElliptic] [W₃.IsElliptic] {φ : Isogeny W₁ W₂} {ψ : Isogeny W₂ W₃}
    (hφ : IsWeilAdjoint N hN φ) (hψ : IsWeilAdjoint N hN ψ) :
    IsWeilAdjoint N hN (ψ.comp φ) := by
  intro S T S' T' hS hT
  rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap] at hS
  rw [← dual_comp_dual, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap] at hT
  refine (hψ (S := torsionByMap _ (Hom.ofIsogeny φ).pointMapHom.toIntLinearMap S)
    (T' := torsionByMap _ (Hom.ofIsogeny ψ.dual).pointMapHom.toIntLinearMap T) ?_ ?_).trans
      (hφ ?_ ?_)
  · simpa using hS
  · simp
  · simp
  · simpa using hT
theorem weilPairing_eq_weilPairing_dual (φ : Isogeny W₁ W₂)
    {S : Submodule.torsionBy ℤ W₁.Point (N : ℤ)} {T : Submodule.torsionBy ℤ W₂.Point (N : ℤ)}
    {S' : Submodule.torsionBy ℤ W₂.Point (N : ℤ)} {T' : Submodule.torsionBy ℤ W₁.Point (N : ℤ)}
    (hS : (Hom.ofIsogeny φ).pointMap S = S') (hT : (Hom.ofIsogeny φ.dual).pointMap T = T') :
    weilPairing W₂ N hN S' T = weilPairing W₁ N hN S T' := by
  obtain ⟨p, _⟩ : ∃ p, ExpChar F p := ⟨_, ringExpChar.expChar F⟩
  obtain ⟨r, φₛ, _, rfl⟩ := exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq p φ
  exact (isWeilAdjoint_iterateRelativeFrobeniusIsogeny N hN p W₁ r).comp N hN
    (fun _ _ _ _ ↦ φₛ.weilPairing_eq_weilPairing_dual_of_isSeparable N hN) hS hT
theorem weilPairing_eq_degree_nsmul_weilPairing (φ : Isogeny W₁ W₂)
    {S T : Submodule.torsionBy ℤ W₁.Point (N : ℤ)}
    {S' T' : Submodule.torsionBy ℤ W₂.Point (N : ℤ)} (hS : (Hom.ofIsogeny φ).pointMap S = S')
    (hT : (Hom.ofIsogeny φ).pointMap T = T') :
    weilPairing W₂ N hN S' T' = φ.degree • weilPairing W₁ N hN S T := by
  rw [φ.weilPairing_eq_weilPairing_dual N hN hS (T' := φ.degree • T)
    (by rw [← hT, pointMap_dual_pointMap, Submodule.coe_smul_of_tower]), map_nsmul]
end General
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.BaseChange
section
section
namespace TauCeti.Isogeny.Hom
variable {F K : Type*} [Field F] [Field K] {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
  [W₂.IsElliptic]
@[simp]
theorem dual_map (f : Hom W₁ W₂) (σ : F →+* K) : f.dual.map σ = (f.map σ).dual := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩ <;> simp
end TauCeti.Isogeny.Hom
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Add
section
private theorem transportAddAt876 {M N H : Type*} [Add M] [Add N] [FunLike H M N] [AddHomClass H M N]
    (f : H) (a b : M) : f (a+b) = f a + f b := map_add f a b
private theorem transportSubAt876 {M N H : Type*} [FunLike H M N] [AddGroup M] [SubtractionMonoid N]
    [AddMonoidHomClass H M N] (f : H) (a b : M) : f (a-b) = f a - f b := map_sub f a b
private theorem transportNegAt876 {M N H : Type*} [FunLike H M N] [AddGroup M] [SubtractionMonoid N]
    [AddMonoidHomClass H M N] (f : H) (a : M) : f (-a) = -f a := map_neg f a
private theorem transportNsmulAt876 {M N H : Type*} [FunLike H M N] [AddMonoid M] [AddMonoid N]
    [AddMonoidHomClass H M N] (f : H) (n : ℕ) (a : M) : f (n • a) = n • f a := map_nsmul f n a
private theorem transportZsmulAt876 {M N H : Type*} [FunLike H M N] [AddGroup M] [SubtractionMonoid N]
    [AddMonoidHomClass H M N] (f : H) (n : ℤ) (a : M) : f (n • a) = n • f a := map_zsmul f n a
section
namespace TauCeti.Isogeny.Hom
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
section IsSepClosed
variable [IsSepClosed F]
private theorem weilPairing_eq_weilPairing_dual [DecidableEq F] (f : Hom W₁ W₂) (N : ℕ) [NeZero N]
    (hN : (N : F) ≠ 0) {S : Submodule.torsionBy ℤ W₁.Point (N : ℤ)}
    {T : Submodule.torsionBy ℤ W₂.Point (N : ℤ)} {S' : Submodule.torsionBy ℤ W₂.Point (N : ℤ)}
    {T' : Submodule.torsionBy ℤ W₁.Point (N : ℤ)} (hS : f.pointMap S = S')
    (hT : f.dual.pointMap T = T') :
    weilPairing W₂ N hN S' T = weilPairing W₁ N hN S T' := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · obtain rfl : S' = 0 := Subtype.ext (by rw [← hS, zero_pointMap, ZeroMemClass.coe_zero])
    obtain rfl : T' = 0 := Subtype.ext (by rw [← hT, dual_zero, zero_pointMap,
      ZeroMemClass.coe_zero])
    simp
  · rw [dual_ofIsogeny] at hT
    exact φ.weilPairing_eq_weilPairing_dual N hN hS hT
private theorem dual_add_of_isSepClosed (f g : Hom W₁ W₂) : (f + g).dual = f.dual + g.dual := by
  classical
  refine ext_pointMap_of_prime_zsmul_eq_zero fun N hp hN T hT ↦ ?_
  have : NeZero N := ⟨hp.ne_zero⟩
  let T' : Submodule.torsionBy ℤ W₂.Point (N : ℤ) := ⟨T, (Submodule.mem_torsionBy_iff _ _).mpr hT⟩
  let d (h : Hom W₁ W₂) := torsionByMap (N : ℤ) h.dual.pointMapHom.toIntLinearMap T'
  suffices h : d (f + g) = d f + d g by simpa [d, T'] using congrArg Subtype.val h
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_weilPairing_eq_zero W₁ N hN fun S ↦ ?_
  let i (h : Hom W₁ W₂) := torsionByMap (N : ℤ) h.pointMapHom.toIntLinearMap S
  have e (h : Hom W₁ W₂) {S' : Submodule.torsionBy ℤ W₂.Point (N : ℤ)}
      (hS' : h.pointMap S = S') : weilPairing W₁ N hN S (d h) = weilPairing W₂ N hN S' T' :=
    (h.weilPairing_eq_weilPairing_dual N hN hS' (by simp [d, T'])).symm
  rw [transportSubAt876, transportAddAt876, e (f + g) (S' := i f + i g) (by simp [i]),
    e f (S' := i f) (by simp [i]), e g (S' := i g) (by simp [i]), transportAddAt876,
    AddMonoidHom.add_apply, sub_self]
end IsSepClosed
@[simp]
theorem dual_add (f g : Hom W₁ W₂) : (f + g).dual = f.dual + g.dual := by
  classical
  refine map_injective (algebraMap F (SeparableClosure F)) ?_
  simp only [dual_map, map_add]
  exact dual_add_of_isSepClosed _ _
variable (W₁ W₂) in
noncomputable def dualAddEquiv : Hom W₁ W₂ ≃+ Hom W₂ W₁ where
  toFun := dual
  invFun := dual
  left_inv := dual_dual
  right_inv := dual_dual
  map_add' := dual_add
@[simp]
theorem dualAddEquiv_apply (f : Hom W₁ W₂) : dualAddEquiv W₁ W₂ f = f.dual :=
  (rfl)
@[simp]
theorem dualAddEquiv_symm : (dualAddEquiv W₁ W₂).symm = dualAddEquiv W₂ W₁ :=
  (rfl)
@[simp]
theorem dual_neg (f : Hom W₁ W₂) : (-f).dual = -f.dual :=
  transportNegAt876 (dualAddEquiv W₁ W₂) f
@[simp]
theorem dual_sub (f g : Hom W₁ W₂) : (f - g).dual = f.dual - g.dual :=
  transportSubAt876 (dualAddEquiv W₁ W₂) f g
@[simp]
theorem dual_nsmul (n : ℕ) (f : Hom W₁ W₂) : (n • f).dual = n • f.dual :=
  transportNsmulAt876 (dualAddEquiv W₁ W₂) n f
@[simp]
theorem dual_zsmul (n : ℤ) (f : Hom W₁ W₂) : (n • f).dual = n • f.dual :=
  transportZsmulAt876 (dualAddEquiv W₁ W₂) n f
end TauCeti.Isogeny.Hom
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Degree
section
section
namespace TauCeti.Isogeny.Hom
open WeierstrassCurve.Affine
variable {F : Type*} [Field F]
  {W₁ W₂ : WeierstrassCurve.Affine F} [W₂.IsElliptic]
@[simp]
theorem polar_degree_zero_left (f : Hom W₁ W₂) :
    QuadraticMap.polar (fun g : Hom W₁ W₂ ↦ (g.degree : ℤ)) 0 f = 0 := by
  rw [QuadraticMap.polar, zero_add, degree_zero]
  omega
@[simp]
theorem polar_degree_zero_right (f : Hom W₁ W₂) :
    QuadraticMap.polar (fun g : Hom W₁ W₂ ↦ (g.degree : ℤ)) f 0 = 0 := by
  rw [QuadraticMap.polar_comm, polar_degree_zero_left]
@[simp]
theorem polar_degree_self (f : Hom W₁ W₂) :
    QuadraticMap.polar (fun g : Hom W₁ W₂ ↦ (g.degree : ℤ)) f f = 2 * f.degree := by
  rw [QuadraticMap.polar, ← two_nsmul f, degree_nsmul]
  push_cast
  ring
end TauCeti.Isogeny.Hom
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
section
private theorem transportMulAt878 {M N H : Type*} [Mul M] [Mul N] [FunLike H M N] [MulHomClass H M N]
    (f : H) (a b : M) : f (a*b) = f a * f b := map_mul f a b
private theorem transportOneAt878 {M N H : Type*} [One M] [One N] [FunLike H M N] [OneHomClass H M N]
    (f : H) : f 1 = 1 := map_one f
private theorem transportSubAt878 {M N H : Type*} [FunLike H M N] [AddGroup M] [SubtractionMonoid N]
    [AddMonoidHomClass H M N] (f : H) (a b : M) : f (a-b) = f a - f b := map_sub f a b
private theorem transportZsmulAt878 {M N H : Type*} [FunLike H M N] [AddGroup M] [SubtractionMonoid N]
    [AddMonoidHomClass H M N] (f : H) (n : ℤ) (a : M) : f (n • a) = n • f a := map_zsmul f n a
private theorem transportIntCastAt878 {M N H : Type*} [NonAssocRing M] [NonAssocRing N] [FunLike H M N]
    [RingHomClass H M N] (f : H) (n : ℤ) : f (n : M) = (n : N) := map_intCast f n
private theorem transportPowAt878 {M N H : Type*} [FunLike H M N] [Monoid M] [Monoid N]
    [MonoidHomClass H M N] (f : H) (a : M) (n : ℕ) : f (a ^ n) = f a ^ n := map_pow f a n
section
namespace TauCeti.Isogeny.Hom
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
theorem dual_comp_add_dual_comp (f g : Hom W₁ W₂) :
    f.dual.comp g + g.dual.comp f =
      QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g • id W₁ := by
  have h := (f + g).dual_comp_self
  rw [dual_add, add_comp, comp_add, comp_add, dual_comp_self, dual_comp_self] at h
  rw [QuadraticMap.polar, sub_smul, sub_smul, natCast_zsmul, natCast_zsmul, natCast_zsmul, ← h]
  abel
theorem polar_degree_add_left (f f' g : Hom W₁ W₂) :
    QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) (f + f') g =
      QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g +
        QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f' g := by
  refine zsmul_id_injective (W₁ := W₁) ?_
  simp only [add_smul, ← dual_comp_add_dual_comp, dual_add, add_comp, comp_add]
  abel
theorem polar_degree_add_right (f g g' : Hom W₁ W₂) :
    QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f (g + g') =
      QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g +
        QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g' := by
  simp only [QuadraticMap.polar_comm _ f, polar_degree_add_left]
variable (W₁ W₂) in
noncomputable def degreeForm : QuadraticMap ℤ (Hom W₁ W₂) ℤ :=
  QuadraticMap.ofPolar (fun f ↦ (f.degree : ℤ))
    (fun n f ↦ by simp [sq])
    polar_degree_add_left
    (fun n f g ↦ by
      refine zsmul_id_injective (W₁ := W₁) ?_
      simp only [← dual_comp_add_dual_comp, smul_eq_mul, mul_smul, dual_zsmul, zsmul_comp,
        comp_zsmul, smul_add])
@[simp]
theorem degreeForm_apply (f : Hom W₁ W₂) : degreeForm W₁ W₂ f = f.degree :=
  (rfl)
theorem degreeForm_posDef : (degreeForm W₁ W₂).PosDef := fun f hf ↦ by
  simpa [Nat.pos_iff_ne_zero] using hf
section Endomorphism
variable {W : WeierstrassCurve.Affine F} [W.IsElliptic]
theorem dual_eq_polar_smul_one_sub (f : Hom W W) :
    f.dual = QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 • 1 - f := by
  have h := dual_comp_add_dual_comp f (id W)
  rw [comp_id, dual_id, id_comp, ← one_def] at h
  rw [← h, add_sub_cancel_right]
theorem mul_self_eq_polar_smul_sub_degree (f : Hom W W) :
    f * f = QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 • f - (f.degree : ℤ) • 1 := by
  have h := f.dual_comp_self
  rw [dual_eq_polar_smul_one_sub, ← mul_def, ← one_def, ← natCast_zsmul, sub_mul, smul_mul_assoc,
    one_mul] at h
  rw [← h, sub_sub_cancel]
theorem mem_range_of_zsmul_mem_range {R : Type*} [CommRing R] [IsIntegrallyClosed R]
    {ι : R →+* Hom W W} (hι : Function.Injective ι) {f : Hom W W} {N : ℤ} (hN : N ≠ 0)
    (hf : N • f ∈ Set.range ι) : f ∈ Set.range ι := by
  obtain ⟨z, hz⟩ := hf
  have := hι.isDomain ι
  set t := QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1
  set d : ℤ := (f.degree : ℤ)
  have hz2 : z * z = (N * t : ℤ) • z - (N ^ 2 * d : ℤ) • 1 := by
    refine hι ?_
    rw [transportMulAt878, transportSubAt878, transportZsmulAt878, transportZsmulAt878, transportOneAt878, hz,
      smul_mul_smul_comm, mul_self_eq_polar_smul_sub_degree]
    module
  have hNR : (N : R) ≠ 0 := fun h ↦ hN <| by
    simpa using congrArg ι h
  have hNK : (N : FractionRing R) ≠ 0 := by
    rw [← transportIntCastAt878 (algebraMap R (FractionRing R))]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 hNR
  have hint : IsIntegral R (algebraMap R (FractionRing R) z / N) := by
    refine ⟨.X ^ 2 - .C (t : R) * .X + .C (d : R), by monicity!, ?_⟩
    have hzK := congrArg (algebraMap R (FractionRing R)) hz2
    simp only [transportMulAt878, transportSubAt878, zsmul_eq_mul, mul_one, transportIntCastAt878,
      transportPowAt878, Int.cast_mul, Int.cast_pow] at hzK
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simp only [transportIntCastAt878]
    field_simp
    linear_combination hzK
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hzy : z = N * y := IsFractionRing.injective R (FractionRing R) <| by
    rw [transportMulAt878, hy, transportIntCastAt878, mul_div_cancel₀ _ hNK]
  refine ⟨y, smul_right_injective _ hN (?_ : N • ι y = N • f)⟩
  rw [← hz, hzy, transportMulAt878, transportIntCastAt878, ← zsmul_eq_mul]
theorem dual_two_nsmul_sub_polar_smul_one (f : Hom W W) :
    (2 • f - QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 • 1).dual =
      -(2 • f - QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 • 1) := by
  rw [dual_sub, dual_nsmul, dual_zsmul, dual_eq_polar_smul_one_sub, one_def, dual_id]
  abel
theorem mul_self_eq_neg_degree_of_dual_eq_neg {x : Hom W W} (hx : x.dual = -x) :
    x * x = -((x.degree : ℤ) • 1) := by
  have h := x.comp_dual_self
  rw [hx, comp_neg, ← mul_def, ← one_def, ← natCast_zsmul] at h
  rw [← h, neg_neg]
end Endomorphism
end TauCeti.Isogeny.Hom
end
end

-- TauCeti.Compat.E_Basic
section
section
namespace TauCeti.CompatE
theorem expChar_prime_iff (R : Type*) [AddMonoidWithOne R] {p : ℕ} (hp : p.Prime) :
    ExpChar R p ↔ CharP R p := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | zero => exact absurd hp Nat.not_prime_one
    | prime hp' => assumption
  · have := h
    exact ExpChar.prime hp
theorem addSubgroup_card_ker_mul_card_range {G G' : Type*} [AddGroup G] [AddGroup G']
    (f : G →+ G') : Nat.card f.ker * Nat.card f.range = Nat.card G := by
  rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]
end TauCeti.CompatE
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.VariableChange
section
section
namespace WeierstrassCurve.Affine
section CommRing
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (C : VariableChange R)
private lemma u_mul_variableChange_a₁ : (C.u : R) * (C • W).a₁ = W.a₁ + 2 * C.s := by
  simp only [variableChange_a₁, Units.mul_inv_cancel_left]
private lemma u_pow_mul_variableChange_a₂ :
    (C.u : R) ^ 2 * (C • W).a₂ = W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 := by
  simp only [variableChange_a₂, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]
private lemma u_pow_mul_variableChange_a₃ :
    (C.u : R) ^ 3 * (C • W).a₃ = W.a₃ + C.r * W.a₁ + 2 * C.t := by
  simp only [variableChange_a₃, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]
private lemma u_pow_mul_variableChange_a₄ :
    (C.u : R) ^ 4 * (C • W).a₄ = W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂
      - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t := by
  simp only [variableChange_a₄, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]
private lemma u_pow_mul_variableChange_a₆ :
    (C.u : R) ^ 6 * (C • W).a₆ = W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3
      - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁ := by
  simp only [variableChange_a₆, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]
lemma variableChange_negY (x y : R) :
    W.toAffine.negY ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      = (C.u : R) ^ 3 * (C • W).toAffine.negY x y + (C.u : R) ^ 2 * C.s * x + C.t := by
  simp only [negY]
  linear_combination (C.u : R) ^ 2 * x * u_mul_variableChange_a₁ W C
    + u_pow_mul_variableChange_a₃ W C
lemma variableChange_addX (x₁ x₂ ℓ : R) :
    W.toAffine.addX ((C.u : R) ^ 2 * x₁ + C.r) ((C.u : R) ^ 2 * x₂ + C.r) ((C.u : R) * ℓ + C.s)
      = (C.u : R) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp only [addX]
  linear_combination (-(C.u : R) * ℓ) * u_mul_variableChange_a₁ W C
    + u_pow_mul_variableChange_a₂ W C
lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : R) :
    W.toAffine.negAddY ((C.u : R) ^ 2 * x₁ + C.r) ((C.u : R) ^ 2 * x₂ + C.r)
        ((C.u : R) ^ 3 * y₁ + (C.u : R) ^ 2 * C.s * x₁ + C.t) ((C.u : R) * ℓ + C.s)
      = (C.u : R) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : R) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [negAddY, variableChange_addX]
  ring
lemma variableChange_addY (x₁ x₂ y₁ ℓ : R) :
    W.toAffine.addY ((C.u : R) ^ 2 * x₁ + C.r) ((C.u : R) ^ 2 * x₂ + C.r)
        ((C.u : R) ^ 3 * y₁ + (C.u : R) ^ 2 * C.s * x₁ + C.t) ((C.u : R) * ℓ + C.s)
      = (C.u : R) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : R) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]
@[simp] lemma variableChange_equation (x y : R) :
    W.toAffine.Equation ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  rw [equation_iff', equation_iff']
  refine Iff.trans ?_ (C.u.isUnit.pow 6).mul_right_eq_zero
  constructor
  · intro h
    linear_combination h + (C.u : R) ^ 5 * x * y * u_mul_variableChange_a₁ W C
      - (C.u : R) ^ 4 * x ^ 2 * u_pow_mul_variableChange_a₂ W C
      + (C.u : R) ^ 3 * y * u_pow_mul_variableChange_a₃ W C
      - (C.u : R) ^ 2 * x * u_pow_mul_variableChange_a₄ W C - u_pow_mul_variableChange_a₆ W C
  · intro h
    linear_combination h - (C.u : R) ^ 5 * x * y * u_mul_variableChange_a₁ W C
      + (C.u : R) ^ 4 * x ^ 2 * u_pow_mul_variableChange_a₂ W C
      - (C.u : R) ^ 3 * y * u_pow_mul_variableChange_a₃ W C
      + (C.u : R) ^ 2 * x * u_pow_mul_variableChange_a₄ W C + u_pow_mul_variableChange_a₆ W C
@[simp] lemma baseChange_variableChange_equation {A : Type*} [CommRing A] [Algebra R A] (x y : A) :
    (W.baseChange A).toAffine.Equation (algebraMap R A C.u ^ 2 * x + algebraMap R A C.r)
        (algebraMap R A C.u ^ 3 * y + algebraMap R A C.u ^ 2 * algebraMap R A C.s * x
          + algebraMap R A C.t)
      ↔ ((C • W).baseChange A).toAffine.Equation x y := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, ← map_variableChange,
    ← variableChange_equation]
  simp only [VariableChange.map_u, Units.coe_map, MonoidHom.coe_ofClass, VariableChange.map_r,
    VariableChange.map_s, VariableChange.map_t]
lemma variableChange_evalEval_polynomialY (x y : R) :
    W.toAffine.polynomialY.evalEval ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      = (C.u : R) ^ 3 * (C • W).toAffine.polynomialY.evalEval x y := by
  simp only [evalEval_polynomialY]
  linear_combination (-(C.u : R) ^ 2 * x) * u_mul_variableChange_a₁ W C
    - u_pow_mul_variableChange_a₃ W C
lemma variableChange_evalEval_polynomialX (x y : R) :
    W.toAffine.polynomialX.evalEval ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      = (C.u : R) ^ 4 * (C • W).toAffine.polynomialX.evalEval x y
        - C.s * ((C.u : R) ^ 3 * (C • W).toAffine.polynomialY.evalEval x y) := by
  simp only [evalEval_polynomialX, evalEval_polynomialY]
  linear_combination (-(C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x) * u_mul_variableChange_a₁ W C
    + (2 * (C.u : R) ^ 2 * x) * u_pow_mul_variableChange_a₂ W C
    + C.s * u_pow_mul_variableChange_a₃ W C + u_pow_mul_variableChange_a₄ W C
@[simp] lemma variableChange_nonsingular (x y : R) :
    W.toAffine.Nonsingular ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Nonsingular x y := by
  rw [Nonsingular, Nonsingular, variableChange_equation]
  refine and_congr_right fun _ ↦ ?_
  rw [variableChange_evalEval_polynomialX W C x y, variableChange_evalEval_polynomialY W C x y,
    ← not_and_or, ← not_and_or]
  refine not_congr ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hB := (C.u.isUnit.pow 3).mul_right_eq_zero.mp h2
    rw [hB, mul_zero, mul_zero, sub_zero] at h1
    exact ⟨(C.u.isUnit.pow 4).mul_right_eq_zero.mp h1, hB⟩
  · exact ⟨by rw [h1, h2]; ring, by rw [h2]; ring⟩
end CommRing
section Field
variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)
private lemma variableChange_slope_of_Y_ne [DecidableEq F] {x y : F}
    (hy : y ≠ (C • W).toAffine.negY x y) :
    W.toAffine.slope ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) * (C • W).toAffine.slope x x y y + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hΦy : (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t
      ≠ W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
    rw [variableChange_negY]
    exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
  rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
    ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
    div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
  simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
  field
private lemma variableChange_slope_of_X_ne [DecidableEq F] {x₁ x₂ y₁ y₂ : F} (hx : x₁ ≠ x₂) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
    simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
  rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
  have h1 := sub_ne_zero.mpr hΦx
  have h2 := sub_ne_zero.mpr hx
  field
lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    exact variableChange_slope_of_Y_ne W C hy
  · exact variableChange_slope_of_X_ne W C hx
end Field
end WeierstrassCurve.Affine
namespace WeierstrassCurve
variable {R : Type*} [CommRing R]
section Translate
variable (W : WeierstrassCurve R) (x y : R)
theorem variableChange_translate_a₃ :
    (VariableChange.mk 1 x 0 y • W).a₃ = W.toAffine.polynomialY.evalEval x y := by
  simp only [variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul,
    Affine.evalEval_polynomialY]
  ring
theorem variableChange_translate_a₄ :
    (VariableChange.mk 1 x 0 y • W).a₄ = -W.toAffine.polynomialX.evalEval x y := by
  simp only [variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul,
    Affine.evalEval_polynomialX]
  ring
theorem variableChange_translate_a₆_of_equation {x y : R} (h : W.toAffine.Equation x y) :
    (VariableChange.mk 1 x 0 y • W).a₆ = 0 :=
  Affine.equation_zero.mp ((W.toAffine.equation_iff_variableChange x y).mp h)
end Translate
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic
section
private theorem transportMulAt882 {M N H : Type*} [Mul M] [Mul N] [FunLike H M N] [MulHomClass H M N]
    (f : H) (a b : M) : f (a*b) = f a * f b := map_mul f a b
private theorem transportOneAt882 {M N H : Type*} [One M] [One N] [FunLike H M N] [OneHomClass H M N]
    (f : H) : f 1 = 1 := map_one f
private theorem transportInvAt882 {M N H : Type*} [FunLike H M N] [Group M] [DivisionMonoid N]
    [MonoidHomClass H M N] (f : H) (a : M) : f a⁻¹ = (f a)⁻¹ := map_inv f a
section
namespace WeierstrassCurve
lemma VariableChange.map_map_algEquiv {R L : Type*} [CommSemiring R] [CommRing L] [Algebra R L]
    (C : VariableChange L) (σ τ : L ≃ₐ[R] L) :
    (C.map (σ : L →+* L)).map (τ : L →+* L) = C.map ((τ * σ : L ≃ₐ[R] L) : L →+* L) := by
  rw [VariableChange.map_map]
  exact congrArg C.map (RingHom.ext fun x ↦ (AlgEquiv.mul_apply τ σ x).symm)
variable {R : Type*} [CommRing R] (E : WeierstrassCurve R)
def negVariableChange : VariableChange R :=
  ⟨-1, 0, -E.a₁, -E.a₃⟩
@[simp] lemma negVariableChange_u : E.negVariableChange.u = -1 := by
  simp only [negVariableChange]
@[simp] lemma negVariableChange_r : E.negVariableChange.r = 0 := by
  simp only [negVariableChange]
@[simp] lemma negVariableChange_s : E.negVariableChange.s = -E.a₁ := by
  simp only [negVariableChange]
@[simp] lemma negVariableChange_t : E.negVariableChange.t = -E.a₃ := by
  simp only [negVariableChange]
@[simp] lemma negVariableChange_smul_self : E.negVariableChange • E = E := by
  ext <;>
    simp only [negVariableChange, variableChange_def, inv_neg, inv_one, Units.val_neg,
      Units.val_one] <;>
    ring
@[simp] lemma negVariableChange_map {A : Type*} [CommRing A] (φ : R →+* A) :
    (E.map φ).negVariableChange = E.negVariableChange.map φ := by
  ext <;> simp [negVariableChange, VariableChange.map, map_a₁, map_a₃]
lemma negVariableChange_ne_one [Nontrivial R] [E.IsElliptic] : E.negVariableChange ≠ 1 := by
  intro h
  have hv : (-1 : R) = 1 := by
    simpa [VariableChange.one_def] using congrArg (fun C : VariableChange R ↦ (C.u : R)) h
  have hs := congrArg VariableChange.s h
  have ht := congrArg VariableChange.t h
  simp only [negVariableChange, VariableChange.one_def, neg_eq_zero] at hs ht
  grind [a₁_ne_zero_or_a₃_ne_zero_of_Δ_ne_zero_of_two_eq_zero E E.isUnit_Δ.ne_zero]
namespace VariableChange
variable {A : Type*} [CommRing A]
@[simp] lemma map_inv (φ : R →+* A) (C : VariableChange R) : C⁻¹.map φ = (C.map φ)⁻¹ :=
  transportInvAt882 (VariableChange.mapHom φ) C
@[simp] lemma map_one (φ : R →+* A) : (1 : VariableChange R).map φ = 1 :=
  transportOneAt882 (VariableChange.mapHom φ)
@[simp] lemma map_mul (φ : R →+* A) (C D : VariableChange R) :
    (C * D).map φ = C.map φ * D.map φ :=
  transportMulAt882 (VariableChange.mapHom φ) C D
@[simp] lemma mul_inv_u (C D : VariableChange R) : (C * D⁻¹).u = C.u * D.u⁻¹ :=
  rfl
@[simp] lemma mul_inv_r (C D : VariableChange R) : (C * D⁻¹).r = (C.r - D.r) * ↑D.u⁻¹ ^ 2 := by
  simp only [mul_def, inv_def]
  ring
@[simp] lemma mul_inv_s (C D : VariableChange R) : (C * D⁻¹).s = (C.s - D.s) * ↑D.u⁻¹ := by
  simp only [mul_def, inv_def]
  ring
@[simp] lemma mul_inv_t (C D : VariableChange R) :
    (C * D⁻¹).t = (C.t - D.t - D.s * (C.r - D.r)) * ↑D.u⁻¹ ^ 3 := by
  simp only [mul_def, inv_def]
  ring
end VariableChange
variable (C : VariableChange R)
@[simp] lemma mul_negVariableChange_u : (C * E.negVariableChange).u = -C.u := by
  simp [VariableChange.mul_def]
@[simp] lemma mul_negVariableChange_r : (C * E.negVariableChange).r = C.r := by
  simp [VariableChange.mul_def]
@[simp] lemma mul_negVariableChange_s : (C * E.negVariableChange).s = -C.s - E.a₁ := by
  simp [VariableChange.mul_def]
  ring
@[simp] lemma mul_negVariableChange_t :
    (C * E.negVariableChange).t = -C.t - C.r * E.a₁ - E.a₃ := by
  simp [VariableChange.mul_def]
  ring
@[simp] lemma negVariableChange_mul_self : E.negVariableChange * E.negVariableChange = 1 := by
  simp [VariableChange.mul_def, VariableChange.one_def, negVariableChange,
    Odd.neg_one_pow (by decide : Odd 3)]
@[simp] lemma negVariableChange_inv : E.negVariableChange⁻¹ = E.negVariableChange :=
  inv_eq_of_mul_eq_one_left E.negVariableChange_mul_self
lemma negVariableChange_smul : (C • E).negVariableChange = C * E.negVariableChange * C⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  ext
  · simp [VariableChange.mul_def]
  · simp [VariableChange.mul_def]
  · simp [VariableChange.mul_def, variableChange_a₁]
    ring
  · have hu : (↑C.u⁻¹ : R) ^ 3 * (C.u : R) ^ 3 = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
    simp [VariableChange.mul_def, variableChange_a₃]
    linear_combination (-E.a₃ - C.r * E.a₁ - 2 * C.t) * hu
section Translate
variable (W : WeierstrassCurve R) (x y : R)
@[simp]
theorem variableChange_translate_Δ : (VariableChange.mk 1 x 0 y • W).Δ = W.Δ := by
  simp [variableChange_Δ]
@[simp]
theorem variableChange_translate_c₄ : (VariableChange.mk 1 x 0 y • W).c₄ = W.c₄ := by
  simp [variableChange_c₄]
end Translate
theorem span_variableChange_c₄_Δ (W : WeierstrassCurve R) (C : VariableChange R) :
    Ideal.span {(C • W).c₄, (C • W).Δ} = Ideal.span {W.c₄, W.Δ} := by
  rw [variableChange_c₄, variableChange_Δ, Ideal.span_insert, Ideal.span_insert,
    Ideal.span_singleton_mul_left_unit ((C.u⁻¹).isUnit.pow 4),
    Ideal.span_singleton_mul_left_unit ((C.u⁻¹).isUnit.pow 12)]
section BaseChange
variable (L : Type*) [CommRing L] [Algebra R L]
@[simp]
lemma baseChange_smul_baseChange (C : VariableChange R) (V : WeierstrassCurve R) :
    (C.baseChange L) • V.baseChange L = (C • V).baseChange L :=
  map_variableChange (W := V) (C := C) (φ := algebraMap R L)
variable {L} in
lemma smul_baseChange_eq_baseChange_smul_map {A : Type*} [CommRing A] [Algebra A L]
    {φ : A →+* R} (hφ : (algebraMap R L).comp φ = algebraMap A L) (C : VariableChange R)
    (W₀ : WeierstrassCurve A) :
    C.baseChange L • W₀.baseChange L = (C • W₀.map φ).baseChange L := by
  have hW₀ : W₀.baseChange L = (W₀.map φ).baseChange L := congrArg W₀.map hφ.symm
  exact hW₀ ▸ map_variableChange ..
variable {L} in
instance isElliptic_baseChange_smul (V : WeierstrassCurve R) (C : VariableChange R)
    [(V.baseChange L).IsElliptic] : ((C • V).baseChange L).IsElliptic := by
  rw [← baseChange_smul_baseChange]
  infer_instance
@[simp] lemma baseChange_smul_c₄ {C : VariableChange R} (hu : C.u = 1) (V : WeierstrassCurve R) :
    ((C • V).baseChange L).c₄ = (V.baseChange L).c₄ := by
  rw [← baseChange_smul_baseChange, variableChange_c₄, VariableChange.baseChange,
    VariableChange.map_u, hu]
  simp
@[simp] lemma baseChange_smul_c₆ {C : VariableChange R} (hu : C.u = 1) (V : WeierstrassCurve R) :
    ((C • V).baseChange L).c₆ = (V.baseChange L).c₆ := by
  rw [← baseChange_smul_baseChange, variableChange_c₆, VariableChange.baseChange,
    VariableChange.map_u, hu]
  simp
lemma smul_eq_of_baseChange_smul_eq (hRL : Function.Injective (algebraMap R L))
    (C : VariableChange R) {V W : WeierstrassCurve R}
    (h : (C.baseChange L) • V.baseChange L = W.baseChange L) : C • V = W :=
  map_injective hRL ((baseChange_smul_baseChange L C V).symm.trans h)
@[simp]
lemma negVariableChange_baseChange_map (σ : L →ₐ[R] L) :
    (E.baseChange L).negVariableChange.map (σ : L →+* L)
      = (E.baseChange L).negVariableChange := by
  have h : (E.baseChange L).map (σ : L →+* L) = E.baseChange L :=
    map_baseChange (R := R) (W := E) σ
  rw [← negVariableChange_map, h]
lemma map_smul_baseChange_eq (σ : L →ₐ[R] L) {V W : WeierstrassCurve R}
    {ρ : VariableChange L}
    (hρ : ρ • V.baseChange L = W.baseChange L) :
    (ρ.map (σ : L →+* L)) • V.baseChange L = W.baseChange L := by
  have hV : (V.baseChange L).map (σ : L →+* L) = V.baseChange L :=
    map_baseChange (R := R) (W := V) σ
  have hW : (W.baseChange L).map (σ : L →+* L) = W.baseChange L :=
    map_baseChange (R := R) (W := W) σ
  have hmv := map_variableChange (W := V.baseChange L) (C := ρ) (φ := (σ : L →+* L))
  rwa [hρ, hV, hW] at hmv
end BaseChange
lemma VariableChange.mem_range_baseChange_iff {K L : Type*} [Field K] [CommRing L] [Nontrivial L]
    [Algebra K L] (C : VariableChange L) :
    C ∈ Set.range (fun D : VariableChange K ↦ D.baseChange L) ↔
      (C.u : L) ∈ Set.range (algebraMap K L) ∧ C.r ∈ Set.range (algebraMap K L) ∧
        C.s ∈ Set.range (algebraMap K L) ∧ C.t ∈ Set.range (algebraMap K L) := by
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨⟨D.u, rfl⟩, ⟨D.r, rfl⟩, ⟨D.s, rfl⟩, ⟨D.t, rfl⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩
    have hu₀ : u ≠ 0 := by
      rintro rfl
      exact C.u.ne_zero (hu.symm.trans (map_zero _))
    exact ⟨⟨Units.mk0 u hu₀, r, s, t⟩, VariableChange.ext (Units.ext hu) hr hs ht⟩
lemma VariableChange.eq_one_of_isUnit_sub (C : VariableChange R) {x₁ x₂ y₁ y₁' y₂ : R}
    (hx : IsUnit (x₁ - x₂)) (hy : IsUnit (y₁ - y₁'))
    (hx₁ : (C.u : R) ^ 2 * x₁ + C.r = x₁) (hx₂ : (C.u : R) ^ 2 * x₂ + C.r = x₂)
    (hy₁ : (C.u : R) ^ 3 * y₁ + (C.u : R) ^ 2 * C.s * x₁ + C.t = y₁)
    (hy₁' : (C.u : R) ^ 3 * y₁' + (C.u : R) ^ 2 * C.s * x₁ + C.t = y₁')
    (hy₂ : (C.u : R) ^ 3 * y₂ + (C.u : R) ^ 2 * C.s * x₂ + C.t = y₂) : C = 1 := by
  have hu2 : (C.u : R) ^ 2 = 1 := by
    have : ((C.u : R) ^ 2 - 1) * (x₁ - x₂) = 0 := by linear_combination hx₁ - hx₂
    exact sub_eq_zero.mp (hx.mul_left_eq_zero.mp this)
  have hu3 : (C.u : R) ^ 3 = 1 := by
    have : ((C.u : R) ^ 3 - 1) * (y₁ - y₁') = 0 := by linear_combination hy₁ - hy₁'
    exact sub_eq_zero.mp (hy.mul_left_eq_zero.mp this)
  have hu : (C.u : R) = 1 := by linear_combination hu3 - (C.u : R) * hu2
  have hs : C.s = 0 := by
    have : C.s * (x₁ - x₂) = 0 := by
      linear_combination hy₁ - hy₂ - (y₁ - y₂) * hu3 - C.s * (x₁ - x₂) * hu2
    exact hx.mul_left_eq_zero.mp this
  rw [VariableChange.one_def]
  refine VariableChange.ext (Units.ext hu) ?_ hs ?_
  · linear_combination hx₁ - x₁ * hu2
  · linear_combination hy₁ - y₁ * hu3 - x₁ * (C.u : R) ^ 2 * hs
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
section
section
namespace WeierstrassCurve.Affine
section CommRing
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (C : VariableChange R)
private lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : R}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : R) ^ 2 * x₁ + C.r = (C.u : R) ^ 2 * x₂ + C.r ∧
      (C.u : R) ^ 3 * y₁ + (C.u : R) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : R) ^ 2 * x₂ + C.r) ((C.u : R) ^ 3 * y₂ + (C.u : R) ^ 2 * C.s * x₂ + C.t)) := by
  rintro ⟨hX, hY⟩
  have hx : x₁ = x₂ := (C.u.isUnit.pow 2).mul_left_cancel (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, (C.u.isUnit.pow 3).mul_left_cancel (by linear_combination hY)⟩
namespace Point
private def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : R) ^ 2 * x + C.r)
      ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      ((variableChange_nonsingular W C x y).mpr h)
@[simp] private lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl
private lemma mapVariableChangeFun_some {x y : R} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : R) ^ 2 * x + C.r) ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
          ((variableChange_nonsingular W C x y).mpr h) := rfl
private lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := (C.u.isUnit.pow 2).mul_left_cancel (by linear_combination hX)
    simp only [some.injEq]
    exact ⟨hx,
      (C.u.isUnit.pow 3).mul_left_cancel (by linear_combination hY - (C.u : R) ^ 2 * C.s * hx)⟩
private def mapVariableChangeInvFun (P : W.toAffine.Point) : (C • W).toAffine.Point :=
  mapVariableChangeFun (C • W) C⁻¹
    (Equiv.cast (congrArg (fun V : WeierstrassCurve R ↦ V.toAffine.Point)
      (inv_smul_smul C W).symm) P)
private lemma mapVariableChangeInvFun_some {x y : R} (h : W.toAffine.Nonsingular x y) :
    mapVariableChangeInvFun W C (.some x y h)
      = .some (((C⁻¹).u : R) ^ 2 * x + (C⁻¹).r)
          (((C⁻¹).u : R) ^ 3 * y + ((C⁻¹).u : R) ^ 2 * (C⁻¹).s * x + (C⁻¹).t)
          ((variableChange_nonsingular (C • W) C⁻¹ x y).mpr
            ((inv_smul_smul C W).symm ▸ h)) := by
  rw [mapVariableChangeInvFun, Equiv.cast_apply, cast_some (inv_smul_smul C W).symm,
    mapVariableChangeFun_some]
private lemma mapVariableChangeFun_mapVariableChangeInvFun (P : W.toAffine.Point) :
    mapVariableChangeFun W C (mapVariableChangeInvFun W C P) = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [mapVariableChangeInvFun, ← zero_def, Equiv.cast_apply,
      cast_zero (inv_smul_smul C W).symm, mapVariableChangeFun_zero, mapVariableChangeFun_zero]
  · have hu : (C.u : R) * ((C.u⁻¹ : Rˣ) : R) = 1 := C.u.mul_inv
    rw [mapVariableChangeInvFun_some, mapVariableChangeFun_some]
    simp only [some.injEq, VariableChange.inv_def]
    set a := (C.u : R) * ((C.u⁻¹ : Rˣ) : R)
    exact ⟨by linear_combination (a + 1) * (x - C.r) * hu,
      by linear_combination ((a ^ 2 + a + 1) * (y - C.s * x + C.r * C.s - C.t)
        + (a + 1) * (C.s * x - C.s * C.r)) * hu⟩
def equivVariableChange : (C • W).toAffine.Point ≃ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  invFun := mapVariableChangeInvFun W C
  left_inv := Function.RightInverse.leftInverse_of_injective
    (mapVariableChangeFun_mapVariableChangeInvFun W C) (mapVariableChangeFun_injective W C)
  right_inv := mapVariableChangeFun_mapVariableChangeInvFun W C
@[simp] lemma equivVariableChange_some {x y : R} (h : (C • W).toAffine.Nonsingular x y) :
    equivVariableChange W C (.some x y h)
      = .some ((C.u : R) ^ 2 * x + C.r) ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
          ((variableChange_nonsingular W C x y).mpr h) :=
  mapVariableChangeFun_some W C h
@[simp] lemma equivVariableChange_zero : equivVariableChange W C 0 = 0 :=
  mapVariableChangeFun_zero W C
@[simp] lemma equivVariableChange_symm_zero : (equivVariableChange W C).symm 0 = 0 :=
  (Equiv.symm_apply_eq _).2 (equivVariableChange_zero W C).symm
private lemma equivVariableChange_symm_apply (P : W.toAffine.Point) :
    (equivVariableChange W C).symm P = mapVariableChangeInvFun W C P := rfl
@[simp] lemma equivVariableChange_symm_some {x y : R} (h : W.toAffine.Nonsingular x y) :
    (equivVariableChange W C).symm (.some x y h)
      = .some (((C⁻¹).u : R) ^ 2 * x + (C⁻¹).r)
          (((C⁻¹).u : R) ^ 3 * y + ((C⁻¹).u : R) ^ 2 * (C⁻¹).s * x + (C⁻¹).t)
          ((variableChange_nonsingular (C • W) C⁻¹ x y).mpr
            ((inv_smul_smul C W).symm ▸ h)) := by
  rw [equivVariableChange_symm_apply, mapVariableChangeInvFun_some]
end Point
end CommRing
namespace Point
variable {F : Type*} [Field F] [DecidableEq F]
  (W : WeierstrassCurve F) (C : VariableChange F)
def addEquivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point where
  __ := equivVariableChange W C
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [Equiv.toFun_as_coe, equivVariableChange_some]
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, equivVariableChange_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C h₁.1 h₂.1 hxy, variableChange_addX, variableChange_addY]
private lemma addEquivVariableChange_apply (P : (C • W).toAffine.Point) :
    addEquivVariableChange W C P = equivVariableChange W C P := rfl
private lemma addEquivVariableChange_symm_apply (P : W.toAffine.Point) :
    (addEquivVariableChange W C).symm P = (equivVariableChange W C).symm P := rfl
@[simp] lemma coe_addEquivVariableChange :
    ⇑(addEquivVariableChange W C) = equivVariableChange W C :=
  funext (addEquivVariableChange_apply W C)
@[simp] lemma coe_addEquivVariableChange_symm :
    ⇑(addEquivVariableChange W C).symm = (equivVariableChange W C).symm :=
  funext (addEquivVariableChange_symm_apply W C)
end Point
end WeierstrassCurve.Affine
namespace WeierstrassCurve
section BaseChange
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (L : Type*) [Field L] [DecidableEq L]
  [Algebra R L] (C : VariableChange R)
def pointEquivVariableChange :
    ((C • W).baseChange L).toAffine.Point ≃+ (W.baseChange L).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve L ↦ V.toAffine.Point)
    (baseChange_smul_baseChange L C W).symm).trans
    (Affine.Point.addEquivVariableChange (W.baseChange L) (C.baseChange L))
@[simp]
theorem pointEquivVariableChange_some {x y : L}
    (h : ((C • W).baseChange L).toAffine.Nonsingular x y) :
    W.pointEquivVariableChange L C (.some x y h) =
      .some (((C.baseChange L).u : L) ^ 2 * x + (C.baseChange L).r)
        (((C.baseChange L).u : L) ^ 3 * y + ((C.baseChange L).u : L) ^ 2 * (C.baseChange L).s * x +
          (C.baseChange L).t)
        ((Affine.variableChange_nonsingular (W.baseChange L) (C.baseChange L) x y).mpr
          ((baseChange_smul_baseChange L C W).symm ▸ h)) := by
  rw [pointEquivVariableChange, AddEquiv.trans_apply, AddEquiv.cast_apply,
    Affine.Point.cast_some (baseChange_smul_baseChange L C W).symm,
    Affine.Point.coe_addEquivVariableChange,
    Affine.Point.equivVariableChange_some]
@[simp]
theorem pointEquivVariableChange_symm_some {x y : L}
    (h : (W.baseChange L).toAffine.Nonsingular x y) :
    (W.pointEquivVariableChange L C).symm (.some x y h) =
      .some (((C.baseChange L)⁻¹.u : L) ^ 2 * x + (C.baseChange L)⁻¹.r)
        (((C.baseChange L)⁻¹.u : L) ^ 3 * y +
          ((C.baseChange L)⁻¹.u : L) ^ 2 * (C.baseChange L)⁻¹.s * x + (C.baseChange L)⁻¹.t)
        (baseChange_smul_baseChange L C W ▸
          (Affine.variableChange_nonsingular (C.baseChange L • W.baseChange L)
            (C.baseChange L)⁻¹ x y).mpr
            ((inv_smul_smul (C.baseChange L) (W.baseChange L)).symm ▸ h)) := by
  rw [pointEquivVariableChange, AddEquiv.symm_trans_apply,
    Affine.Point.coe_addEquivVariableChange_symm,
    Affine.Point.equivVariableChange_symm_some, AddEquiv.symm_apply_eq, AddEquiv.cast_apply,
    Affine.Point.cast_some (baseChange_smul_baseChange L C W).symm]
@[simp]
theorem map_pointEquivVariableChange {K : Type*} [Field K] [DecidableEq K] [Algebra R K]
    (f : K →ₐ[R] L) (P : ((C • W).baseChange K).toAffine.Point) :
    Affine.Point.map f (W.pointEquivVariableChange K C P) =
      W.pointEquivVariableChange L C (Affine.Point.map f P) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← Affine.Point.zero_def, map_zero]
  · simp [Affine.Point.map_some, VariableChange.baseChange]
@[simp]
theorem map_pointEquivVariableChange_symm {K : Type*} [Field K] [DecidableEq K] [Algebra R K]
    (f : K →ₐ[R] L) (P : (W.baseChange K).toAffine.Point) :
    Affine.Point.map f ((W.pointEquivVariableChange K C).symm P) =
      (W.pointEquivVariableChange L C).symm (Affine.Point.map f P) := by
  rw [AddEquiv.eq_symm_apply, ← map_pointEquivVariableChange, AddEquiv.apply_symm_apply]
end BaseChange
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
section
section
open Polynomial
namespace WeierstrassCurve
variable {K : Type*} [Field K]
open scoped Classical in
def IsSupersingular (p : ℕ) (W : WeierstrassCurve K) : Prop :=
  AddSubgroup.torsionBy (W.baseChange (AlgebraicClosure K)).toAffine.Point p = ⊥
def IsOrdinary (p : ℕ) (W : WeierstrassCurve K) : Prop :=
  ¬W.IsSupersingular p
variable {p : ℕ} {W : WeierstrassCurve K}
@[simp]
theorem not_isSupersingular : ¬W.IsSupersingular p ↔ W.IsOrdinary p :=
  Iff.rfl
@[simp]
theorem not_isOrdinary : ¬W.IsOrdinary p ↔ W.IsSupersingular p :=
  not_not
open scoped Classical in
theorem isSupersingular_iff_forall :
    W.IsSupersingular p ↔
      ∀ P : (W.baseChange (AlgebraicClosure K)).toAffine.Point, p • P = 0 → P = 0 := by
  simp only [IsSupersingular, AddSubgroup.eq_bot_iff_forall, AddSubgroup.torsionBy.nsmul_iff]
open scoped Classical in
theorem isOrdinary_iff_exists :
    W.IsOrdinary p ↔
      ∃ P : (W.baseChange (AlgebraicClosure K)).toAffine.Point, p • P = 0 ∧ P ≠ 0 := by
  simp [IsOrdinary, isSupersingular_iff_forall]
open scoped Classical in
theorem isSupersingular_iff_forall_pow :
    W.IsSupersingular p ↔
      ∀ r : ℕ, AddSubgroup.torsionBy (W.baseChange (AlgebraicClosure K)).toAffine.Point
        ((p : ℤ) ^ r) = ⊥ := by
  have key (n : ℤ) :
      AddSubgroup.torsionBy (W.baseChange (AlgebraicClosure K)).toAffine.Point n = ⊥ ↔
        IsSMulRegular (W.baseChange (AlgebraicClosure K)).toAffine.Point n := by
    rw [isSMulRegular_iff_torsionBy_eq_bot, ← Submodule.toAddSubgroup_inj,
      Submodule.bot_toAddSubgroup]
  simp only [IsSupersingular, key]
  exact ⟨fun h r ↦ h.pow r, fun h ↦ by simpa using h 1⟩
section Elliptic
variable [W.IsElliptic]
theorem isSupersingular_iff_of_isAlgClosed (hp : p ≠ 0) (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    [Algebra K Ω] [DecidableEq Ω] :
    W.IsSupersingular p ↔ AddSubgroup.torsionBy (W.baseChange Ω).toAffine.Point p = ⊥ := by
  classical
  have : (W.baseChange (AlgebraicClosure K)).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  let ι : AlgebraicClosure K →ₐ[K] Ω := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) Ω := ι.toRingHom.toAlgebra
  have hbc : (W.baseChange (AlgebraicClosure K)).baseChange Ω = W.baseChange Ω :=
    map_baseChange W (IsScalarTower.toAlgHom K (AlgebraicClosure K) Ω)
  rw [IsSupersingular, ← torsionBy_baseChange_eq_bot_iff_of_isAlgClosed
    (W.baseChange (AlgebraicClosure K)) (Ω := Ω) (Nat.cast_ne_zero.mpr hp), hbc]
theorem isSupersingular_baseChange_iff (hp : p ≠ 0) (L : Type*) [Field L] [Algebra K L] :
    (W.baseChange L).IsSupersingular p ↔ W.IsSupersingular p := by
  classical
  have : (W.baseChange L).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  have hbc : (W.baseChange L).baseChange (AlgebraicClosure L) = W.baseChange (AlgebraicClosure L) :=
    map_baseChange W (IsScalarTower.toAlgHom K L (AlgebraicClosure L))
  rw [isSupersingular_iff_of_isAlgClosed hp (AlgebraicClosure L),
    W.isSupersingular_iff_of_isAlgClosed hp (AlgebraicClosure L), hbc]
theorem isOrdinary_baseChange_iff (hp : p ≠ 0) (L : Type*) [Field L] [Algebra K L] :
    (W.baseChange L).IsOrdinary p ↔ W.IsOrdinary p :=
  (isSupersingular_baseChange_iff hp L).not
end Elliptic
@[simp]
theorem isSupersingular_variableChange_iff (C : VariableChange K) :
    (C • W).IsSupersingular p ↔ W.IsSupersingular p := by
  classical
  rw [IsSupersingular, IsSupersingular, ← not_iff_not, ← ne_eq, ← ne_eq,
    ← AddSubgroup.nontrivial_iff_ne_bot, ← AddSubgroup.nontrivial_iff_ne_bot]
  exact ((W.pointEquivVariableChange _ C).torsionByCongr p).toEquiv.nontrivial_congr
@[simp]
theorem isOrdinary_variableChange_iff (C : VariableChange K) :
    (C • W).IsOrdinary p ↔ W.IsOrdinary p :=
  (isSupersingular_variableChange_iff C).not
variable [W.IsElliptic]
theorem isSupersingular_iff_j_eq_zero_of_char_two [CharP K 2] : W.IsSupersingular 2 ↔ W.j = 0 := by
  classical
  have : (W.baseChange (AlgebraicClosure K)).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  have hj : (W.baseChange (AlgebraicClosure K)).j = algebraMap K _ W.j := W.map_j _
  rw [IsSupersingular, Nat.cast_ofNat, torsionBy_two_eq_bot_iff_of_char_two,
    ← j_eq_zero_iff_of_char_two, hj, FaithfulSMul.algebraMap_eq_zero_iff]
theorem isSupersingular_iff_j_eq_zero_of_char_three [CharP K 3] :
    W.IsSupersingular 3 ↔ W.j = 0 := by
  classical
  have : (W.baseChange (AlgebraicClosure K)).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  have hj : (W.baseChange (AlgebraicClosure K)).j = algebraMap K _ W.j := W.map_j _
  rw [IsSupersingular, Nat.cast_ofNat, torsionBy_three_eq_bot_iff_of_char_three,
    ← j_eq_zero_iff_of_char_three, hj, FaithfulSMul.algebraMap_eq_zero_iff]
theorem isOrdinary_iff_j_ne_zero_of_char_two [CharP K 2] : W.IsOrdinary 2 ↔ W.j ≠ 0 :=
  isSupersingular_iff_j_eq_zero_of_char_two.not
theorem isOrdinary_iff_j_ne_zero_of_char_three [CharP K 3] : W.IsOrdinary 3 ↔ W.j ≠ 0 :=
  isSupersingular_iff_j_eq_zero_of_char_three.not
end WeierstrassCurve
end
end
