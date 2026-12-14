import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.PurelyInseparable.Tower
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.Module
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T23

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.FunctionField.Elliptic.Basic
section
section
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
structure IsEllipticFunctionField (k F : Type*) [Field k] [Field F] [Algebra k F] : Prop where
  genus_eq_one : genus k F = 1
  exists_divisor_degree_eq_one : ∃ D : Divisor k F, Divisor.degree D = 1
theorem Divisor.exists_linearlyEquivalent_ofPoint_of_degree_eq_one (hF : IsFunctionField k F)
    {D : Divisor k F} (hD : Divisor.degree D = 1) (hne : riemannRochSpace D ≠ ⊥) :
    ∃ P : Place k F, P.degree = 1 ∧
      (Place.orderSystem hF).LinearlyEquivalent D (WeilDivisor.ofPoint P) := by
  obtain ⟨E, hE, hlin⟩ := (riemannRochSpace_ne_bot_iff hF).mp hne
  obtain ⟨P, hP, rfl⟩ := Divisor.exists_eq_ofPoint_of_degree_eq_one hF hE
    (by rw [← Divisor.degree_eq_of_linearlyEquivalent hF hlin, hD])
  exact ⟨P, hP, hlin⟩
theorem Divisor.exists_linearlyEquivalent_ofPoint_of_genus_eq_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) {D : Divisor k F}
    (hD : Divisor.degree D = 1) :
    ∃ P : Place k F, P.degree = 1 ∧
      (Place.orderSystem hF).LinearlyEquivalent D (WeilDivisor.ofPoint P) := by
  have hdim : (Divisor.dim D : ℤ) = 1 := by
    rw [Divisor.dim_eq_degree_of_genus_eq_one hF hex hg (by rw [hD]; norm_num), hD]
  exact Divisor.exists_linearlyEquivalent_ofPoint_of_degree_eq_one hF hD
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp (by omega))
theorem IsEllipticFunctionField.exists_place_degree_eq_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (he : IsEllipticFunctionField k F) :
    ∃ P : Place k F, P.degree = 1 := by
  obtain ⟨D, hD⟩ := he.exists_divisor_degree_eq_one
  obtain ⟨P, hP, -⟩ := Divisor.exists_linearlyEquivalent_ofPoint_of_genus_eq_one hF hex
    he.genus_eq_one hD
  exact ⟨P, hP⟩
theorem isEllipticFunctionField_iff_genus_eq_one_and_exists_place_degree_eq_one
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    IsEllipticFunctionField k F ↔ genus k F = 1 ∧ ∃ P : Place k F, P.degree = 1 := by
  refine ⟨fun he ↦ ⟨he.genus_eq_one, he.exists_place_degree_eq_one hF hex⟩, fun ⟨hg, P, hP⟩ ↦
    ⟨hg, WeilDivisor.ofPoint P, ?_⟩⟩
  rw [Divisor.degree_ofPoint, hP]
  norm_num
theorem isEllipticFunctionField_of_genus_eq_one [IsAlgClosed k] (hF : IsFunctionField k F)
    (hg : genus k F = 1) : IsEllipticFunctionField k F :=
  (isEllipticFunctionField_iff_genus_eq_one_and_exists_place_degree_eq_one hF
    isIntegrallyClosedIn_of_isAlgClosed).mpr ⟨hg, (Place.infinite_setOf_degree_eq_one hF).nonempty⟩
namespace Place
variable {P₀ : Place k F}
theorem exists_degree_eq_one_and_divisorClass_pointDifference_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) (hP₀ : P₀.degree = 1)
    {c : (Place.orderSystem hF).ClassGroup} (hc : Divisor.degreeClass hF c = 0) :
    ∃ P : Place k F, P.degree = 1 ∧
      (Place.orderSystem hF).divisorClass (WeilDivisor.pointDifference P P₀) = c := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  rw [Divisor.degreeClass_divisorClass] at hc
  obtain ⟨P, hP, hlin⟩ := Divisor.exists_linearlyEquivalent_ofPoint_of_genus_eq_one hF hex hg
    (D := D + WeilDivisor.ofPoint P₀) (by rw [Divisor.degree_add, Divisor.degree_ofPoint, hc,
      hP₀, Nat.cast_one, zero_add])
  refine ⟨P, hP, ?_⟩
  rw [WeilDivisor.OrderSystem.divisorClass_eq_iff, WeilDivisor.OrderSystem.linearlyEquivalent_iff]
  have hdiff : WeilDivisor.pointDifference P P₀ - D =
      -(D + WeilDivisor.ofPoint P₀ - WeilDivisor.ofPoint P) := by
    rw [WeilDivisor.pointDifference]
    abel
  rw [hdiff]
  exact (Place.orderSystem hF).principalSubgroup.neg_mem
    (((Place.orderSystem hF).linearlyEquivalent_iff).mp hlin)
noncomputable def degreeOneEquivDegreeZeroClassGroup (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) (hP₀ : P₀.degree = 1) :
    {P : Place k F // P.degree = 1} ≃ (Divisor.degreeClass hF).ker :=
  Equiv.ofBijective
    (fun P ↦ ⟨(Place.orderSystem hF).divisorClass (WeilDivisor.pointDifference P.1 P₀), by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, WeilDivisor.pointDifference,
        Divisor.degree_sub, Divisor.degree_ofPoint, Divisor.degree_ofPoint, P.2, hP₀, sub_self]⟩)
    ⟨fun P Q h ↦ Subtype.ext (eq_of_divisorClass_pointDifference_eq hF hex (by omega) P.2
        (congrArg Subtype.val h)),
      fun c ↦ by
        obtain ⟨P, hP, hc⟩ := exists_degree_eq_one_and_divisorClass_pointDifference_eq hF hex hg hP₀
          (c := (c : (Place.orderSystem hF).ClassGroup)) c.2
        exact ⟨⟨P, hP⟩, Subtype.ext hc⟩⟩
@[simp]
theorem val_degreeOneEquivDegreeZeroClassGroup_apply (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) (hP₀ : P₀.degree = 1)
    (P : {P : Place k F // P.degree = 1}) :
    (degreeOneEquivDegreeZeroClassGroup hF hex hg hP₀ P : (Place.orderSystem hF).ClassGroup) =
      (Place.orderSystem hF).divisorClass (WeilDivisor.pointDifference P.1 P₀) := by
  rw [degreeOneEquivDegreeZeroClassGroup]
  rfl
@[simp]
theorem degreeOneEquivDegreeZeroClassGroup_base (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) (hP₀ : P₀.degree = 1) :
    degreeOneEquivDegreeZeroClassGroup hF hex hg hP₀ ⟨P₀, hP₀⟩ = 0 :=
  Subtype.ext (by rw [val_degreeOneEquivDegreeZeroClassGroup_apply,
    WeilDivisor.pointDifference_self, map_zero, ZeroMemClass.coe_zero])
end Place
theorem IsEllipticFunctionField.infinite_degreeClass_ker_iff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (he : IsEllipticFunctionField k F) :
    Infinite (Divisor.degreeClass hF).ker ↔ {P : Place k F | P.degree = 1}.Infinite := by
  obtain ⟨P₀, hP₀⟩ := he.exists_place_degree_eq_one hF hex
  rw [← Set.infinite_coe_iff]
  exact (Place.degreeOneEquivDegreeZeroClassGroup hF hex he.genus_eq_one hP₀).infinite_iff.symm
theorem infinite_degreeClass_ker_of_genus_eq_one [IsAlgClosed k] (hF : IsFunctionField k F)
    (hg : genus k F = 1) : Infinite (Divisor.degreeClass hF).ker :=
  ((isEllipticFunctionField_of_genus_eq_one hF hg).infinite_degreeClass_ker_iff hF
    isIntegrallyClosedIn_of_isAlgClosed).mpr (Place.infinite_setOf_degree_eq_one hF)
namespace Place
variable {P₀ : Place k F}
theorem degreeOneEquivDegreeZeroClassGroup_add_eq_iff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) (hP₀ : P₀.degree = 1)
    (P Q R : {P : Place k F // P.degree = 1}) :
    degreeOneEquivDegreeZeroClassGroup hF hex hg hP₀ P +
        degreeOneEquivDegreeZeroClassGroup hF hex hg hP₀ Q =
      degreeOneEquivDegreeZeroClassGroup hF hex hg hP₀ R ↔
      (Place.orderSystem hF).LinearlyEquivalent
        (WeilDivisor.ofPoint P.1 + WeilDivisor.ofPoint Q.1)
        (WeilDivisor.ofPoint R.1 + WeilDivisor.ofPoint P₀) := by
  rw [Subtype.ext_iff, AddMemClass.coe_add, val_degreeOneEquivDegreeZeroClassGroup_apply,
    val_degreeOneEquivDegreeZeroClassGroup_apply, val_degreeOneEquivDegreeZeroClassGroup_apply,
    ← map_add, WeilDivisor.OrderSystem.divisorClass_eq_iff,
    WeilDivisor.OrderSystem.linearlyEquivalent_iff,
    WeilDivisor.OrderSystem.linearlyEquivalent_iff]
  have hdiff : WeilDivisor.pointDifference P.1 P₀ + WeilDivisor.pointDifference Q.1 P₀ -
      WeilDivisor.pointDifference R.1 P₀ =
      WeilDivisor.ofPoint P.1 + WeilDivisor.ofPoint Q.1 -
        (WeilDivisor.ofPoint R.1 + WeilDivisor.ofPoint P₀) := by
    rw [WeilDivisor.pointDifference, WeilDivisor.pointDifference, WeilDivisor.pointDifference]
    abel
  rw [hdiff]
noncomputable abbrev degreeOneAddCommGroup (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) (hP₀ : P₀.degree = 1) :
    AddCommGroup {P : Place k F // P.degree = 1} :=
  (degreeOneEquivDegreeZeroClassGroup hF hex hg hP₀).addCommGroup
noncomputable def degreeOneAddEquivDegreeZeroClassGroup (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) (hP₀ : P₀.degree = 1) :
    letI := degreeOneAddCommGroup hF hex hg hP₀
    {P : Place k F // P.degree = 1} ≃+ (Divisor.degreeClass hF).ker :=
  (degreeOneEquivDegreeZeroClassGroup hF hex hg hP₀).addEquiv
@[simp]
theorem degreeOneAddEquivDegreeZeroClassGroup_apply (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) (hP₀ : P₀.degree = 1)
    (P : {P : Place k F // P.degree = 1}) :
    degreeOneAddEquivDegreeZeroClassGroup hF hex hg hP₀ P =
      degreeOneEquivDegreeZeroClassGroup hF hex hg hP₀ P := by
  rw [degreeOneAddEquivDegreeZeroClassGroup]
  exact Equiv.addEquiv_apply _ P
@[simp]
theorem degreeOneAddCommGroup_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) (hP₀ : P₀.degree = 1) :
    letI := degreeOneAddCommGroup hF hex hg hP₀
    (0 : {P : Place k F // P.degree = 1}) = ⟨P₀, hP₀⟩ := by
  let := degreeOneAddCommGroup hF hex hg hP₀
  apply (degreeOneAddEquivDegreeZeroClassGroup hF hex hg hP₀).injective
  rw [map_zero, degreeOneAddEquivDegreeZeroClassGroup_apply,
    degreeOneEquivDegreeZeroClassGroup_base]
theorem degreeOneAddCommGroup_add_eq_iff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) (hP₀ : P₀.degree = 1)
    (P Q R : {P : Place k F // P.degree = 1}) :
    letI := degreeOneAddCommGroup hF hex hg hP₀
    P + Q = R ↔ (Place.orderSystem hF).LinearlyEquivalent
      (WeilDivisor.ofPoint P.1 + WeilDivisor.ofPoint Q.1)
      (WeilDivisor.ofPoint R.1 + WeilDivisor.ofPoint P₀) := by
  let := degreeOneAddCommGroup hF hex hg hP₀
  rw [← (degreeOneAddEquivDegreeZeroClassGroup hF hex hg hP₀).injective.eq_iff, map_add,
    degreeOneAddEquivDegreeZeroClassGroup_apply, degreeOneAddEquivDegreeZeroClassGroup_apply,
    degreeOneAddEquivDegreeZeroClassGroup_apply,
    degreeOneEquivDegreeZeroClassGroup_add_eq_iff]
end Place
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
section
section
open Polynomial TauCeti AlgebraicGeometry IsDedekindDomain
open scoped Polynomial.Bivariate RatFunc
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
section PoleOrder
open scoped Classical in
private theorem infinityPlace_algebraMap_mul_mk_Y {q : F[X]} (hq : q ≠ 0) :
    W.infinityPlace (algebraMap F[X] W.FunctionField q *
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)) =
      WithZero.exp (2 * (q.natDegree : ℤ) + 3) := by
  rw [map_mul, infinityPlace_algebraMap_polynomial W hq, infinityPlace.mk_Y, ← WithZero.exp_add]
open scoped Classical in
private theorem infinityPlace_add_mul_mk_Y_le_exp_iff (p q : F[X]) (n : ℕ) :
    W.infinityPlace (algebraMap F[X] W.FunctionField p + algebraMap F[X] W.FunctionField q *
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)) ≤
        WithZero.exp (n : ℤ) ↔
      2 * p.natDegree ≤ n ∧ (q = 0 ∨ 2 * q.natDegree + 3 ≤ n) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rcases eq_or_ne p 0 with rfl | hp
    · simp
    · simp only [map_zero, zero_mul, add_zero, infinityPlace_algebraMap_polynomial W hp,
        WithZero.exp_le_exp, true_or, and_true]
      omega
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [map_zero, zero_add, infinityPlace_algebraMap_mul_mk_Y W hq, WithZero.exp_le_exp,
      natDegree_zero, mul_zero, zero_le, hq, false_or, true_and]
    omega
  rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) W.FunctionField p,
    IsScalarTower.algebraMap_apply F[X] (RatFunc F) W.FunctionField q,
    val_add_mul_mk_Y W.infinityPlace (one_lt_infinityPlace_X W),
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, max_le_iff,
    infinityPlace_algebraMap_polynomial W hp, infinityPlace_algebraMap_mul_mk_Y W hq,
    WithZero.exp_le_exp, WithZero.exp_le_exp]
  simp only [hq, false_or]
  omega
end PoleOrder
private noncomputable def addMulMkY (a b : ℕ) :
    degreeLT F a × degreeLT F b →ₗ[F] W.FunctionField :=
  (((Algebra.linearMap F[X] W.FunctionField).restrictScalars F).comp
      (degreeLT F a).subtype).coprod
    ((LinearMap.mulRight F (algebraMap W.CoordinateRing W.FunctionField
        (CoordinateRing.mk W Y))).comp
      (((Algebra.linearMap F[X] W.FunctionField).restrictScalars F).comp (degreeLT F b).subtype))
private theorem addMulMkY_apply (a b : ℕ) (pq : degreeLT F a × degreeLT F b) :
    addMulMkY W a b pq = algebraMap F[X] W.FunctionField pq.1 +
      algebraMap F[X] W.FunctionField pq.2 *
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) :=
  (rfl)
private theorem algebraMap_smul_one_add_smul_mk_Y (p q : F[X]) :
    algebraMap W.CoordinateRing W.FunctionField (p • 1 + q • CoordinateRing.mk W Y) =
      algebraMap F[X] W.FunctionField p + algebraMap F[X] W.FunctionField q *
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) := by
  rw [map_add, algebraMap_smul_eq_mul, algebraMap_smul_eq_mul, map_one, mul_one]
private theorem addMulMkY_injective (a b : ℕ) : Function.Injective (addMulMkY W a b) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ h
  rw [addMulMkY_apply, ← algebraMap_smul_one_add_smul_mk_Y] at h
  obtain ⟨rfl, rfl⟩ := CoordinateRing.smul_basis_eq_zero
    ((map_eq_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mp h)
  rfl
section RiemannRochSpace
variable [W.IsElliptic]
theorem mem_riemannRochSpace_natCast_zsmul_ofPoint_infinity_iff {n : ℕ} {f : W.FunctionField} :
    f ∈ riemannRochSpace ((n : ℤ) • WeilDivisor.ofPoint (Place.infinity W)) ↔
      ∃ p q : F[X], 2 * p.natDegree ≤ n ∧ (q = 0 ∨ 2 * q.natDegree + 3 ≤ n) ∧
        algebraMap F[X] W.FunctionField p + algebraMap F[X] W.FunctionField q *
          algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) = f := by
  rw [mem_riemannRochSpace_iff]
  constructor
  · intro hf
    have haff (𝔭 : HeightOneSpectrum W.CoordinateRing) : 𝔭.valuation W.FunctionField f ≤ 1 := by
      have h := hf (Place.ofPrime F W.FunctionField 𝔭)
      rwa [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne
        (Place.infinity_ne_ofPrime 𝔭).symm, mul_zero, WithZero.exp_zero,
        Place.valuation_ofPrime] at h
    obtain ⟨r, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one W.FunctionField f haff
    obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq r
    have hr := algebraMap_smul_one_add_smul_mk_Y W p q
    have h := hf (Place.infinity W)
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one, Place.valuation_infinity,
      hr, infinityPlace_add_mul_mk_Y_le_exp_iff] at h
    exact ⟨p, q, h.1, h.2, hr.symm⟩
  · rintro ⟨p, q, hp, hq, rfl⟩ P
    rcases Place.eq_infinity_or_existsUnique_eq_ofPrime P with rfl | ⟨𝔭, rfl, -⟩
    · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
        Place.valuation_infinity, infinityPlace_add_mul_mk_Y_le_exp_iff]
      exact ⟨hp, hq⟩
    · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne
        (Place.infinity_ne_ofPrime 𝔭).symm, mul_zero, WithZero.exp_zero,
        ← (Place.ofPrime F W.FunctionField 𝔭).mem_integers_iff,
        ← algebraMap_smul_one_add_smul_mk_Y]
      exact Place.algebraMap_mem_integers_ofPrime F W.FunctionField 𝔭 _
private theorem riemannRochSpace_eq_range_addMulMkY (n : ℕ) :
    riemannRochSpace ((n : ℤ) • WeilDivisor.ofPoint (Place.infinity W)) =
      LinearMap.range (addMulMkY W (n / 2 + 1) ((n - 1) / 2)) := by
  have hdeg (p : F[X]) (m : ℕ) : p ∈ degreeLT F m ↔ p = 0 ∨ p.natDegree < m := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hp]
      simp [hp]
  ext f
  rw [mem_riemannRochSpace_natCast_zsmul_ofPoint_infinity_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    refine ⟨(⟨p, (hdeg p _).mpr (Or.inr (by omega))⟩, ⟨q, (hdeg q _).mpr ?_⟩), rfl⟩
    exact hq.imp id (fun hq ↦ by omega)
  · rintro ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, rfl⟩
    refine ⟨p, q, ?_, ((hdeg q _).mp hq).imp id (fun hq ↦ by omega), rfl⟩
    rcases (hdeg p _).mp hp with rfl | hp
    · simp
    · omega
private theorem dim_natCast_zsmul_ofPoint_infinity_eq_add (n : ℕ) :
    Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint (Place.infinity W)) = n / 2 + 1 + (n - 1) / 2 := by
  rw [Divisor.dim_def, riemannRochSpace_eq_range_addMulMkY,
    LinearMap.finrank_range_of_inj (addMulMkY_injective W _ _),
    Module.finrank_eq_card_basis (degreeLT.basisProd F _ _), Fintype.card_fin]
theorem dim_natCast_zsmul_ofPoint_infinity {n : ℕ} (hn : 1 ≤ n) :
    Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint (Place.infinity W)) = n := by
  rw [dim_natCast_zsmul_ofPoint_infinity_eq_add]
  omega
theorem isIntegrallyClosedIn_functionField : IsIntegrallyClosedIn F W.FunctionField := by
  rw [isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one,
    ← Divisor.dim_zero W.isFunctionField]
  simpa using dim_natCast_zsmul_ofPoint_infinity_eq_add W 0
@[simp]
theorem genus_functionField : genus F W.FunctionField = 1 := by
  obtain ⟨c, hc⟩ := exists_forall_dim_eq_degree_add_one_sub_genus W.isFunctionField
    (isIntegrallyClosedIn_functionField W)
  have h := hc (((max c 1).toNat : ℤ) • WeilDivisor.ofPoint (Place.infinity W))
    (by simp [Divisor.degree_zsmul])
  rw [dim_natCast_zsmul_ofPoint_infinity W (by omega), Divisor.degree_zsmul,
    Divisor.degree_ofPoint, Place.degree_infinity] at h
  omega
theorem isEllipticFunctionField : IsEllipticFunctionField F W.FunctionField :=
  (isEllipticFunctionField_iff_genus_eq_one_and_exists_place_degree_eq_one W.isFunctionField
    (isIntegrallyClosedIn_functionField W)).mpr
    ⟨genus_functionField W, Place.infinity W, Place.degree_infinity⟩
end RiemannRochSpace
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability
section
section
namespace TauCeti
namespace Isogeny
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
noncomputable def separableDegree (φ : Isogeny W₁ W₂) : ℕ :=
  Field.finSepDegree φ.fieldPullback.fieldRange W₁.FunctionField
noncomputable def inseparableDegree (φ : Isogeny W₁ W₂) : ℕ :=
  Field.finInsepDegree φ.fieldPullback.fieldRange W₁.FunctionField
theorem separableDegree_def (φ : Isogeny W₁ W₂) :
    φ.separableDegree = Field.finSepDegree φ.fieldPullback.fieldRange W₁.FunctionField := (rfl)
theorem inseparableDegree_def (φ : Isogeny W₁ W₂) :
    φ.inseparableDegree = Field.finInsepDegree φ.fieldPullback.fieldRange W₁.FunctionField := (rfl)
theorem separableDegree_eq_finSepDegree (φ : Isogeny W₁ W₂)
    [Algebra W₂.FunctionField W₁.FunctionField]
    (h : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z) :
    φ.separableDegree = Field.finSepDegree W₂.FunctionField W₁.FunctionField :=
  (φ.separableDegree_def).trans (φ.fieldPullback.finSepDegree_fieldRange h)
theorem inseparableDegree_eq_finInsepDegree (φ : Isogeny W₁ W₂)
    [Algebra W₂.FunctionField W₁.FunctionField]
    (h : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z) :
    φ.inseparableDegree = Field.finInsepDegree W₂.FunctionField W₁.FunctionField :=
  (φ.inseparableDegree_def).trans (φ.fieldPullback.finInsepDegree_fieldRange h)
theorem isSeparable_functionField (φ : Isogeny W₁ W₂)
    [Algebra W₂.FunctionField W₁.FunctionField]
    (h : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    Algebra.IsSeparable W₂.FunctionField W₁.FunctionField :=
  φ.fieldPullback.isSeparable_of_fieldRange h
@[simp]
theorem separableDegree_mul_inseparableDegree (φ : Isogeny W₁ W₂) :
    φ.separableDegree * φ.inseparableDegree = φ.degree :=
  (Field.finSepDegree_mul_finInsepDegree _ _).trans φ.degree_def.symm
theorem separableDegree_pos (φ : Isogeny W₁ W₂) : 0 < φ.separableDegree := by
  simpa [separableDegree_def] using
    NeZero.pos (Field.finSepDegree φ.fieldPullback.fieldRange W₁.FunctionField)
theorem inseparableDegree_pos (φ : Isogeny W₁ W₂) : 0 < φ.inseparableDegree := by
  simpa [inseparableDegree_def] using
    NeZero.pos (Field.finInsepDegree φ.fieldPullback.fieldRange W₁.FunctionField)
@[simp]
theorem separableDegree_ne_zero (φ : Isogeny W₁ W₂) : φ.separableDegree ≠ 0 :=
  φ.separableDegree_pos.ne'
@[simp]
theorem inseparableDegree_ne_zero (φ : Isogeny W₁ W₂) : φ.inseparableDegree ≠ 0 :=
  φ.inseparableDegree_pos.ne'
@[simp]
theorem separableDegree_id (W : WeierstrassCurve.Affine F) : (id W).separableDegree = 1 := by
  have h : (id W).separableDegree * (id W).inseparableDegree = 1 :=
    ((id W).separableDegree_mul_inseparableDegree.trans (degree_id W))
  exact Nat.eq_one_of_mul_eq_one_right h
@[simp]
theorem inseparableDegree_id (W : WeierstrassCurve.Affine F) : (id W).inseparableDegree = 1 := by
  have h : (id W).separableDegree * (id W).inseparableDegree = 1 :=
    ((id W).separableDegree_mul_inseparableDegree.trans (degree_id W))
  exact Nat.eq_one_of_mul_eq_one_left h
@[simp]
theorem separableDegree_eq_degree_of_isSeparable (φ : Isogeny W₁ W₂)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    φ.separableDegree = φ.degree := by
  rw [separableDegree_def, degree_def, Field.finSepDegree_eq_finrank_of_isSeparable]
@[simp]
theorem inseparableDegree_eq_one_of_isSeparable (φ : Isogeny W₁ W₂)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    φ.inseparableDegree = 1 := by
  rw [inseparableDegree_def, Algebra.IsSeparable.finInsepDegree_eq]
@[simp]
theorem separableDegree_eq_one_of_isPurelyInseparable (φ : Isogeny W₁ W₂)
    [IsPurelyInseparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    φ.separableDegree = 1 := by
  rw [separableDegree_def, IsPurelyInseparable.finSepDegree_eq_one]
@[simp]
theorem inseparableDegree_eq_degree_of_isPurelyInseparable (φ : Isogeny W₁ W₂)
    [IsPurelyInseparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    φ.inseparableDegree = φ.degree := by
  rw [inseparableDegree_def, degree_def, IsPurelyInseparable.finInsepDegree_eq]
theorem separableDegree_eq_one_iff_isPurelyInseparable (φ : Isogeny W₁ W₂) :
    φ.separableDegree = 1 ↔
      IsPurelyInseparable φ.fieldPullback.fieldRange W₁.FunctionField :=
  φ.separableDegree_def ▸ (isPurelyInseparable_iff_finSepDegree_eq_one _ _).symm
theorem inseparableDegree_eq_one_iff_isSeparable (φ : Isogeny W₁ W₂) :
    φ.inseparableDegree = 1 ↔
      Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField :=
  φ.inseparableDegree_def ▸ (isSeparable_iff_finInsepDegree_eq_one _ _).symm
theorem separableDegree_eq_degree_iff_isSeparable (φ : Isogeny W₁ W₂) :
    φ.separableDegree = φ.degree ↔
      Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField := by
  rw [separableDegree_def, degree_def]
  exact Field.finSepDegree_eq_finrank_iff _ _
variable {W₃ : WeierstrassCurve.Affine F}
@[simp]
theorem separableDegree_comp (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    (ψ.comp φ).separableDegree = ψ.separableDegree * φ.separableDegree := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  let _ := ψ.fieldPullback.toRingHom.toAlgebra
  let _ := (ψ.comp φ).fieldPullback.toRingHom.toAlgebra
  have : IsScalarTower W₃.FunctionField W₂.FunctionField W₁.FunctionField :=
    isScalarTower_fieldPullback ψ φ
  have hφ : ∀ z, algebraMap _ _ z = φ.fieldPullback z :=
    φ.fieldPullback.algebraMap_toAlgebra_apply
  have hψ : ∀ z, algebraMap _ _ z = ψ.fieldPullback z :=
    ψ.fieldPullback.algebraMap_toAlgebra_apply
  have hc : ∀ z, algebraMap _ _ z = (ψ.comp φ).fieldPullback z :=
    (ψ.comp φ).fieldPullback.algebraMap_toAlgebra_apply
  have _ := φ.fieldPullback.finiteDimensional_of_fieldRange hφ
  rw [(ψ.comp φ).separableDegree_eq_finSepDegree hc, ψ.separableDegree_eq_finSepDegree hψ,
    φ.separableDegree_eq_finSepDegree hφ]
  exact (Field.finSepDegree_mul_finSepDegree_of_isAlgebraic W₃.FunctionField W₂.FunctionField
    W₁.FunctionField).symm
@[simp]
theorem inseparableDegree_comp (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    (ψ.comp φ).inseparableDegree = ψ.inseparableDegree * φ.inseparableDegree := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  let _ := ψ.fieldPullback.toRingHom.toAlgebra
  let _ := (ψ.comp φ).fieldPullback.toRingHom.toAlgebra
  have : IsScalarTower W₃.FunctionField W₂.FunctionField W₁.FunctionField :=
    isScalarTower_fieldPullback ψ φ
  have hφ : ∀ z, algebraMap _ _ z = φ.fieldPullback z :=
    φ.fieldPullback.algebraMap_toAlgebra_apply
  have hψ : ∀ z, algebraMap _ _ z = ψ.fieldPullback z :=
    ψ.fieldPullback.algebraMap_toAlgebra_apply
  have hc : ∀ z, algebraMap _ _ z = (ψ.comp φ).fieldPullback z :=
    (ψ.comp φ).fieldPullback.algebraMap_toAlgebra_apply
  have _ := ψ.fieldPullback.finiteDimensional_of_fieldRange hψ
  rw [(ψ.comp φ).inseparableDegree_eq_finInsepDegree hc,
    ψ.inseparableDegree_eq_finInsepDegree hψ, φ.inseparableDegree_eq_finInsepDegree hφ]
  exact (Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic W₃.FunctionField
    W₂.FunctionField W₁.FunctionField).symm
@[simp]
theorem isSeparable_comp_iff (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    Algebra.IsSeparable (ψ.comp φ).fieldPullback.fieldRange W₁.FunctionField ↔
      Algebra.IsSeparable ψ.fieldPullback.fieldRange W₂.FunctionField ∧
        Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField := by
  rw [← inseparableDegree_eq_one_iff_isSeparable,
    ← inseparableDegree_eq_one_iff_isSeparable,
    ← inseparableDegree_eq_one_iff_isSeparable, inseparableDegree_comp, mul_eq_one]
theorem isSeparable_comp (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂)
    [Algebra.IsSeparable ψ.fieldPullback.fieldRange W₂.FunctionField]
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    Algebra.IsSeparable (ψ.comp φ).fieldPullback.fieldRange W₁.FunctionField :=
  (isSeparable_comp_iff ψ φ).2 ⟨inferInstance, inferInstance⟩
end Isogeny
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Differential.LocalComponent
section
section
open scoped WithZero
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
noncomputable def repartitionDualComponent (ω : Module.Dual k ↥(repartitionSpace k F))
    (P : Place k F) : Module.Dual k F :=
  ω ∘ₗ singleRepartition P
@[simp]
theorem repartitionDualComponent_apply (ω : Module.Dual k ↥(repartitionSpace k F))
    (P : Place k F) (x : F) :
    repartitionDualComponent ω P x = ω (singleRepartition P x) :=
  (rfl)
theorem repartitionDualComponent_repartitionDualMul (hF : IsFunctionField k F) (f : F)
    (ω : Module.Dual k ↥(repartitionSpace k F)) (P : Place k F) (x : F) :
    repartitionDualComponent (repartitionDualMul hF f ω) P x =
      repartitionDualComponent ω P (f * x) := by
  simp
theorem repartitionDualComponent_repartitionDualMul_algebraMap (hF : IsFunctionField k F) (c : k)
    (ω : Module.Dual k ↥(repartitionSpace k F)) (P : Place k F) (x : F) :
    repartitionDualComponent (repartitionDualMul hF (algebraMap k F c) ω) P x =
      c • repartitionDualComponent ω P x := by
  rw [repartitionDualComponent_repartitionDualMul, ← Algebra.smul_def, map_smul]
theorem repartitionDualComponent_apply_eq_zero_of_le {D : Divisor k F}
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ∈ weilDifferentialFiltration D)
    (P : Place k F) {x : F} (hx : P.valuation x ≤ WithZero.exp (D.coeff P)) :
    repartitionDualComponent ω P x = 0 :=
  weilDifferentialFiltration_apply_eq_zero_of_mem_adeleFiltration hω _
    (singleRepartition_mem_adeleFiltration_iff.mpr hx)
private theorem exists_finset_repartitionDualComponent {D : Divisor k F}
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ∈ weilDifferentialFiltration D)
    (a : ↥(repartitionSpace k F)) :
    ∃ s : Finset (Place k F),
      (Function.support fun P ↦ repartitionDualComponent ω P ((a : Place k F → F) P)) ⊆ s ∧
        ω a = ∑ P ∈ s, repartitionDualComponent ω P ((a : Place k F → F) P) := by
  classical
  obtain ⟨E, hE⟩ := exists_mem_adeleFiltration a.2
  have hbound : ∀ P ∉ (E - D).support,
      P.valuation ((a : Place k F → F) P) ≤ WithZero.exp (D.coeff P) := by
    intro P hP
    have hPD : E.coeff P = D.coeff P := by
      have h0 : (E - D).coeff P = 0 := by
        by_contra hne
        exact hP (WeilDivisor.mem_support_iff.mpr hne)
      rw [WeilDivisor.coeff_sub] at h0
      omega
    exact hPD ▸ mem_adeleFiltration_iff.mp hE P
  refine ⟨(E - D).support, Function.support_subset_iff'.mpr fun P hP ↦
    repartitionDualComponent_apply_eq_zero_of_le hω P (hbound P hP), ?_⟩
  have hsub : ((a - ∑ P ∈ (E - D).support, singleRepartition P ((a : Place k F → F) P) :
      ↥(repartitionSpace k F)) : Place k F → F) ∈ adeleFiltration D := by
    refine mem_adeleFiltration_iff.mpr fun Q ↦ ?_
    have hcoe : ((a - ∑ P ∈ (E - D).support, singleRepartition P ((a : Place k F → F) P) :
        ↥(repartitionSpace k F)) : Place k F → F) Q =
        if Q ∈ (E - D).support then 0 else (a : Place k F → F) Q := by
      rw [Submodule.coe_sub, Pi.sub_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      split_ifs with h
      · rw [Finset.sum_eq_single_of_mem Q h fun P _ hP ↦ singleRepartition_of_ne (Ne.symm hP) _,
          singleRepartition_self, sub_self]
      · rw [Finset.sum_eq_zero fun P hP ↦ singleRepartition_of_ne (by rintro rfl; exact h hP) _,
          sub_zero]
    rw [hcoe]
    split_ifs with h
    · simp
    · exact hbound Q h
  have hzero := weilDifferentialFiltration_apply_eq_zero_of_mem_adeleFiltration hω _ hsub
  rw [map_sub, map_sum, sub_eq_zero] at hzero
  simpa using hzero
theorem finite_support_repartitionDualComponent_apply
    {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hω : ω ∈ weilDifferentialSpace k F) (a : ↥(repartitionSpace k F)) :
    (Function.support fun P ↦ repartitionDualComponent ω P ((a : Place k F → F) P)).Finite := by
  obtain ⟨D, hD⟩ := mem_weilDifferentialSpace_iff.mp hω
  obtain ⟨s, hs, -⟩ := exists_finset_repartitionDualComponent hD a
  exact s.finite_toSet.subset hs
theorem apply_eq_finsum_repartitionDualComponent {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hω : ω ∈ weilDifferentialSpace k F) (a : ↥(repartitionSpace k F)) :
    ω a = ∑ᶠ P : Place k F, repartitionDualComponent ω P ((a : Place k F → F) P) := by
  obtain ⟨D, hD⟩ := mem_weilDifferentialSpace_iff.mp hω
  obtain ⟨s, hs, hsum⟩ := exists_finset_repartitionDualComponent hD a
  rw [hsum, finsum_eq_sum_of_support_subset _ hs]
theorem mem_weilDifferentialFiltration_iff_repartitionDualComponent_eq_zero
    {D : Divisor k F} {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hω : ω ∈ weilDifferentialSpace k F) :
    ω ∈ weilDifferentialFiltration D ↔
      ∀ (P : Place k F) (x : F), P.valuation x ≤ WithZero.exp (D.coeff P) →
        repartitionDualComponent ω P x = 0 := by
  refine ⟨fun h P x hx ↦ repartitionDualComponent_apply_eq_zero_of_le h P hx, fun h ↦ ?_⟩
  obtain ⟨E, hE⟩ := mem_weilDifferentialSpace_iff.mp hω
  refine mem_weilDifferentialFiltration_of_apply_eq_zero (fun a ha ↦ ?_) (fun a ha ↦
    weilDifferentialFiltration_apply_eq_zero_of_mem_diagonalRepartitions hE a ha)
  rw [apply_eq_finsum_repartitionDualComponent hω a,
    finsum_congr fun P ↦ h P _ (mem_adeleFiltration_iff.mp ha P), finsum_zero]
theorem finsum_repartitionDualComponent_eq_zero (hF : IsFunctionField k F)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ∈ weilDifferentialSpace k F) (x : F) :
    ∑ᶠ P : Place k F, repartitionDualComponent ω P x = 0 := by
  obtain ⟨D, hD⟩ := mem_weilDifferentialSpace_iff.mp hω
  have hx : Function.const (Place k F) x ∈ repartitionSpace k F := const_mem_repartitionSpace hF x
  have hsum := apply_eq_finsum_repartitionDualComponent hω ⟨_, hx⟩
  rw [weilDifferentialFiltration_apply_eq_zero_of_mem_diagonalRepartitions hD _
    (const_mem_diagonalRepartitions x)] at hsum
  exact hsum.symm
theorem eq_zero_iff_repartitionDualComponent_eq_zero
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ∈ weilDifferentialSpace k F) :
    ω = 0 ↔ ∀ P : Place k F, repartitionDualComponent ω P = 0 := by
  refine ⟨fun h P ↦ by subst h; ext x; simp, fun h ↦ LinearMap.ext fun a ↦ ?_⟩
  rw [LinearMap.zero_apply, apply_eq_finsum_repartitionDualComponent hω a]
  simp only [h, LinearMap.zero_apply, finsum_zero]
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Differential.LocalOrder
section
section
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
theorem isGreatest_weilDifferentialOrder (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) (P : Place k F) :
    IsGreatest {m : ℤ | ∀ z : F, P.valuation z ≤ WithZero.exp m →
        repartitionDualComponent ω P z = 0} (weilDifferentialOrder hF hex hmem hω P) := by
  have hW := isGreatest_weilDifferentialDivisor hF hex hmem hω
  constructor
  · intro z hz
    exact repartitionDualComponent_apply_eq_zero_of_le hW.1 P
      (by rwa [coeff_weilDifferentialDivisor])
  · intro m hm
    set W := weilDifferentialDivisor hF hex hmem hω
    set D : Divisor k F := W + (m - W.coeff P) • WeilDivisor.ofPoint P with hDdef
    have hDP : D.coeff P = m := by
      rw [hDdef, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_self, mul_one]
      ring
    have hDQ : ∀ Q : Place k F, Q ≠ P → D.coeff Q = W.coeff Q := fun Q hQ ↦ by
      rw [hDdef, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, add_zero]
    have hmemD : ω ∈ weilDifferentialFiltration D := by
      rw [mem_weilDifferentialFiltration_iff_repartitionDualComponent_eq_zero hmem]
      intro Q z hz
      rcases eq_or_ne Q P with rfl | hQ
      · exact hm z (hDP ▸ hz)
      · exact repartitionDualComponent_apply_eq_zero_of_le hW.1 Q (by rwa [hDQ Q hQ] at hz)
    have hle := WeilDivisor.coeff_le_coeff (hW.2 hmemD) P
    rw [hDP] at hle
    rwa [← coeff_weilDifferentialDivisor hF hex hmem hω]
theorem le_weilDifferentialOrder_iff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) (P : Place k F) (m : ℤ) :
    m ≤ weilDifferentialOrder hF hex hmem hω P ↔
      ∀ z : F, P.valuation z ≤ WithZero.exp m → repartitionDualComponent ω P z = 0 := by
  refine ⟨fun hm z hz ↦ (isGreatest_weilDifferentialOrder hF hex hmem hω P).1 z
    (hz.trans (WithZero.exp_le_exp.mpr hm)),
    fun hm ↦ (isGreatest_weilDifferentialOrder hF hex hmem hω P).2 hm⟩
theorem repartitionDualComponent_uniformizer_zpow_ne_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) {P : Place k F} (hdeg : P.degree = 1)
    {t : F} (ht : P.valuation.IsUniformizer t) :
    repartitionDualComponent ω P (t ^ (-weilDifferentialOrder hF hex hmem hω P - 1)) ≠ 0 := by
  set r := weilDifferentialOrder hF hex hmem hω P
  have hordt : P.ord t = 1 := (P.isUniformizer_iff_ord_eq_one).mp ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [Place.ord_zero] at hordt
    exact absurd hordt (by norm_num)
  have htn0 : t ^ (-r - 1) ≠ 0 := zpow_ne_zero _ ht0
  have hordtn : P.ord (t ^ (-r - 1)) = -r - 1 := by rw [Place.ord_zpow, hordt, mul_one]
  have hnot : ¬ ∀ z : F, P.valuation z ≤ WithZero.exp (r + 1) →
      repartitionDualComponent ω P z = 0 := fun h ↦ by
    have := (isGreatest_weilDifferentialOrder hF hex hmem hω P).2 h
    omega
  push Not at hnot
  obtain ⟨z, hz, hz0⟩ := hnot
  have hzne : z ≠ 0 := by
    rintro rfl
    exact hz0 (map_zero _)
  have hzord : -(r + 1) ≤ P.ord z := by
    rw [P.valuation_eq_exp_neg_ord hzne, WithZero.exp_le_exp] at hz
    omega
  have hint : z * (t ^ (-r - 1))⁻¹ ∈ P.integers := by
    rw [Place.mem_integers_iff_ord_nonneg, P.ord_mul hzne (inv_ne_zero htn0), Place.ord_inv,
      hordtn]
    omega
  obtain ⟨c, hc⟩ := (Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one P).mp hdeg _ hint
  set u := z * (t ^ (-r - 1))⁻¹ - algebraMap k F c with hu
  have hfactor : z - algebraMap k F c * t ^ (-r - 1) = u * t ^ (-r - 1) := by
    rw [hu, sub_mul, mul_assoc, inv_mul_cancel₀ htn0, mul_one]
  have hkey : P.valuation (z - algebraMap k F c * t ^ (-r - 1)) ≤ WithZero.exp r := by
    rcases eq_or_ne u 0 with hu0 | hu0
    · rw [hfactor, hu0, zero_mul, map_zero]
      exact zero_le
    · have hw0 : z - algebraMap k F c * t ^ (-r - 1) ≠ 0 := by
        rw [hfactor]
        exact mul_ne_zero hu0 htn0
      have hordu : 0 < P.ord u := (P.valuation_lt_one_iff_ord_pos hu0).mp hc
      have hordw : P.ord (z - algebraMap k F c * t ^ (-r - 1)) = P.ord u + (-r - 1) := by
        rw [hfactor, P.ord_mul hu0 htn0, hordtn]
      rw [P.valuation_eq_exp_neg_ord hw0, WithZero.exp_le_exp, hordw]
      omega
  have hvanish := (isGreatest_weilDifferentialOrder hF hex hmem hω P).1 _ hkey
  have hsmul : algebraMap k F c * t ^ (-r - 1) = c • t ^ (-r - 1) := (Algebra.smul_def c _).symm
  rw [map_sub, hsmul, map_smul, sub_eq_zero] at hvanish
  intro hzero
  rw [hzero, smul_zero] at hvanish
  exact hz0 hvanish
end TauCeti
end
end

-- TauCeti.RingTheory.DedekindDomain.Different.Basic
section
section
open Module
open scoped nonZeroDivisors
namespace TauCeti
section Multiplicity
noncomputable local instance instLiftalgebraAt719L5 (R0 : Type*) [CommRing R0] (K0 : Type*) [Field K0]
    [Algebra R0 K0] [FaithfulSMul R0 K0] : Algebra (FractionRing R0) K0 :=
  FractionRing.liftAlgebra R0 K0
noncomputable local instance instIsscalartower_liftalgebraAt719L5 (R0 : Type*) [CommRing R0] (K0 : Type*) [Field K0]
    [Algebra R0 K0] [FaithfulSMul R0 K0] : IsScalarTower R0 (FractionRing R0) K0 :=
  FractionRing.isScalarTower_liftAlgebra R0 K0
variable (A : Type*) {B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable [IsDedekindDomain A] [IsDedekindDomain B] [Module.IsTorsionFree A B] [Module.Finite A B]
variable [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
theorem pow_dvd_differentIdeal_iff_le_multiplicity {P : Ideal B} [P.IsPrime] (hP : P ≠ ⊥)
    {n : ℕ} : P ^ n ∣ differentIdeal A B ↔ n ≤ multiplicity P (differentIdeal A B) :=
  (FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hP ‹_›)
    differentIdeal_ne_bot).pow_dvd_iff_le_multiplicity
theorem ramificationIdx_sub_one_le_multiplicity_differentIdeal {p : Ideal A} [p.IsMaximal]
    (hp : p ≠ ⊥) (P : Ideal B) [P.IsPrime] [P.LiesOver p] :
    P.ramificationIdx A - 1 ≤ multiplicity P (differentIdeal A B) := by
  rw [← pow_dvd_differentIdeal_iff_le_multiplicity A (Ideal.ne_bot_of_liesOver_of_ne_bot hp P),
    ← Ideal.ramificationIdx'_eq_ramificationIdx p P hp]
  exact pow_sub_one_dvd_differentIdeal A P _ hp
    (Ideal.dvd_iff_le.mpr (Ideal.le_pow_ramificationIdx' (p := p) (P := P)))
end Multiplicity
universe uR uS uK uL
variable {R : Type uR} {S : Type uS} {K : Type uK} {L : Type uL}
variable [CommRing R] [CommRing S] [Field K] [Field L]
variable [Algebra R S] [Algebra R K] [Algebra K L] [Algebra R L] [Algebra S L]
variable [IsScalarTower R K L] [IsScalarTower R S L]
variable [IsDomain R]
variable [IsFractionRing R K] [IsFractionRing S L]
variable [IsIntegrallyClosed R] [IsIntegralClosure S R L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
namespace FractionalIdeal
@[simp]
theorem coe_dual_one_of_isDomain [IsDomain S] :
    (↑(FractionalIdeal.dual R K (1 : FractionalIdeal S⁰ L)) : Submodule S L) =
      Submodule.traceDual R K (1 : Submodule S L) := by
  ext x
  change x ∈ FractionalIdeal.dual R K (1 : FractionalIdeal S⁰ L) ↔ _
  have h : (1 : FractionalIdeal S⁰ L) ≠ 0 := one_ne_zero
  simp [FractionalIdeal.dual, h]
  rfl
end FractionalIdeal
theorem mem_traceDual_one_iff_forall_mem_differentIdeal [IsDedekindDomain S]
    [IsTorsionFree R S] {x : L} :
    x ∈ Submodule.traceDual R K (1 : Submodule S L) ↔
      ∀ y ∈ differentIdeal R S, x * algebraMap S L y ∈ (1 : Submodule S L) := by
  rw [← FractionalIdeal.coeToSubmodule_dual_one (A := R) (K := K),
    FractionalIdeal.mem_coeToSubmodule,
    ← inv_inv (FractionalIdeal.dual R K _),
    FractionalIdeal.mem_inv_iff (inv_ne_zero (FractionalIdeal.dual_ne_zero R K one_ne_zero)),
    ← coeIdeal_differentIdeal (A := R) (K := K) (L := L)]
  refine ⟨fun h y hy ↦ ?_, fun h w hw ↦ ?_⟩
  · exact Submodule.mem_one.mpr
      ((FractionalIdeal.mem_one_iff _).mp (h _ (FractionalIdeal.mem_coeIdeal_of_mem _ hy)))
  · obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hw
    exact (FractionalIdeal.mem_one_iff _).mpr (Submodule.mem_one.mp (h y hy))
include K L in
theorem differentIdeal_ne_bot_of_isSeparable [IsDedekindDomain S] [IsTorsionFree R S] :
    differentIdeal R S ≠ ⊥ := by
  rw [ne_eq, ← FractionalIdeal.coeIdeal_inj (K := L),
    coeIdeal_differentIdeal (K := K)]
  simp
include K in
theorem algebraMap_ne_zero_of_differentIdeal_eq_span
    [IsDedekindDomain S] [IsTorsionFree R S] {δ : S}
    (hδ : differentIdeal R S = Ideal.span {δ}) : algebraMap S L δ ≠ 0 := by
  have hδ0 : δ ≠ 0 := by
    intro h
    exact differentIdeal_ne_bot_of_isSeparable (K := K) (L := L) (by simpa [h] using hδ)
  simpa using (IsFractionRing.injective S L).ne hδ0
theorem mem_traceDual_one_iff_mul_of_differentIdeal_eq_span
    [IsDedekindDomain S] [IsTorsionFree R S] {δ : S}
    (hδ : differentIdeal R S = Ideal.span {δ}) {x : L} :
    x ∈ Submodule.traceDual R K (1 : Submodule S L) ↔
      x * algebraMap S L δ ∈ (1 : Submodule S L) := by
  rw [mem_traceDual_one_iff_forall_mem_differentIdeal, hδ]
  refine ⟨fun h ↦ h δ (Ideal.subset_span (Set.mem_singleton δ)), fun h y hy ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hy
  simpa [map_mul, mul_comm, mul_left_comm, Algebra.smul_def] using
    (1 : Submodule S L).smul_mem b h
noncomputable def equivTraceDualOfDifferentIdealEqSpan
    [IsDedekindDomain S] [IsTorsionFree R S] {δ : S}
    (hδ : differentIdeal R S = Ideal.span {δ}) :
    S ≃ₗ[S] Submodule.traceDual R K (1 : Submodule S L) := by
  have hδL := algebraMap_ne_zero_of_differentIdeal_eq_span (K := K) (L := L) hδ
  let f : S →ₗ[S] Submodule.traceDual R K (1 : Submodule S L) :=
    { toFun := fun b ↦ ⟨algebraMap S L b / algebraMap S L δ,
        (mem_traceDual_one_iff_mul_of_differentIdeal_eq_span hδ).mpr (by
          rw [div_mul_cancel₀ _ hδL]
          exact Submodule.mem_one.mpr ⟨b, rfl⟩)⟩
      map_add' := fun b c ↦ Subtype.ext (by simp [add_div])
      map_smul' := fun b c ↦ Subtype.ext (by simp [Algebra.smul_def, mul_div_assoc]) }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro b c h
    exact IsFractionRing.injective S L ((div_left_inj₀ hδL).mp
      (congrArg Subtype.val h))
  · intro x
    obtain ⟨b, hb⟩ := Submodule.mem_one.mp
      ((mem_traceDual_one_iff_mul_of_differentIdeal_eq_span hδ).mp x.property)
    exact ⟨b, Subtype.ext (by simp only [f, LinearMap.coe_mk, AddHom.coe_mk, hb,
      mul_div_cancel_right₀ _ hδL])⟩
@[simp]
theorem equivTraceDualOfDifferentIdealEqSpan_apply
    [IsDedekindDomain S] [IsTorsionFree R S] {δ : S}
    (hδ : differentIdeal R S = Ideal.span {δ}) (b : S) :
    (equivTraceDualOfDifferentIdealEqSpan (K := K) (L := L) hδ b : L) =
      algebraMap S L b / algebraMap S L δ := (rfl)
@[simp]
theorem equivTraceDualOfDifferentIdealEqSpan_symm_apply
    [IsDedekindDomain S] [IsTorsionFree R S] {δ : S}
    (hδ : differentIdeal R S = Ideal.span {δ})
    (x : Submodule.traceDual R K (1 : Submodule S L)) :
    algebraMap S L ((equivTraceDualOfDifferentIdealEqSpan (K := K) (L := L) hδ).symm x) =
      (x : L) * algebraMap S L δ := by
  have h := congrArg Subtype.val
    ((equivTraceDualOfDifferentIdealEqSpan (K := K) (L := L) hδ).apply_symm_apply x)
  rw [equivTraceDualOfDifferentIdealEqSpan_apply] at h
  exact (div_eq_iff (algebraMap_ne_zero_of_differentIdeal_eq_span (K := K) hδ)).mp h
theorem mem_differentIdeal_iff_forall_mem_traceDual [IsDedekindDomain S] [IsTorsionFree R S]
    {y : S} :
    y ∈ differentIdeal R S ↔
      ∀ x ∈ Submodule.traceDual R K (1 : Submodule S L), x * algebraMap S L y ∈
        (1 : Submodule S L) := by
  refine ⟨fun hy x hx ↦ ?_, fun h ↦ ?_⟩
  · have hmem : algebraMap S L y ∈ 1 / Submodule.traceDual R K (1 : Submodule S L) := by
      rw [← coeSubmodule_differentIdeal (A := R) (K := K)]
      exact ⟨y, hy, rfl⟩
    rw [mul_comm]
    exact Submodule.mem_div_iff_forall_mul_mem.mp hmem x hx
  · have hmem : algebraMap S L y ∈ IsLocalization.coeSubmodule L (differentIdeal R S) := by
      rw [coeSubmodule_differentIdeal (A := R) (K := K)]
      exact Submodule.mem_div_iff_forall_mul_mem.mpr fun x hx ↦ mul_comm x _ ▸ h x hx
    obtain ⟨y', hy', hyy'⟩ := hmem
    rwa [← IsFractionRing.injective S L hyy']
omit [IsDomain R] [IsFractionRing S L] [IsIntegrallyClosed R] [Algebra.IsSeparable K L] in
@[simp]
theorem apply_mem_traceDual_one_iff {σ : Gal(L/K)} {x : L} :
    σ x ∈ Submodule.traceDual R K (1 : Submodule S L) ↔
      x ∈ Submodule.traceDual R K (1 : Submodule S L) := by
  suffices h : ∀ (τ : Gal(L/K)) (z : L), z ∈ Submodule.traceDual R K (1 : Submodule S L) →
      τ z ∈ Submodule.traceDual R K (1 : Submodule S L) from
    ⟨fun hx ↦ by simpa using h σ⁻¹ _ hx, h σ x⟩
  refine fun τ z hz ↦ Submodule.mem_traceDual.mpr fun a ha ↦ ?_
  obtain ⟨b, rfl⟩ := Submodule.mem_one.mp ha
  have hb : τ.symm (algebraMap S L b) = algebraMap S L (galRestrict R K L S τ⁻¹ b) :=
    (algebraMap_galRestrict_apply R τ⁻¹ b).symm
  have htr : Algebra.traceForm K L (τ z) (algebraMap S L b) =
      Algebra.traceForm K L z (algebraMap S L (galRestrict R K L S τ⁻¹ b)) := by
    have hmul : τ z * algebraMap S L b = τ (z * τ.symm (algebraMap S L b)) := by
      rw [map_mul, AlgEquiv.apply_symm_apply]
    rw [← hb, Algebra.traceForm_apply, Algebra.traceForm_apply, hmul,
      Algebra.trace_eq_of_algEquiv]
  rw [htr]
  exact Submodule.mem_traceDual.mp hz _ (Submodule.mem_one.mpr ⟨_, rfl⟩)
@[simp]
theorem galRestrict_apply_mem_differentIdeal_iff [IsDedekindDomain S] [IsTorsionFree R S]
    {σ : Gal(L/K)} {y : S} :
    galRestrict R K L S σ y ∈ differentIdeal R S ↔ y ∈ differentIdeal R S := by
  suffices h : ∀ (τ : Gal(L/K)) (z : S), z ∈ differentIdeal R S →
      galRestrict R K L S τ z ∈ differentIdeal R S from
    ⟨fun hy ↦ by simpa [← MulEquiv.map_mul] using h σ⁻¹ _ hy, h σ y⟩
  refine fun τ z hz ↦ (mem_differentIdeal_iff_forall_mem_traceDual (K := K) (L := L)).mpr
    fun x hx ↦ ?_
  have hmul := (mem_differentIdeal_iff_forall_mem_traceDual (K := K) (L := L)).mp hz (τ.symm x)
    (apply_mem_traceDual_one_iff.mpr hx)
  obtain ⟨b, hb⟩ := Submodule.mem_one.mp hmul
  refine Submodule.mem_one.mpr ⟨galRestrict R K L S τ b, ?_⟩
  rw [algebraMap_galRestrict_apply, hb, map_mul, AlgEquiv.apply_symm_apply,
    algebraMap_galRestrict_apply]
section TraceCriterion
noncomputable local instance instLiftalgebraAt719L169 (R0 : Type*) [CommRing R0] (K0 : Type*) [Field K0]
    [Algebra R0 K0] [FaithfulSMul R0 K0] : Algebra (FractionRing R0) K0 :=
  FractionRing.liftAlgebra R0 K0
noncomputable local instance instIsscalartower_liftalgebraAt719L169 (R0 : Type*) [CommRing R0] (K0 : Type*) [Field K0]
    [Algebra R0 K0] [FaithfulSMul R0 K0] : IsScalarTower R0 (FractionRing R0) K0 :=
  FractionRing.isScalarTower_liftAlgebra R0 K0
variable (A : Type*) {B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable [IsDedekindDomain A] [IsDedekindDomain B] [Module.IsTorsionFree A B] [Module.Finite A B]
theorem dvd_differentIdeal_iff_forall_intTrace_mem
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    {p : Ideal A} (hp : p ≠ ⊥) (I Q : Ideal B) (hIQ : I * Q = Ideal.map (algebraMap A B) p) :
    I ∣ differentIdeal A B ↔ ∀ x ∈ Q, Algebra.intTrace A B x ∈ p := by
  refine ⟨fun hdvd x hx ↦ ?_, fun htr ↦ ?_⟩
  · by_contra hx'
    exact not_dvd_differentIdeal_of_intTrace_notMem A I Q hIQ x hx hx' hdvd
  let K := FractionRing A
  let L := FractionRing B
  have hp' : Ideal.map (algebraMap A B) p ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).not.mpr hp
  have hQ : Q ≠ ⊥ := fun h ↦ hp' (by rw [← hIQ, h, Ideal.mul_bot])
  have hI : I ≠ ⊥ := fun h ↦ hp' (by rw [← hIQ, h, Ideal.bot_mul])
  have hIinv : ((I : FractionalIdeal B⁰ L))⁻¹ = Q / p.map (algebraMap A B) := by
    apply inv_involutive.injective
    simp only [← hIQ, FractionalIdeal.coeIdeal_mul, inv_div, mul_div_assoc]
    rw [div_self (by simpa), mul_one, inv_inv]
  rw [Ideal.dvd_iff_le, differentialIdeal_le_iff (K := K) (L := L) hI, hIinv,
    Submodule.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.mem_div_iff_of_ne_zero (by simpa using hp')] at hx
  rw [Submodule.mem_comap, LinearMap.coe_restrictScalars, ← FractionalIdeal.coeToSubmodule_one,
    ← div_self (G₀ := FractionalIdeal A⁰ K) (a := p) (by simpa using hp),
    FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_div_iff_of_ne_zero (by simpa using hp)]
  simp only [FractionalIdeal.mem_coeIdeal, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at hx
  intro y hy'
  obtain ⟨y, hy, rfl : algebraMap A K _ = _⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy'
  obtain ⟨z, hz, hz'⟩ := hx _ (Ideal.mem_map_of_mem _ hy)
  have : Algebra.trace K L (algebraMap B L z) ∈ (p : FractionalIdeal A⁰ K) := by
    rw [← Algebra.algebraMap_intTrace (A := A)]
    exact ⟨Algebra.intTrace A B z, htr z hz, rfl⟩
  rwa [mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_comm,
    ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B L, ← hz']
end TraceCriterion
variable {A : Type*} [CommRing A] [IsDomain A]
@[simp]
theorem traceDual_one_fractionRing_self :
    letI : Algebra (FractionRing A) (FractionRing A) :=
      FractionRing.liftAlgebra A (FractionRing A)
    Submodule.traceDual A (FractionRing A) (1 : Submodule A (FractionRing A)) = 1 := by
  let _ : Algebra (FractionRing A) (FractionRing A) :=
    FractionRing.liftAlgebra A (FractionRing A)
  have htrace (x : FractionRing A) : Algebra.trace (FractionRing A) (FractionRing A) x = x := by
    have htrace' := @Algebra.trace_eq_of_equiv_equiv
      (FractionRing A) (FractionRing A) (FractionRing A) (FractionRing A)
      _ _ _ _ (Algebra.id (FractionRing A))
      (FractionRing.liftAlgebra A (FractionRing A)) (RingEquiv.refl _) (RingEquiv.refl _) ?_ x
    · simpa [Algebra.trace_self_apply] using htrace'.symm
    · ext y
      change algebraMap (FractionRing A) (FractionRing A) y = y
      rw [FractionRing.algebraMap_liftAlgebra]
      exact IsLocalization.lift_id y
  apply le_antisymm
  · intro x hx
    have hx' := (@Submodule.mem_traceDual A (FractionRing A) (FractionRing A) A
      _ _ _ _ _ _ _ (FractionRing.liftAlgebra A (FractionRing A)) _ _ _).mp hx 1 (by simp)
    rw [Submodule.mem_one]
    exact (by simpa [Algebra.traceForm_apply, htrace x] using hx')
  · intro x hx
    rw [Submodule.mem_traceDual]
    intro y hy
    rw [Submodule.mem_one] at hx hy
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    refine ⟨x * y, ?_⟩
    rw [Algebra.traceForm_apply, htrace]
    simp
variable {D : Type*} [CommRing D] [IsDedekindDomain D]
@[simp]
theorem differentIdeal_self : differentIdeal D D = ⊤ := by
  let _ : Algebra (FractionRing D) (FractionRing D) :=
    FractionRing.liftAlgebra D (FractionRing D)
  rw [differentIdeal]
  change Submodule.comap (Algebra.linearMap D (FractionRing D))
    (1 / (Submodule.traceDual D (FractionRing D) 1)) = ⊤
  rw [traceDual_one_fractionRing_self]
  rw [show (1 / (1 : Submodule D (FractionRing D))) =
      (↑((1 : FractionalIdeal D⁰ (FractionRing D)) / 1) : Submodule D (FractionRing D)) by
    rw [FractionalIdeal.coeToSubmodule_div one_ne_zero, FractionalIdeal.coeToSubmodule_one]]
  rw [FractionalIdeal.div_one, FractionalIdeal.coeToSubmodule_one]
  ext x
  simp [Submodule.mem_one]
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Different.Basic
section
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
noncomputable local instance instLiftalgebraAt720L3 (R0 : Type*) [CommRing R0] (K0 : Type*) [Field K0]
    [Algebra R0 K0] [FaithfulSMul R0 K0] : Algebra (FractionRing R0) K0 :=
  FractionRing.liftAlgebra R0 K0
noncomputable local instance instIsscalartower_liftalgebraAt720L3 (R0 : Type*) [CommRing R0] (K0 : Type*) [Field K0]
    [Algebra R0 K0] [FaithfulSMul R0 K0] : IsScalarTower R0 (FractionRing R0) K0 :=
  FractionRing.isScalarTower_liftAlgebra R0 K0
namespace TauCeti
namespace Place
universe u u' v v'
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Field F']
variable [Algebra k F] [Algebra F F']
section LocalModel
variable [FiniteDimensional F F'] [Algebra.IsSeparable F F']
variable (F') (P : Place k F)
noncomputable local instance (priority := 10) instAlgebraintegersextensionAt720L13 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    Algebra P0.integers E0 :=
  TauCeti.Place.algebraIntegersExtension E0 P0
noncomputable local instance (priority := 10) instIsscalartowerintegersextensionAt720L13 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    IsScalarTower P0.integers F0 E0 :=
  TauCeti.Place.isScalarTowerIntegersExtension E0 P0
theorem traceDual_one_eq_one_of_ord_discr_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι F F'} (hb : ∀ i, IsIntegral P.integers (b i))
    (hd : P.ord (Algebra.discr F b) = 0) :
    Submodule.traceDual (P.integers) F (1 : Submodule (integralClosure (P.integers) F') F')
      = 1 := by
  refine le_antisymm (fun x hx ↦ ?_) Submodule.one_le_traceDual_one
  have hd0 : Algebra.discr F b ≠ 0 := Algebra.discr_not_zero_of_basis F b
  have hminv : (Algebra.discr F b)⁻¹ ∈ P.integers :=
    P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_inv, hd, neg_zero])
  have hInt : IsIntegral (P.integers) (Algebra.discr F b • x) := by
    have h := isIntegral_discr_mul_of_mem_traceDual
      (1 : Submodule (integralClosure (P.integers) F') F') hb
      (Submodule.mem_one.mpr ⟨1, map_one _⟩) hx
    rwa [smul_mul_assoc, one_mul] at h
  have hx' : algebraMap (P.integers) F' ⟨(Algebra.discr F b)⁻¹, hminv⟩
      * (Algebra.discr F b • x) = x := by
    rw [Algebra.smul_def, ← mul_assoc, IsScalarTower.algebraMap_apply (P.integers) F F',
      ← map_mul]
    simp [inv_mul_cancel₀ hd0]
  have hxInt : IsIntegral (P.integers) x := hx' ▸ (isIntegral_algebraMap.mul hInt)
  exact Submodule.mem_one.mpr ⟨⟨x, hxInt⟩, rfl⟩
theorem differentIdeal_eq_top_of_ord_discr_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι F F'} (hb : ∀ i, IsIntegral P.integers (b i))
    (hd : P.ord (Algebra.discr F b) = 0) :
    differentIdeal (P.integers) (integralClosure (P.integers) F') = ⊤ := by
  have hcoeDual : ((FractionalIdeal.dual (P.integers) F
        (1 : FractionalIdeal (integralClosure (P.integers) F')⁰ F') :
        FractionalIdeal (integralClosure (P.integers) F')⁰ F') :
        Submodule (integralClosure (P.integers) F') F')
      = ((1 : FractionalIdeal (integralClosure (P.integers) F')⁰ F') :
        Submodule (integralClosure (P.integers) F') F') := by
    rw [FractionalIdeal.coeToSubmodule_dual_one, FractionalIdeal.coeToSubmodule_one]
    exact traceDual_one_eq_one_of_ord_discr_eq_zero F' P hb hd
  have hdual : FractionalIdeal.dual (P.integers) F
      (1 : FractionalIdeal (integralClosure (P.integers) F')⁰ F') = 1 :=
    FractionalIdeal.coeToSubmodule_injective hcoeDual
  have hcoe : ((differentIdeal (P.integers) (integralClosure (P.integers) F') :
        Ideal (integralClosure (P.integers) F')) :
        FractionalIdeal (integralClosure (P.integers) F')⁰ F')
      = ((⊤ : Ideal (integralClosure (P.integers) F')) :
        FractionalIdeal (integralClosure (P.integers) F')⁰ F') := by
    rw [coeIdeal_differentIdeal (A := P.integers) (K := F) (L := F'), hdual, inv_one,
      FractionalIdeal.coeIdeal_top]
  exact FractionalIdeal.coeIdeal_injective hcoe
end LocalModel
section DifferentExponent
variable [Field k'] [Algebra k k'] [Algebra k' F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F']
variable (k F) (P' : Place k' F')
noncomputable local instance (priority := 10) instAlgebraintegersextensionAt720L63 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    Algebra P0.integers E0 :=
  TauCeti.Place.algebraIntegersExtension E0 P0
noncomputable local instance (priority := 10) instIsscalartowerintegersextensionAt720L63 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    IsScalarTower P0.integers F0 E0 :=
  TauCeti.Place.isScalarTowerIntegersExtension E0 P0
theorem algebraMap_mem_integers_of_mem_integralClosure
    (b : integralClosure ((P'.restrict k F).integers) F') :
    algebraMap (integralClosure ((P'.restrict k F).integers) F') F' b ∈ P'.integers := by
  rw [Subalgebra.algebraMap_eq]
  exact P'.mem_integers_of_isIntegral (R := ((P'.restrict k F).integers))
    (fun a ↦ (mem_integers_restrict_iff k F P' (a : F)).mp a.2) b.2
@[simp]
theorem center_restrict_asIdeal_eq_maximalIdeal :
    ((P'.restrict k F).center (algebraMap_mem_integers_restrict
        (R := ((P'.restrict k F).integers)) k F P'
        (algebraMap_mem_integers_of_mem_integralClosure k F P'))).asIdeal
      = IsLocalRing.maximalIdeal ((P'.restrict k F).integers) := by
  ext f
  rw [mem_center_asIdeal, mem_maximalIdeal_iff_valuation_lt_one]
  exact Iff.rfl
variable [Algebra.IsSeparable F F']
noncomputable def centerIntegralClosure :
    HeightOneSpectrum (integralClosure ((P'.restrict k F).integers) F') :=
  P'.center (algebraMap_mem_integers_of_mem_integralClosure k F P')
theorem centerIntegralClosure_def : centerIntegralClosure k F P' =
    P'.center (algebraMap_mem_integers_of_mem_integralClosure k F P') := (rfl)
instance centerIntegralClosure_liesOver_maximalIdeal :
    (centerIntegralClosure k F P').asIdeal.LiesOver
      (IsLocalRing.maximalIdeal ((P'.restrict k F).integers)) := by
  rw [← center_restrict_asIdeal_eq_maximalIdeal k F P', centerIntegralClosure_def]
  exact center_liesOver k F P' _
noncomputable def differentExponent : ℕ :=
  multiplicity (centerIntegralClosure k F P').asIdeal
    (differentIdeal ((P'.restrict k F).integers) (integralClosure ((P'.restrict k F).integers) F'))
theorem differentExponent_def : differentExponent k F P' =
    multiplicity (centerIntegralClosure k F P').asIdeal (differentIdeal
      ((P'.restrict k F).integers) (integralClosure ((P'.restrict k F).integers) F')) := (rfl)
theorem pow_dvd_differentIdeal_iff_le_differentExponent {n : ℕ} :
    (centerIntegralClosure k F P').asIdeal ^ n ∣ differentIdeal ((P'.restrict k F).integers)
        (integralClosure ((P'.restrict k F).integers) F') ↔ n ≤ differentExponent k F P' :=
  pow_dvd_differentIdeal_iff_le_multiplicity _ (centerIntegralClosure k F P').ne_bot
theorem ramificationIdx_le_differentExponent_add_one :
    ramificationIdx F P' ≤ differentExponent k F P' + 1 := by
  have hS := algebraMap_mem_integers_of_mem_integralClosure k F P'
  have hpbot : IsLocalRing.maximalIdeal ((P'.restrict k F).integers) ≠ ⊥ :=
    IsDiscreteValuationRing.not_a_field _
  have hidx : (centerIntegralClosure k F P').asIdeal.ramificationIdx
      ((P'.restrict k F).integers) = ramificationIdx F P' := by
    rw [centerIntegralClosure_def]
    exact (ramificationIdx_eq_ramificationIdx_center
      (R := ((P'.restrict k F).integers)) k F P' hS).symm
  have := ramificationIdx_sub_one_le_multiplicity_differentIdeal _ hpbot
    (centerIntegralClosure k F P').asIdeal
  rw [differentExponent_def, ← hidx]
  have hpos := ramificationIdx_pos F P'
  omega
theorem differentExponent_pos_of_one_lt_ramificationIdx (h : 1 < ramificationIdx F P') :
    0 < differentExponent k F P' := by
  have := ramificationIdx_le_differentExponent_add_one k F P'
  omega
theorem differentExponent_eq_zero_iff :
    differentExponent k F P' = 0 ↔ Algebra.IsUnramifiedAt ((P'.restrict k F).integers)
      (centerIntegralClosure k F P').asIdeal := by
  have : (centerIntegralClosure k F P').asIdeal.IsPrime := (centerIntegralClosure k F P').isPrime
  have h := pow_dvd_differentIdeal_iff_le_differentExponent (n := 1) k F P'
  rw [pow_one] at h
  rw [← not_dvd_differentIdeal_iff, h]
  omega
theorem differentExponent_eq_zero_iff_formallyUnramified :
    differentExponent k F P' = 0 ↔
      Algebra.FormallyUnramified (P'.restrict k F).integers P'.integers := by
  rw [differentExponent_eq_zero_iff]
  let O := (P'.restrict k F).integers
  let B := integralClosure O F'
  let q := centerIntegralClosure k F P'
  have hB := algebraMap_mem_integers_of_mem_integralClosure k F P'
  let _ : Algebra B P'.integers := ((algebraMap B F').codRestrict P'.integers hB).toAlgebra
  have : IsScalarTower O B P'.integers := .of_algebraMap_eq fun _ ↦ rfl
  let eB : HeightOneSpectrum.valuationSubringAtPrime F' q ≃ₐ[B] P'.integers :=
    AlgEquiv.ofRingEquiv
      (f := RingEquiv.subringCongr
        (congrArg ValuationSubring.toSubring (P'.valuationSubringAtPrime_eq_integers hB)))
      fun _ ↦ rfl
  have : IsLocalization q.asIdeal.primeCompl P'.integers :=
    IsLocalization.isLocalization_of_algEquiv q.asIdeal.primeCompl eB
  exact Algebra.FormallyUnramified.iff_of_equiv
    ((IsLocalization.algEquiv q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal)
      P'.integers).restrictScalars O)
theorem differentExponent_eq_zero_of_ord_discr_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι F F'} (hb : ∀ i, IsIntegral (P'.restrict k F).integers (b i))
    (hd : (P'.restrict k F).ord (Algebra.discr F b) = 0) :
    differentExponent k F P' = 0 := by
  by_contra h
  have hdvd := (pow_dvd_differentIdeal_iff_le_differentExponent k F P' (n := 1)).mpr
    (Nat.one_le_iff_ne_zero.mpr h)
  rw [pow_one, differentIdeal_eq_top_of_ord_discr_eq_zero F' (P'.restrict k F) hb hd] at hdvd
  exact (centerIntegralClosure k F P').isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp hdvd))
end DifferentExponent
section Kaehler
variable [Algebra k F'] [IsScalarTower k F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
variable (k F) (P' : Place k F')
theorem differentExponent_eq_zero_of_span_D_eq_top {z : (P'.restrict k F).integers}
    (hz : Submodule.span P'.integers
      {KaehlerDifferential.D k P'.integers (algebraMap _ P'.integers z)} = ⊤) :
    differentExponent k F P' = 0 := by
  rw [differentExponent_eq_zero_iff_formallyUnramified, Algebra.formallyUnramified_iff]
  refine subsingleton_of_forall_eq 0 fun ω ↦ ?_
  set dz := KaehlerDifferential.D k P'.integers (algebraMap _ P'.integers z)
  have hω : ω ∈ (Submodule.span P'.integers {dz}).map (KaehlerDifferential.map k
      (P'.restrict k F).integers P'.integers P'.integers) := by
    rw [hz, Submodule.map_top, LinearMap.range_eq_top.mpr
      (KaehlerDifferential.map_surjective_of_surjective _ _ _ _ Function.surjective_id)]
    trivial
  simpa [Submodule.map_span, dz] using hω
end Kaehler
end Place
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Different.Complementary
section
section
namespace TauCeti
namespace Place
universe u u' v v'
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']
variable [FiniteDimensional F F'] [Algebra.IsSeparable F F']
noncomputable local instance (priority := 10) instAlgebraintegersextensionAt721L9 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    Algebra P0.integers E0 :=
  TauCeti.Place.algebraIntegersExtension E0 P0
noncomputable local instance (priority := 10) instIsscalartowerintegersextensionAt721L9 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    IsScalarTower P0.integers F0 E0 :=
  TauCeti.Place.isScalarTowerIntegersExtension E0 P0
variable (k F)
section OnePlace
variable (P' : Place k' F')
private theorem finiteMultiplicity_span {y : integralClosure (P'.restrict k F).integers F'}
    (hy0 : y ≠ 0) :
    FiniteMultiplicity (centerIntegralClosure k F P').asIdeal (Ideal.span {y}) :=
  .of_prime_left (Ideal.prime_of_isPrime (centerIntegralClosure k F P').ne_bot
    (centerIntegralClosure k F P').isPrime) (by simpa using hy0)
theorem differentExponent_le_ord_of_mem_differentIdeal
    {y : integralClosure (P'.restrict k F).integers F'}
    (hy : y ∈ differentIdeal (P'.restrict k F).integers
      (integralClosure (P'.restrict k F).integers F'))
    (hy0 : y ≠ 0) :
    (differentExponent k F P' : ℤ) ≤ P'.ord (algebraMap _ F' y) := by
  rw [P'.ord_algebraMap_eq_multiplicity_center
    (algebraMap_mem_integers_of_mem_integralClosure k F P') hy0, Nat.cast_le,
    ← centerIntegralClosure_def,
    ← (finiteMultiplicity_span k F P' hy0).pow_dvd_iff_le_multiplicity]
  exact dvd_trans ((pow_dvd_differentIdeal_iff_le_differentExponent k F P').mpr le_rfl)
    (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hy))
theorem exists_mem_differentIdeal_ord_eq :
    ∃ y ∈ differentIdeal (P'.restrict k F).integers
        (integralClosure (P'.restrict k F).integers F'),
      y ≠ 0 ∧ P'.ord (algebraMap _ F' y) = differentExponent k F P' := by
  have hnot : ¬ (centerIntegralClosure k F P').asIdeal ^ (differentExponent k F P' + 1) ∣
      differentIdeal (P'.restrict k F).integers (integralClosure (P'.restrict k F).integers F') :=
    fun h ↦ by simpa using (pow_dvd_differentIdeal_iff_le_differentExponent k F P').mp h
  obtain ⟨y, hy, hyP⟩ := IsConcreteLE.not_le_iff_exists.mp (mt Ideal.dvd_iff_le.mpr hnot)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hyP (zero_mem _)
  refine ⟨y, hy, hy0, le_antisymm ?_ (differentExponent_le_ord_of_mem_differentIdeal k F P' hy hy0)⟩
  rw [P'.ord_algebraMap_eq_multiplicity_center
    (algebraMap_mem_integers_of_mem_integralClosure k F P') hy0, ← centerIntegralClosure_def,
    Nat.cast_le]
  by_contra hlt
  exact hyP ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp
    ((finiteMultiplicity_span k F P' hy0).pow_dvd_iff_le_multiplicity.mpr (by omega))))
theorem valuation_le_exp_differentExponent_of_mem_traceDual {z : F'}
    (hz : z ∈ Submodule.traceDual (P'.restrict k F).integers F
      (1 : Submodule (integralClosure (P'.restrict k F).integers F') F')) :
    P'.valuation z ≤ WithZero.exp (differentExponent k F P' : ℤ) := by
  obtain ⟨y, hy, hy0, hord⟩ := exists_mem_differentIdeal_ord_eq k F P'
  obtain ⟨b, hb⟩ :=
    Submodule.mem_one.mp (mem_traceDual_one_iff_forall_mem_differentIdeal.mp hz y hy)
  have hle : P'.valuation (z * algebraMap _ F' y) ≤ 1 :=
    hb ▸ P'.mem_integers_iff.mp (algebraMap_mem_integers_of_mem_integralClosure k F P' b)
  have hy0' : algebraMap (integralClosure (P'.restrict k F).integers F') F' y ≠ 0 := by
    simpa using hy0
  rw [map_mul, P'.valuation_eq_exp_neg_ord hy0', hord] at hle
  calc P'.valuation z
      = P'.valuation z * WithZero.exp (-(differentExponent k F P' : ℤ)) *
          WithZero.exp (differentExponent k F P' : ℤ) := by
        rw [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one]
    _ ≤ 1 * WithZero.exp (differentExponent k F P' : ℤ) := by gcongr
    _ = WithZero.exp (differentExponent k F P' : ℤ) := one_mul _
end OnePlace
variable [Algebra.IsIntegral k k']
theorem mem_traceDual_iff_forall_valuation_le (hF' : IsFunctionField k' F') (P : Place k F)
    {z : F'} :
    z ∈ Submodule.traceDual P.integers F (1 : Submodule (integralClosure P.integers F') F') ↔
      ∀ P' : Place k' F', P'.restrict k F = P →
        P'.valuation z ≤ WithZero.exp (differentExponent k F P' : ℤ) := by
  refine ⟨fun hz P' hP' ↦ ?_, fun h ↦ ?_⟩
  · subst hP'
    exact valuation_le_exp_differentExponent_of_mem_traceDual k F P' hz
  refine mem_traceDual_one_iff_forall_mem_differentIdeal.mpr fun y hy ↦
    Submodule.mem_one.mpr ⟨⟨z * algebraMap (integralClosure P.integers F') F' y, ?_⟩, rfl⟩
  refine (isIntegral_iff_forall_restrict_eq_mem_integers hF' P).mpr fun P' hP' ↦ ?_
  subst hP'
  rw [mem_integers_iff, map_mul]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hy0' : algebraMap (integralClosure (P'.restrict k F).integers F') F' y ≠ 0 := by
    simpa using hy0
  have hord := differentExponent_le_ord_of_mem_differentIdeal k F P' hy hy0
  rw [P'.valuation_eq_exp_neg_ord hy0']
  calc P'.valuation z * WithZero.exp (-P'.ord (algebraMap _ F' y))
      ≤ WithZero.exp (differentExponent k F P' : ℤ) *
          WithZero.exp (-(differentExponent k F P' : ℤ)) := by
        gcongr
        · exact h P' rfl
        · exact WithZero.exp_le_exp.mpr (neg_le_neg hord)
    _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
theorem valuation_trace_le_exp (hF' : IsFunctionField k' F') (P : Place k F) (n : ℤ) {z : F'}
    (hz : ∀ P' : Place k' F', P'.restrict k F = P → P'.valuation z ≤
      WithZero.exp (ramificationIdx F P' * n + differentExponent k F P')) :
    P.valuation (Algebra.trace F F' z) ≤ WithZero.exp n := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  have ht0 : t ≠ 0 := ht.ne_zero
  have hs0 : t ^ n ≠ 0 := zpow_ne_zero n ht0
  have hords : P.ord (t ^ n) = n := by
    rw [ord_zpow, P.isUniformizer_iff_ord_eq_one.mp ht, mul_one]
  have hmem : algebraMap F F' (t ^ n) * z ∈ Submodule.traceDual P.integers F
      (1 : Submodule (integralClosure P.integers F') F') := by
    refine (mem_traceDual_iff_forall_valuation_le k F hF' P).mpr fun P' hP' ↦ ?_
    have hs0' : algebraMap F F' (t ^ n) ≠ 0 := (map_ne_zero _).mpr hs0
    rw [map_mul, P'.valuation_eq_exp_neg_ord hs0', ord_algebraMap_restrict k F P', hP', hords]
    calc WithZero.exp (-(ramificationIdx F P' * n)) * P'.valuation z
        ≤ WithZero.exp (-(ramificationIdx F P' * n)) *
            WithZero.exp (ramificationIdx F P' * n + differentExponent k F P') := by
          gcongr
          exact hz P' hP'
      _ = WithZero.exp (differentExponent k F P' : ℤ) := by
          rw [← WithZero.exp_add, neg_add_cancel_left]
  obtain ⟨a, ha⟩ := (Submodule.mem_traceDual.mp hmem) 1 (Submodule.one_le.mp le_rfl)
  have htr : P.valuation (t ^ n * Algebra.trace F F' z) ≤ 1 := by
    have h1 : t ^ n * Algebra.trace F F' z = algebraMap P.integers F a := by
      rw [ha, Algebra.traceForm_apply, mul_one, ← Algebra.smul_def, LinearMap.map_smul,
        smul_eq_mul]
    rw [h1]
    exact P.mem_integers_iff.mp a.2
  rw [map_mul, P.valuation_eq_exp_neg_ord hs0, hords] at htr
  calc P.valuation (Algebra.trace F F' z)
      = WithZero.exp n * (WithZero.exp (-n) * P.valuation (Algebra.trace F F' z)) := by
        rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul]
    _ ≤ WithZero.exp n * 1 := by gcongr
    _ = WithZero.exp n := mul_one _
theorem exists_forall_valuation_le_and_trace_eq (hF' : IsFunctionField k' F')
    (P' : Place k' F') (n : ℤ) {x : F}
    (hx : (P'.restrict k F).valuation x ≤ WithZero.exp (n + 1)) :
    ∃ z : F', (∀ Q' : Place k' F', Q'.restrict k F = P'.restrict k F → Q' ≠ P' →
        Q'.valuation z ≤ WithZero.exp (ramificationIdx F Q' * n + differentExponent k F Q')) ∧
      P'.valuation z ≤ WithZero.exp (ramificationIdx F P' * n + differentExponent k F P' + 1) ∧
      Algebra.trace F F' z = x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, fun _ _ _ ↦ by simp, by simp, by simp⟩
  set P := P'.restrict k F with hP
  obtain ⟨z₀, hz₀0, hz₀⟩ := exists_ne_zero_forall_mem_ord_eq
    (finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset
    fun Q' ↦ -((differentExponent k F Q' : ℤ) + if Q' = P' then 1 else 0)
  have hval (Q' : Place k' F') (hQ' : Q'.restrict k F = P) :
      Q'.valuation z₀ =
        WithZero.exp ((differentExponent k F Q' : ℤ) + if Q' = P' then 1 else 0) := by
    rw [Q'.valuation_eq_exp_neg_ord hz₀0, hz₀ Q' (by simpa using hQ'), neg_neg]
  have hnot : z₀ ∉ Submodule.traceDual P.integers F
      (1 : Submodule (integralClosure P.integers F') F') := by
    rw [mem_traceDual_iff_forall_valuation_le k F hF' P]
    intro h
    have h' := h P' rfl
    rw [hval P' rfl] at h'
    simp only [↓reduceIte, WithZero.exp_le_exp] at h'
    omega
  obtain ⟨a, ha, hy⟩ : ∃ a ∈ (1 : Submodule (integralClosure P.integers F') F'),
      Algebra.trace F F' (z₀ * a) ∉ (algebraMap P.integers F).range := by
    simpa [Submodule.mem_traceDual, Algebra.traceForm_apply] using hnot
  obtain ⟨b, rfl⟩ := Submodule.mem_one.mp ha
  set y := Algebra.trace F F' (z₀ * algebraMap _ F' b) with hydef
  have hy1 : 1 < P.valuation y := by
    refine lt_of_not_ge fun h ↦ hy ⟨⟨y, P.mem_integers_iff.mpr h⟩, rfl⟩
  have hy0 : y ≠ 0 := by
    rintro h
    simp [h] at hy1
  have hordy : P.ord y < 0 := by
    rw [P.valuation_eq_exp_neg_ord hy0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hy1
    omega
  have hordx : -(n + 1) ≤ P.ord x := by
    rw [P.valuation_eq_exp_neg_ord hx0, WithZero.exp_le_exp] at hx
    omega
  have hc0 : x / y ≠ 0 := div_ne_zero hx0 hy0
  have hc : ∀ Q' : Place k' F', Q'.restrict k F = P →
      Q'.valuation (algebraMap F F' (x / y)) ≤ WithZero.exp (ramificationIdx F Q' * n) := by
    intro Q' hQ'
    rw [Q'.valuation_eq_exp_neg_ord ((map_ne_zero _).mpr hc0), ord_algebraMap_restrict k F Q', hQ',
      P.ord_div hx0 hy0, WithZero.exp_le_exp]
    nlinarith
  have hb (Q' : Place k' F') (hQ' : Q'.restrict k F = P) :
      Q'.valuation (algebraMap (integralClosure P.integers F') F' b) ≤ 1 :=
    Q'.mem_integers_iff.mp
      ((isIntegral_iff_forall_restrict_eq_mem_integers hF' P).mp b.2 Q' hQ')
  have hbound (Q' : Place k' F') (hQ' : Q'.restrict k F = P) :
      Q'.valuation (algebraMap F F' (x / y) * (z₀ * algebraMap _ F' b)) ≤
        WithZero.exp (ramificationIdx F Q' * n + differentExponent k F Q' +
          if Q' = P' then 1 else 0) := by
    calc Q'.valuation (algebraMap F F' (x / y) * (z₀ * algebraMap _ F' b))
        = Q'.valuation (algebraMap F F' (x / y)) * Q'.valuation z₀ *
            Q'.valuation (algebraMap _ F' b) := by rw [map_mul, map_mul, mul_assoc]
      _ ≤ WithZero.exp (ramificationIdx F Q' * n) * Q'.valuation z₀ * 1 := by
          gcongr
          · exact hc Q' hQ'
          · exact hb Q' hQ'
      _ = _ := by rw [mul_one, hval Q' hQ', ← WithZero.exp_add, add_assoc]
  refine ⟨algebraMap F F' (x / y) * (z₀ * algebraMap _ F' b), fun Q' hQ' hne ↦ ?_, ?_, ?_⟩
  · simpa [hne] using hbound Q' hQ'
  · simpa using hbound P' rfl
  · rw [← Algebra.smul_def, LinearMap.map_smul, ← hydef, smul_eq_mul, div_mul_cancel₀ x hy0]
end Place
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Place.Extension.IntegralBasis.Basic
section
section
open IsDedekindDomain
open Module
open scoped nonZeroDivisors
noncomputable local instance instLiftalgebraAt722L4 (R0 : Type*) [CommRing R0] (K0 : Type*) [Field K0]
    [Algebra R0 K0] [FaithfulSMul R0 K0] : Algebra (FractionRing R0) K0 :=
  FractionRing.liftAlgebra R0 K0
noncomputable local instance instIsscalartower_liftalgebraAt722L4 (R0 : Type*) [CommRing R0] (K0 : Type*) [Field K0]
    [Algebra R0 K0] [FaithfulSMul R0 K0] : IsScalarTower R0 (FractionRing R0) K0 :=
  FractionRing.isScalarTower_liftAlgebra R0 K0
namespace TauCeti
namespace Place
universe u v v'
variable {k : Type u} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Field F'] [Algebra k F] [Algebra F F']
noncomputable local instance (priority := 10) instAlgebraintegersextensionAt722L10 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    Algebra P0.integers E0 :=
  TauCeti.Place.algebraIntegersExtension E0 P0
noncomputable local instance (priority := 10) instIsscalartowerintegersextensionAt722L10 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    IsScalarTower P0.integers F0 E0 :=
  TauCeti.Place.isScalarTowerIntegersExtension E0 P0
variable (F') (P : Place k F)
def IsIntegralBasis {ι : Type*} (b : Basis ι F F') : Prop :=
  Submodule.span (P.integers) (Set.range b) = (integralClosure (P.integers) F').toSubmodule
theorem isIntegralBasis_iff_isIntegral_iff_repr_mem {ι : Type*} (b : Basis ι F F') :
    P.IsIntegralBasis F' b ↔
      ∀ x, IsIntegral (P.integers) x ↔ ∀ i, b.repr x i ∈ P.integers := by
  rw [IsIntegralBasis, Submodule.ext_iff]
  apply forall_congr'
  intro x
  rw [Basis.mem_span_iff_repr_mem, Subalgebra.mem_toSubmodule,
    mem_integralClosure_iff]
  have hmem (y : F) :
      y ∈ Set.range (algebraMap (P.integers) F) ↔ y ∈ P.integers :=
    ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  simp only [hmem, iff_comm]
theorem IsIntegralBasis.isIntegral {ι : Type*} {b : Basis ι F F'} (hb : P.IsIntegralBasis F' b)
    (i : ι) : IsIntegral (P.integers) (b i) := by
  rw [← mem_integralClosure_iff, ← Subalgebra.mem_toSubmodule, ← hb]
  exact Submodule.subset_span (Set.mem_range_self i)
theorem IsIntegralBasis.mem_span_iff_isIntegral {ι : Type*} {b : Basis ι F F'}
    (hb : P.IsIntegralBasis F' b) {x : F'} :
    x ∈ Submodule.span (P.integers) (Set.range b) ↔ IsIntegral (P.integers) x := by
  rw [hb, Subalgebra.mem_toSubmodule]
  exact mem_integralClosure_iff (P.integers) F'
theorem IsIntegralBasis.isIntegral_iff_repr_mem {ι : Type*} {b : Basis ι F F'}
    (hb : P.IsIntegralBasis F' b) {x : F'} :
    IsIntegral (P.integers) x ↔ ∀ i, b.repr x i ∈ P.integers :=
  (isIntegralBasis_iff_isIntegral_iff_repr_mem F' P b).mp hb x
theorem IsIntegralBasis.of_isIntegral_of_isIntegral_traceDual {ι : Type*} [Finite ι]
    [DecidableEq ι] [FiniteDimensional F F'] [Algebra.IsSeparable F F'] (P : Place k F)
    (b : Basis ι F F')
    (hb : ∀ i, IsIntegral P.integers (b i))
    (hbdual : ∀ i, IsIntegral P.integers (b.traceDual i)) :
    P.IsIntegralBasis F' b := by
  rw [IsIntegralBasis]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (mem_integralClosure_iff (P.integers) F').mpr (hb i)
  · simpa only [← Basis.traceDual_def, Basis.traceDual_traceDual] using
      (integralClosure_le_span_dualBasis (A := P.integers) b.traceDual hbdual)
section Localization
variable [IsLocalization
  (Algebra.algebraMapSubmonoid (integralClosure (P.integers) F') (P.integers)⁰) F']
theorem isIntegralBasis_localizationLocalization {ι : Type*}
    (c : Basis ι (P.integers) (integralClosure (P.integers) F')) :
    P.IsIntegralBasis F' (c.localizationLocalization F (P.integers)⁰ F') := by
  rw [IsIntegralBasis, Basis.localizationLocalization_span F (P.integers)⁰ F']
  ext x
  simp
end Localization
variable [FiniteDimensional F F']
noncomputable local instance instIslocalization_integralclosureAt722L63 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Field E0] [Algebra F0 E0] [FiniteDimensional F0 E0] :
    IsLocalization
      (Algebra.algebraMapSubmonoid (integralClosure P0.integers E0) (P0.integers)⁰) E0 :=
  TauCeti.Place.isLocalization_integralClosure E0 P0
variable [Algebra.IsSeparable F F']
theorem finrank_integralClosure :
    Module.finrank (P.integers) (integralClosure (P.integers) F') = Module.finrank F F' :=
  IsIntegralClosure.rank (P.integers) F F' _
noncomputable def integralClosureFinBasis :
    Basis (Fin (Module.finrank F F')) (P.integers) (integralClosure (P.integers) F') :=
  Module.finBasisOfFinrankEq (P.integers) (integralClosure (P.integers) F')
    (finrank_integralClosure F' P)
noncomputable def localIntegralBasis : Basis (Fin (Module.finrank F F')) F F' :=
  (integralClosureFinBasis F' P).localizationLocalization F (P.integers)⁰ F'
@[simp]
theorem localIntegralBasis_apply (i : Fin (Module.finrank F F')) :
    localIntegralBasis F' P i =
      algebraMap (integralClosure (P.integers) F') F' (integralClosureFinBasis F' P i) :=
  Basis.localizationLocalization_apply F (P.integers)⁰ F' (integralClosureFinBasis F' P) i
@[simp]
theorem localIntegralBasis_repr_algebraMap (x : integralClosure (P.integers) F')
    (i : Fin (Module.finrank F F')) :
    (localIntegralBasis F' P).repr (x : F') i =
      algebraMap (P.integers) F ((integralClosureFinBasis F' P).repr x i) := by
  simpa only [localIntegralBasis, Subalgebra.algebraMap_apply] using
    Basis.localizationLocalization_repr_algebraMap F (P.integers)⁰ F'
      (integralClosureFinBasis F' P) x i
theorem isIntegralBasis_localIntegralBasis :
    P.IsIntegralBasis F' (localIntegralBasis F' P) :=
  isIntegralBasis_localizationLocalization F' P (integralClosureFinBasis F' P)
@[simp]
theorem isIntegral_iff_repr_mem {x : F'} :
    IsIntegral (P.integers) x ↔
      ∀ i, (localIntegralBasis F' P).repr x i ∈ P.integers := by
  exact (isIntegralBasis_localIntegralBasis F' P).isIntegral_iff_repr_mem
end Place
end TauCeti
end
end
