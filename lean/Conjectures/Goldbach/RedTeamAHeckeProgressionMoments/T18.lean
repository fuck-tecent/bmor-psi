import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Etale.Basic
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T17

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.RingTheory.Localization.Integral
section
section
namespace TauCeti
universe uR uRm uS uSm uL
section IsIntegralClosure
variable {R : Type uR} {Rₘ : Type uRm} {S : Type uS} {Sₘ : Type uSm} {L : Type uL}
variable [CommRing R] [CommRing Rₘ] [CommSemiring S] [CommSemiring Sₘ] [CommRing L]
variable {M : Submonoid R}
variable [Algebra R Rₘ] [Algebra R S] [Algebra R L]
variable [Algebra Rₘ L] [Algebra S Sₘ] [Algebra S L] [Algebra Sₘ L]
variable [IsScalarTower R Rₘ L] [IsScalarTower R S L] [IsScalarTower S Sₘ L]
variable [IsIntegralClosure S R L] [IsIntegralClosure Sₘ Rₘ L]
variable [IsLocalization M Rₘ]
include Rₘ L M in
theorem isLocalization_algebraMapSubmonoid_of_isIntegralClosure :
    IsLocalization (Algebra.algebraMapSubmonoid S M) Sₘ := by
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, m, hm, rfl⟩
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (IsLocalization.map_units Rₘ ⟨m, hm⟩)
    obtain ⟨s, hs⟩ := (IsIntegralClosure.isIntegral_iff (A := Sₘ) (R := Rₘ)).mp
      (isIntegral_algebraMap (A := L) (x := z))
    apply isUnit_iff_exists_inv.mpr
    refine ⟨s, IsIntegralClosure.algebraMap_injective Sₘ Rₘ L ?_⟩
    simpa only [map_mul, map_one, ← IsScalarTower.algebraMap_apply S Sₘ L,
      ← IsScalarTower.algebraMap_apply R S L, ← IsScalarTower.algebraMap_apply R Rₘ L, hs]
      using congrArg (algebraMap Rₘ L) hz
  · intro y
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (R := R) (Rₘ := Rₘ) M (algebraMap Sₘ L y)
        ((IsIntegralClosure.isIntegral_iff (A := Sₘ) (R := Rₘ)).mpr ⟨y, rfl⟩)
    obtain ⟨s, hs⟩ := (IsIntegralClosure.isIntegral_iff (A := S) (R := R)).mp hm
    refine ⟨⟨s, algebraMap R S m, m, m.2, rfl⟩, ?_⟩
    apply IsIntegralClosure.algebraMap_injective Sₘ Rₘ L
    rw [map_mul, ← IsScalarTower.algebraMap_apply S Sₘ L,
      ← IsScalarTower.algebraMap_apply S Sₘ L,
      ← IsScalarTower.algebraMap_apply R S L, hs,
      Submonoid.smul_def, Algebra.smul_def, mul_comm]
  · intro x y hxy
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, one_mul]
    apply IsIntegralClosure.algebraMap_injective S R L
    have h := congrArg (algebraMap Sₘ L) hxy
    simpa only [IsScalarTower.algebraMap_apply S Sₘ L] using h
variable (Rₘ) in
theorem IsIntegralClosure.isLocalization_of_isIntegral [Algebra.IsIntegral Rₘ L] :
    IsLocalization (Algebra.algebraMapSubmonoid S M) L :=
  have : IsIntegralClosure L Rₘ L :=
    ⟨Function.injective_id, fun {x} ↦ ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ Algebra.IsIntegral.isIntegral x⟩⟩
  isLocalization_algebraMapSubmonoid_of_isIntegralClosure (Rₘ := Rₘ) (Sₘ := L) (L := L)
end IsIntegralClosure
section IntegralClosureLocalization
variable {R : Type*} [CommRing R] (S L : Type*) [CommRing S] [Algebra R S] [CommRing L]
  [Algebra R L] [Algebra S L] [IsScalarTower R S L]
abbrev integralClosureMapAlgebra (R S Rf Sf : Type*) [CommRing R] [CommRing S]
    [CommRing Rf] [CommRing Sf] [Algebra R S] [Algebra R Rf] [Algebra S Sf] [Algebra Rf Sf]
    [Algebra R Sf] [IsScalarTower R S Sf] [IsScalarTower R Rf Sf] :
    Algebra (integralClosure R S) (integralClosure Rf Sf) :=
  RingHom.toAlgebra
    { toFun y := ⟨algebraMap S Sf y, (y.2.map (IsScalarTower.toAlgHom R S Sf)).tower_top⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' _ _ := Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' _ _ := Subtype.ext (map_add _ _ _) }
theorem isScalarTower_integralClosureMapAlgebra_right (R S Rf Sf : Type*) [CommRing R]
    [CommRing S] [CommRing Rf] [CommRing Sf] [Algebra R S] [Algebra R Rf] [Algebra S Sf]
    [Algebra Rf Sf] [Algebra R Sf] [IsScalarTower R S Sf] [IsScalarTower R Rf Sf] :
    letI := integralClosureMapAlgebra R S Rf Sf
    IsScalarTower (integralClosure R S) (integralClosure Rf Sf) Sf :=
  letI := integralClosureMapAlgebra R S Rf Sf
  .of_algebraMap_eq fun _ ↦ rfl
theorem isScalarTower_integralClosureMapAlgebra_left (R S Rf Sf : Type*) [CommRing R]
    [CommRing S] [CommRing Rf] [CommRing Sf] [Algebra R S] [Algebra R Rf] [Algebra S Sf]
    [Algebra Rf Sf] [Algebra R Sf] [IsScalarTower R S Sf] [IsScalarTower R Rf Sf] :
    letI := integralClosureMapAlgebra R S Rf Sf
    IsScalarTower R (integralClosure R S) (integralClosure Rf Sf) :=
  letI := integralClosureMapAlgebra R S Rf Sf
  .of_algebraMap_eq fun _ ↦ Subtype.ext <| by
    simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
@[simp]
theorem coe_algebraMap_integralClosureMapAlgebra (R S Rf Sf : Type*) [CommRing R] [CommRing S]
    [CommRing Rf] [CommRing Sf] [Algebra R S] [Algebra R Rf] [Algebra S Sf] [Algebra Rf Sf]
    [Algebra R Sf] [IsScalarTower R S Sf] [IsScalarTower R Rf Sf] (y : integralClosure R S) :
    letI := integralClosureMapAlgebra R S Rf Sf
    ((algebraMap (integralClosure R S) (integralClosure Rf Sf) y : integralClosure Rf Sf) : Sf) =
      algebraMap S Sf y := rfl
private theorem isLocalization_integralClosure (M : Submonoid R) [IsLocalization M S] :
    letI := integralClosureMapAlgebra R L S L
    IsScalarTower R (integralClosure R L) (integralClosure S L) ∧
      IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R L) M)
        (integralClosure S L) := by
  let := integralClosureMapAlgebra R L S L
  have := isScalarTower_integralClosureMapAlgebra_right R L S L
  exact ⟨isScalarTower_integralClosureMapAlgebra_left R L S L,
    isLocalization_algebraMapSubmonoid_of_isIntegralClosure (M := M) (Rₘ := S) (L := L)
      (S := integralClosure R L) (Sₘ := integralClosure S L)⟩
end IntegralClosureLocalization
theorem finite_integralClosure_of_isLocalization {R : Type*} [CommRing R] (M : Submonoid R)
    (S L : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] [CommRing L] [Algebra R L]
    [Algebra S L] [IsScalarTower R S L] [Module.Finite R (integralClosure R L)] :
    Module.Finite S (integralClosure S L) := by
  let := integralClosureMapAlgebra R L S L
  obtain ⟨_, _⟩ := isLocalization_integralClosure S L M
  exact .of_isLocalization R (integralClosure R L) M
theorem finite_integralClosure_of_span_eq_top {R : Type*} [CommRing R] (L : Type*) [CommRing L]
    [Algebra R L] {t : Set R} (ht : Ideal.span t = ⊤) {Rₚ : t → Type*}
    [∀ f, CommRing (Rₚ f)] [∀ f, Algebra R (Rₚ f)] [∀ f, IsLocalization.Away f.1 (Rₚ f)]
    [∀ f, Algebra (Rₚ f) L] [∀ f, IsScalarTower R (Rₚ f) L]
    (H : ∀ f, Module.Finite (Rₚ f) (integralClosure (Rₚ f) L)) :
    Module.Finite R (integralClosure R L) := by
  let (f : t) := integralClosureMapAlgebra R L (Rₚ f) L
  have (f : t) := (isLocalization_integralClosure (Rₚ f) L (.powers f.1)).1
  have (f : t) := (isLocalization_integralClosure (Rₚ f) L (.powers f.1)).2
  exact Module.Finite.of_localizationSpan' t ht
    (fun f ↦ (IsScalarTower.toAlgHom R _ (integralClosure (Rₚ f) L)).toLinearMap) H
section IsIntegrallyClosedIn
variable {R S Rf Sf : Type*} [CommRing R] [CommRing S] [CommRing Rf] [CommRing Sf]
  [Algebra R S] [Algebra R Rf] [Algebra S Sf] [Algebra Rf Sf] [Algebra R Sf]
  [IsScalarTower R S Sf] [IsScalarTower R Rf Sf]
theorem IsLocalization.isIntegrallyClosedIn (M : Submonoid R) [IsLocalization M Rf]
    [IsLocalization (Algebra.algebraMapSubmonoid S M) Sf] [IsIntegrallyClosedIn R S] :
    IsIntegrallyClosedIn Rf Sf := by
  rw [isIntegrallyClosedIn_iff]
  refine ⟨?_, fun {x} hx ↦ ?_⟩
  ·
    have : IsLocalization (M.map (algebraMap R S)) Sf :=
      ‹IsLocalization (Algebra.algebraMapSubmonoid S M) Sf›
    rw [IsLocalization.algebraMap_eq_map_map_submonoid M S Rf Sf]
    exact IsLocalization.map_injective_of_injective (M := M) (g := algebraMap R S) Rf Sf
      (isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn R S›).1
  ·
    let := integralClosureMapAlgebra R S Rf Sf
    have := isScalarTower_integralClosureMapAlgebra_right R S Rf Sf
    have := isScalarTower_integralClosureMapAlgebra_left R S Rf Sf
    have hloc := IsLocalization.integralClosure (R := R) (S := S) (Rf := Rf) (Sf := Sf) M
    obtain ⟨⟨⟨y, hy⟩, _, m, hm, rfl⟩, e⟩ := IsLocalization.surj
      (Algebra.algebraMapSubmonoid (integralClosure R S) M) (⟨x, hx⟩ : integralClosure Rf Sf)
    obtain ⟨r, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hy
    refine ⟨IsLocalization.mk' Rf r ⟨m, hm⟩, ?_⟩
    have e' := congrArg Subtype.val e
    have hu : IsUnit (algebraMap R Sf m) := by
      rw [IsScalarTower.algebraMap_apply R S Sf]
      exact IsLocalization.map_units Sf
        (⟨algebraMap R S m, Algebra.mem_algebraMapSubmonoid_of_mem (⟨m, hm⟩ : M)⟩ :
          Algebra.algebraMapSubmonoid S M)
    refine (hu.mul_left_inj).mp ?_
    have h1 := congrArg (algebraMap Rf Sf) (IsLocalization.mk'_spec Rf r (⟨m, hm⟩ : M))
    simp only [coe_algebraMap_integralClosureMapAlgebra, map_mul, ← IsScalarTower.algebraMap_apply]
      at h1 e'
    rw [h1]
    exact e'.symm
end IsIntegrallyClosedIn
section PowSMul
variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {x : A}
  (Ax Rx : Type*) [CommRing Ax] [CommRing Rx] [Algebra A Ax] [Algebra Ax Rx]
  [Algebra A Rx] [Algebra R Rx] [IsScalarTower A Ax Rx] [IsScalarTower A R Rx]
  [IsLocalization.Away x Ax] [IsLocalization.Away (algebraMap A R x) Rx]
theorem exists_isIntegral_pow_smul_of_isLocalization [Algebra.IsIntegral Ax Rx] (r : R) :
    ∃ n : ℕ, IsIntegral A (x ^ n • r) := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (.powers x) (Rₘ := Ax) (algebraMap R Rx r) (Algebra.IsIntegral.isIntegral _)
  have : IsLocalization (Algebra.algebraMapSubmonoid R (.powers x)) Rx := by
    rwa [Algebra.algebraMapSubmonoid_powers]
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := IsLocalization.exists_isIntegral_smul_of_isIntegral_map (Sₘ := Rx)
    (.powers x) (x := x ^ n • r) <| by
      simpa [Submonoid.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply A R Rx] using hn
  exact ⟨m + n, by rwa [pow_add, mul_smul]⟩
end PowSMul
section IsIntegral
open scoped nonZeroDivisors
variable {B : Type*} [CommRing B] {T : Submonoid B} {E : Type*} [CommRing E] [Algebra B E]
  [IsLocalization T E]
theorem IsLocalization.exists_mul_eq_mul_of_isIntegral_mk' (hT : T ≤ B⁰) (x : B) (t : T)
    (hx : IsIntegral B (IsLocalization.mk' E x t)) (q : Ideal B) [q.IsPrime]
    [IsDomain (Localization.AtPrime q)] [IsIntegrallyClosed (Localization.AtPrime q)] :
    ∃ b u w : B, u ∉ q ∧ w ∉ q ∧ w * (b * t) = w * (u * x) := by
  let Bq := Localization.AtPrime q
  let K := FractionRing Bq
  have hunit (s : T) : IsUnit (algebraMap B K s) := by
    rw [IsScalarTower.algebraMap_apply B Bq K, isUnit_iff_ne_zero,
      map_ne_zero_iff _ (IsFractionRing.injective Bq K)]
    intro h
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl Bq _).mp h
    exact c.2 (by rw [(mem_nonZeroDivisors_iff_right.mp (hT s.2)) c hc]; exact q.zero_mem)
  let φ : E →ₐ[B] K := IsLocalization.liftAlgHom (M := T) (f := Algebra.ofId B K) hunit
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Bq) (K := K)).mp
    ((hx.map φ).tower_top (A := Bq))
  obtain ⟨⟨b, u⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl y
  have hxt : φ (IsLocalization.mk' E x t) * algebraMap B K t = algebraMap B K x := by
    rw [← φ.commutes, ← map_mul, IsLocalization.mk'_spec, φ.commutes]
  rw [← hy, IsScalarTower.algebraMap_apply B Bq K, IsScalarTower.algebraMap_apply B Bq K,
    ← map_mul, (IsFractionRing.injective Bq K).eq_iff] at hxt
  have hbt : algebraMap B Bq (b * t) = algebraMap B Bq (u * x) := by
    rw [map_mul, map_mul, ← hxt, ← mul_assoc, mul_comm (algebraMap B Bq u),
      IsLocalization.mk'_spec_mk]
  obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists q.primeCompl Bq).mp hbt
  exact ⟨b, u, w, u.2, w.2, hw⟩
end IsIntegral
end TauCeti
end
end

-- TauCeti.RingTheory.Japanese
section
section
universe u v w
section
namespace TauCeti.Ring
end TauCeti.Ring
open TauCeti.Ring
open Module
class TauCeti.Ring.IsN1 (R : Type u) [CommRing R] : Prop where
  finite_integralClosure_fractionRing : Module.Finite R (integralClosure R (FractionRing R))
class TauCeti.Ring.IsJapanese (R : Type u) [CommRing R] [IsDomain R] : Prop where
  finite_integralClosure_fractionRing (L : Type u) [Field L] [Algebra R L]
    [Algebra (FractionRing R) L] [IsScalarTower R (FractionRing R) L]
    [FiniteDimensional (FractionRing R) L] : Module.Finite R (integralClosure R L)
variable {R : Type u} [CommRing R]
namespace TauCeti.Ring.IsN1
instance finite_integralClosure [IsN1 R] (K : Type v) [CommRing K] [Algebra R K]
    [IsFractionRing R K] : Module.Finite R (integralClosure R K) :=
  have := finite_integralClosure_fractionRing (R := R)
  .equiv (FractionRing.algEquiv R K).mapIntegralClosure.toLinearEquiv
theorem of_finite_integralClosure (K : Type v) [CommRing K] [Algebra R K] [IsFractionRing R K]
    [Module.Finite R (integralClosure R K)] : IsN1 R :=
  ⟨.equiv (FractionRing.algEquiv R K).symm.mapIntegralClosure.toLinearEquiv⟩
instance of_isIntegrallyClosed [IsIntegrallyClosed R] : IsN1 R := by
  refine ⟨?_⟩
  rw [IsIntegrallyClosed.integralClosure_eq_bot R (FractionRing R)]
  infer_instance
end TauCeti.Ring.IsN1
section
namespace TauCeti.Ring.IsJapanese
end TauCeti.Ring.IsJapanese
open TauCeti.Ring.IsJapanese
variable [IsDomain R]
theorem TauCeti.Ring.IsJapanese.finite_integralClosure [IsJapanese R] (K : Type v) (L : Type w) [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] : Module.Finite R (integralClosure R L) := by
  let e : FractionRing R ≃ₐ[R] K := FractionRing.algEquiv R K
  have : Small.{u} K := small_of_surjective e.surjective
  have : Small.{u} L := Module.Finite.small K L
  let L' := Shrink.{u} L
  let : Algebra (FractionRing R) K := e.toRingHom.toAlgebra
  have : Module.Finite (FractionRing R) K := RingHom.Finite.of_surjective _ e.surjective
  let : Algebra (FractionRing R) L' :=
    ((algebraMap K L').comp (algebraMap (FractionRing R) K)).toAlgebra
  have hst : IsScalarTower (FractionRing R) K L' := .of_algebraMap_eq' rfl
  have : IsScalarTower R K L' := .of_algebraMap_eq fun r ↦ (Shrink.algEquiv R L).injective <| by
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply R K L]
    exact ((Shrink.algEquiv K L).commutes _).symm
  have : IsScalarTower R (FractionRing R) L' := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R K L']
    exact congrArg (algebraMap K L') (e.commutes r).symm
  have : FiniteDimensional (FractionRing R) L' := @Module.Finite.trans (FractionRing R) K L' _ _ _ _ _ _ hst _ _
  have := finite_integralClosure_fractionRing (R := R) L'
  exact .equiv (Shrink.algEquiv R L).mapIntegralClosure.toLinearEquiv
theorem TauCeti.Ring.IsJapanese.of_finite_integralClosure (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (h : ∀ (L : Type u) [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
      [FiniteDimensional K L], Module.Finite R (integralClosure R L)) : IsJapanese R := by
  refine ⟨fun L _ _ _ _ _ ↦ ?_⟩
  let e : K ≃ₐ[R] FractionRing R := (FractionRing.algEquiv R K).symm
  let : Algebra K L := ((algebraMap (FractionRing R) L).comp e.toRingHom).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R (FractionRing R) L]
    exact congrArg (algebraMap (FractionRing R) L) (e.commutes r).symm
  let : Algebra K (FractionRing R) := e.toRingHom.toAlgebra
  have : IsScalarTower K (FractionRing R) L := .of_algebraMap_eq' rfl
  have : Module.Finite K (FractionRing R) := RingHom.Finite.of_surjective _ e.surjective
  have : FiniteDimensional K L := Module.Finite.trans (FractionRing R) L
  exact h L
instance TauCeti.Ring.IsJapanese.isN1 [IsJapanese R] : IsN1 R :=
  ⟨finite_integralClosure_fractionRing (FractionRing R)⟩
instance TauCeti.Ring.IsJapanese.of_field (k : Type u) [Field k] : IsJapanese k := by
  refine ⟨fun L _ _ _ _ _ ↦ ?_⟩
  have : Module.Finite k (FractionRing k) := .equiv (FractionRing.algEquiv k k).symm.toLinearEquiv
  have : Module.Finite k L := .trans (FractionRing k) L
  have : IsNoetherian k L := IsNoetherian.iff_fg.mpr ‹_›
  exact .of_injective (integralClosure k L).val.toLinearMap Subtype.val_injective
instance TauCeti.Ring.IsJapanese.of_isIntegrallyClosed [IsNoetherianRing R] [IsIntegrallyClosed R]
    [PerfectField (FractionRing R)] : IsJapanese R :=
  ⟨fun L _ _ _ _ _ ↦ IsIntegralClosure.finite R (FractionRing R) L (integralClosure R L)⟩
variable (R) in
theorem TauCeti.Ring.IsJapanese.of_finite (S : Type v) [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S]
    [Module.Finite R S] [IsJapanese R] : IsJapanese S := by
  refine of_finite_integralClosure (FractionRing S) fun L _ _ _ _ _ ↦ ?_
  let : Algebra (FractionRing R) (FractionRing S) := FractionRing.liftAlgebra R (FractionRing S)
  let : Algebra R L := ((algebraMap S L).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S L := .of_algebraMap_eq' rfl
  let : Algebra (FractionRing R) L :=
    ((algebraMap (FractionRing S) L).comp (algebraMap (FractionRing R) (FractionRing S))).toAlgebra
  have : IsScalarTower (FractionRing R) (FractionRing S) L := .of_algebraMap_eq' rfl
  have : IsScalarTower R (FractionRing S) L := .to₁₃₄ R S _ _
  have : IsScalarTower R (FractionRing R) L := .to₁₂₄ R _ (FractionRing S) _
  have : FiniteDimensional (FractionRing R) L := Module.Finite.trans (FractionRing S) L
  have := finite_integralClosure (R := R) (FractionRing R) L
  have : IsIntegralClosure (integralClosure S L) R L :=
    TauCeti.IsIntegralClosure.tower_bot (A := S)
  have : Module.Finite R (integralClosure S L) :=
    .equiv (IsIntegralClosure.equiv R (integralClosure R L) L (integralClosure S L)).toLinearEquiv
  exact .of_restrictScalars_finite R S _
theorem RingEquiv.isJapanese {S : Type v} [CommRing S] [IsDomain S] [IsJapanese R]
    (e : R ≃+* S) : IsJapanese S :=
  let : Algebra R S := e.toRingHom.toAlgebra
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr e.injective
  have : Module.Finite R S := RingHom.Finite.of_surjective _ e.surjective
  of_finite R S
end
theorem TauCeti.Ring.finite_integralClosure_of_isSeparable [IsDomain R] [IsNoetherianRing R]
    (K : Type*) (M : Type*) (E : Type*) [Field K] [Algebra R K] [IsFractionRing R K] [Field M]
    [Algebra K M] [Algebra R M] [IsScalarTower R K M] [FiniteDimensional K M]
    [Module.Finite R (integralClosure R M)] [Field E] [Algebra M E] [Algebra R E]
    [IsScalarTower R M E] [FiniteDimensional M E] [Algebra.IsSeparable M E] :
    Module.Finite R (integralClosure R E) := by
  let B := integralClosure R M
  have : IsNoetherianRing B := isNoetherian_of_tower R inferInstance
  have : IsFractionRing B M := integralClosure.isFractionRing_of_finite_extension K M
  have : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension K
  have : Module.Finite B (integralClosure B E) :=
    IsIntegralClosure.finite B M E (integralClosure B E)
  have : Module.Finite R (integralClosure B E) := .trans B _
  have : IsIntegralClosure (integralClosure B E) R E :=
    TauCeti.IsIntegralClosure.tower_bot (A := B)
  exact .equiv (IsIntegralClosure.equiv R (integralClosure B E) E
    (integralClosure R E)).toLinearEquiv
theorem TauCeti.Ring.finite_integralClosure_of_etale [IsDomain R] [IsNoetherianRing R] [IsN1 R]
    (K : Type*) (L : Type*) [Field K] [Algebra R K] [IsFractionRing R K] [CommRing L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [Algebra.Etale K L] :
    Module.Finite R (integralClosure R L) := by
  obtain ⟨I, _, Li, _, _, e, hsep⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod K L).mp inferInstance
  have : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  let (i : I) : Algebra R (Li i) := ((algebraMap K (Li i)).comp (algebraMap R K)).toAlgebra
  have (i : I) : IsScalarTower R K (Li i) := .of_algebraMap_eq' rfl
  have (i : I) : FiniteDimensional K (Li i) :=
    .of_surjective ((LinearMap.proj i).comp e.toLinearEquiv.toLinearMap)
      ((Function.surjective_eval i).comp e.surjective)
  have (i : I) : Module.Finite R (integralClosure R (Li i)) :=
    have := hsep i
    finite_integralClosure_of_isSeparable K K (Li i)
  let φ : integralClosure R L →ₐ[R] ∀ i, integralClosure R (Li i) :=
    AlgHom.pi fun i ↦ ((Pi.evalAlgHom R Li i).comp (e.restrictScalars R).toAlgHom)
      |>.mapIntegralClosure
  refine Module.Finite.of_injective φ.toLinearMap fun x y h ↦ Subtype.ext (e.injective ?_)
  funext i
  exact congrArg Subtype.val (congrFun h i)
theorem TauCeti.Ring.isJapanese_iff_isN1 [IsDomain R] [IsNoetherianRing R] [PerfectField (FractionRing R)] :
    IsJapanese R ↔ IsN1 R :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ ⟨fun L _ _ _ _ _ ↦
    finite_integralClosure_of_isSeparable (FractionRing R) (FractionRing R) L⟩⟩
theorem TauCeti.Ring.IsJapanese.of_isPurelyInseparable [IsDomain R] [IsNoetherianRing R] (K : Type v)
    [Field K] [Algebra R K] [IsFractionRing R K]
    (h : ∀ (M : Type u) [Field M] [Algebra K M] [Algebra R M] [IsScalarTower R K M]
      [FiniteDimensional K M] [IsPurelyInseparable K M], Module.Finite R (integralClosure R M)) :
    IsJapanese R := by
  refine IsJapanese.of_finite_integralClosure K fun L _ _ _ _ _ ↦ ?_
  let E := IntermediateField.normalClosure K L (AlgebraicClosure L)
  let _ : Algebra R E := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K E := .of_algebraMap_eq' rfl
  let M := IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E))
  have : IsPurelyInseparable K M := IntermediateField.isPurelyInseparable_fixedField_top K E
  have : IsGalois M E := IsGalois.of_fixed_field E (⊤ : Subgroup (E ≃ₐ[K] E))
  have : IsScalarTower R M E := .of_algebraMap_eq' rfl
  have : Module.Finite R (integralClosure R M) := h M
  have : Module.Finite R (integralClosure R E) := finite_integralClosure_of_isSeparable K M E
  exact TauCeti.IsIntegralClosure.finite_of_injective (C' := integralClosure R E)
    (((IsScalarTower.toAlgHom K L E).restrictScalars R).comp (integralClosure R L).val)
    ((algebraMap L E).injective.comp Subtype.val_injective)
theorem TauCeti.Ring.isJapanese_iff_isPurelyInseparable [IsDomain R] [IsNoetherianRing R] :
    IsJapanese R ↔ ∀ (L : Type u) [Field L] [Algebra R L] [Algebra (FractionRing R) L]
      [IsScalarTower R (FractionRing R) L] [FiniteDimensional (FractionRing R) L]
      [IsPurelyInseparable (FractionRing R) L], Module.Finite R (integralClosure R L) :=
  ⟨fun _ L _ _ _ _ _ _ ↦ IsJapanese.finite_integralClosure_fractionRing L,
    fun h ↦ IsJapanese.of_isPurelyInseparable (FractionRing R) fun M _ _ _ _ _ _ ↦ h M⟩
theorem TauCeti.Ring.isN1_of_isLocalization [IsDomain R] [IsN1 R] (M : Submonoid R) (S : Type*)
    [CommRing S] [IsDomain S] [Algebra R S] [IsLocalization M S] : IsN1 S where
  finite_integralClosure_fractionRing := by
    have : IsFractionRing R (FractionRing S) := IsFractionRing.of_isLocalization_of_isFractionRing
      M S _ (IsLocalization.le_nonZeroDivisors_of_nontrivial M S)
    exact finite_integralClosure_of_isLocalization M S (FractionRing S)
theorem TauCeti.Ring.isJapanese_of_isLocalization [IsDomain R] [IsJapanese R] (M : Submonoid R) (S : Type*)
    [CommRing S] [IsDomain S] [Algebra R S] [IsLocalization M S] : IsJapanese S where
  finite_integralClosure_fractionRing L _ _ _ _ _ := by
    let : Algebra R L := ((algebraMap S L).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower R S L := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower R (FractionRing S) L := .of_algebraMap_eq fun x ↦
      (IsScalarTower.algebraMap_apply R S L x).trans (IsScalarTower.algebraMap_apply S _ L _)
    have : IsFractionRing R (FractionRing S) := IsFractionRing.of_isLocalization_of_isFractionRing
      M S _ (IsLocalization.le_nonZeroDivisors_of_nontrivial M S)
    have := IsJapanese.finite_integralClosure (R := R) (FractionRing S) L
    exact finite_integralClosure_of_isLocalization M S L
theorem TauCeti.Ring.IsN1.of_span_eq_top [IsDomain R] {t : Set R} (ht : Ideal.span t = ⊤)
    (H : ∀ f ∈ t, f ≠ 0 → IsN1 (Localization.Away f)) : IsN1 R := by
  let K := FractionRing R
  let (f : ↥(t \ {0})) := Localization.Away.algebraOfIsFractionRing K f.2.2
  have (f : ↥(t \ {0})) := Localization.Away.isScalarTower_of_isFractionRing K f.2.2
  have (f : ↥(t \ {0})) := Localization.Away.isFractionRing K f.2.2
  have (f : ↥(t \ {0})) := H f.1 f.2.1 f.2.2
  exact ⟨finite_integralClosure_of_span_eq_top K (Ideal.span_sdiff_singleton_zero.trans ht)
    fun f ↦ IsN1.finite_integralClosure (R := Localization.Away f.1) K⟩
theorem TauCeti.Ring.IsJapanese.of_span_eq_top [IsDomain R] {t : Set R} (ht : Ideal.span t = ⊤)
    (H : ∀ f ∈ t, ∀ [IsDomain (Localization.Away f)], IsJapanese (Localization.Away f)) :
    IsJapanese R := by
  refine of_finite_integralClosure (FractionRing R) fun L _ _ _ _ _ ↦ ?_
  let K := FractionRing R
  let (f : ↥(t \ {0})) := Localization.Away.algebraOfIsFractionRing K f.2.2
  have (f : ↥(t \ {0})) := Localization.Away.isScalarTower_of_isFractionRing K f.2.2
  have (f : ↥(t \ {0})) := Localization.Away.isFractionRing K f.2.2
  let (f : ↥(t \ {0})) : Algebra (Localization.Away f.1) L :=
    ((algebraMap K L).comp (algebraMap (Localization.Away f.1) K)).toAlgebra
  have (f : ↥(t \ {0})) : IsScalarTower (Localization.Away f.1) K L := .of_algebraMap_eq' rfl
  have (f : ↥(t \ {0})) : IsScalarTower R (Localization.Away f.1) L := .to₁₂₄ _ _ K _
  have (f : ↥(t \ {0})) : IsDomain (Localization.Away f.1) := Localization.Away.isDomain f.2.2
  have (f : ↥(t \ {0})) := H f.1 f.2.1
  exact finite_integralClosure_of_span_eq_top L (Ideal.span_sdiff_singleton_zero.trans ht)
    fun f ↦ IsJapanese.finite_integralClosure (R := Localization.Away f.1) K L
theorem TauCeti.Ring.IsN1.exists_isIntegrallyClosed_localization_away [IsDomain R] [IsN1 R] :
    ∃ f : R, f ≠ 0 ∧ IsIntegrallyClosed (Localization.Away f) := by
  let K := FractionRing R
  have hfg : (integralClosure R K).toSubmodule.FG :=
    Module.Finite.iff_fg.mp (IsN1.finite_integralClosure (R := R) K)
  obtain ⟨f, hf, hint⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors R) hfg
  have hf0 : f ≠ 0 := nonZeroDivisors.ne_zero hf
  refine ⟨f, hf0, ?_⟩
  let := Localization.Away.algebraOfIsFractionRing K hf0
  have := Localization.Away.isScalarTower_of_isFractionRing K hf0
  have := Localization.Away.isFractionRing K hf0
  refine (isIntegrallyClosed_iff K).mpr fun {x} hx ↦ ?_
  obtain ⟨⟨y, hy⟩, hyx⟩ := hx.exists_multiple_integral_of_isLocalization (Submonoid.powers f) _
  simp only [Submonoid.smul_def] at hyx
  obtain ⟨z, hz⟩ := hint _ ((mem_integralClosure_iff R K).mpr hyx)
  have hm : f * y ∈ Submonoid.powers f := mul_mem (Submonoid.mem_powers f) hy
  refine ⟨IsLocalization.mk' _ z ⟨f * y, hm⟩, mul_right_cancel₀ (b := algebraMap R K (f * y))
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mul_mem hf (powers_le_nonZeroDivisors_of_noZeroDivisors hf0 hy))) ?_⟩
  calc algebraMap _ K (IsLocalization.mk' _ z ⟨f * y, hm⟩) * algebraMap R K (f * y)
      = algebraMap R K z := by
        rw [IsScalarTower.algebraMap_apply R (Localization.Away f) K (f * y), ← map_mul,
          IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply]
    _ = x * algebraMap R K (f * y) := by
        rw [hz, Algebra.smul_def, Algebra.smul_def, map_mul]
        ring
instance TauCeti.Ring.IsN1.localization_atPrime [IsDomain R] [IsN1 R] (p : Ideal R) [p.IsPrime] :
    IsN1 (Localization.AtPrime p) :=
  isN1_of_isLocalization p.primeCompl _
instance TauCeti.Ring.IsJapanese.localization_atPrime [IsDomain R] [IsJapanese R] (p : Ideal R) [p.IsPrime] :
    IsJapanese (Localization.AtPrime p) :=
  isJapanese_of_isLocalization p.primeCompl _
section LocalCriterion
variable {K : Type v} [Field K] [Algebra R K]
private def TauCeti.Ring.integralPow (f : R) (n : ℕ) : Submodule R K :=
  (integralClosure R K).toSubmodule ⊓
    (1 : Submodule R K).comap (f ^ n • LinearMap.id)
private theorem TauCeti.Ring.mem_integralPow {f : R} {n : ℕ} {x : K} :
    x ∈ integralPow f n ↔ IsIntegral R x ∧ ∃ r : R, algebraMap R K r = f ^ n • x := by
  simp [integralPow, Submodule.mem_one, mem_integralClosure_iff]
private theorem TauCeti.Ring.smul_mem_integralPow {f : R} {n : ℕ} {x : K} (hx : x ∈ integralPow f (n + 1)) :
    f • x ∈ integralPow f n := by
  obtain ⟨hx, r, hr⟩ := mem_integralPow.mp hx
  exact mem_integralPow.mpr ⟨hx.smul f, r, by rw [hr, smul_smul, ← pow_succ]⟩
private theorem TauCeti.Ring.integralPow_mono (f : R) : Monotone (integralPow (K := K) f) :=
  monotone_nat_of_le_succ fun n x hx ↦ by
    obtain ⟨hx, r, hr⟩ := mem_integralPow.mp hx
    exact mem_integralPow.mpr ⟨hx, f * r, by rw [pow_succ', mul_smul, ← hr, Algebra.smul_def,
      map_mul]⟩
private theorem TauCeti.Ring.fg_integralPow [IsDomain R] [IsNoetherianRing R] [IsFractionRing R K] {f : R}
    (hf : f ≠ 0) (n : ℕ) : (integralPow (K := K) f n).FG := by
  refine (Submodule.fg_span_singleton ((algebraMap R K f ^ n)⁻¹)).of_le fun x hx ↦ ?_
  obtain ⟨-, r, hr⟩ := mem_integralPow.mp hx
  have : algebraMap R K f ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hf)
  refine Submodule.mem_span_singleton.mpr ⟨r, ?_⟩
  rw [Algebra.smul_def, hr, Algebra.smul_def, map_pow]
  field_simp
private def TauCeti.Ring.integralPowColon (f : R) (n : ℕ) : Ideal R :=
  (integralPow (K := K) f n).colon (integralPow (K := K) f (n + 1))
private theorem TauCeti.Ring.integralPowColon_mono (f : R) : Monotone (integralPowColon (K := K) f) :=
  monotone_nat_of_le_succ fun n r hr ↦ Submodule.mem_colon.mpr fun x hx ↦ by
    obtain ⟨hxi, -⟩ := mem_integralPow.mp hx
    obtain ⟨-, s, hs⟩ := mem_integralPow.mp
      (Submodule.mem_colon.mp hr _ (smul_mem_integralPow hx))
    exact mem_integralPow.mpr ⟨hxi.smul r, s, by
      rw [hs, smul_comm r f x, smul_smul, ← pow_succ]⟩
private theorem TauCeti.Ring.exists_not_integralPowColon_le [IsDomain R] [IsNoetherianRing R]
    [IsFractionRing R K] {f : R} (hf : f ≠ 0) (p : Ideal R) [p.IsPrime]
    [Algebra (Localization.AtPrime p) K] [IsScalarTower R (Localization.AtPrime p) K]
    [Module.Finite (Localization.AtPrime p) (integralClosure (Localization.AtPrime p) K)]
    (hfK : ∀ x : K, IsIntegral R x → ∃ n, x ∈ integralPow f n) :
    ∃ n, ¬ integralPowColon (K := K) f n ≤ p := by
  classical
  let Rₚ := Localization.AtPrime p
  obtain ⟨Y, hY⟩ := Module.Finite.fg_top (R := Rₚ) (M := integralClosure Rₚ K)
  choose s hs using fun y : integralClosure Rₚ K ↦
    y.2.exists_multiple_integral_of_isLocalization p.primeCompl (y : K)
  let T : Finset K := Y.image fun y ↦ (s y : R) • (y : K)
  have hspan (z : K) (hz : IsIntegral R z) : z ∈ Submodule.span Rₚ (T : Set K) := by
    have hz' : (⟨z, hz.tower_top⟩ : integralClosure Rₚ K) ∈ Submodule.span Rₚ (Y : Set _) :=
      hY ▸ Submodule.mem_top
    have := Submodule.mem_map_of_mem (f := (integralClosure Rₚ K).val.toLinearMap) hz'
    rw [← Submodule.span_image] at this
    refine Submodule.span_le.mpr ?_ this
    rintro _ ⟨y, hy, rfl⟩
    have hmem : ((s y : R) • (y : K)) ∈ Submodule.span Rₚ (T : Set K) :=
      Submodule.subset_span (Finset.mem_image_of_mem _ hy)
    have heq : (y : K) = IsLocalization.mk' Rₚ (1 : R) (s y) • ((s y : R) • (y : K)) := by
      rw [← algebraMap_smul Rₚ (s y : R) (y : K), smul_smul, IsLocalization.mk'_spec, map_one,
        one_smul]
    simp only [AlgHom.toLinearMap_apply, Subalgebra.coe_val, SetLike.mem_coe]
    rw [heq]
    exact Submodule.smul_mem _ _ hmem
  obtain ⟨n, hn⟩ : ∃ n, (T : Set K) ⊆ (integralPow f n : Submodule R K) := by
    choose! N hN using fun t (ht : t ∈ T) ↦ hfK t <| by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ht
      simpa only [Submonoid.smul_def] using hs y
    exact ⟨T.sup N, fun t ht ↦ integralPow_mono f (Finset.le_sup ht) (hN t ht)⟩
  obtain ⟨u, hu, hzu⟩ := (fg_integralPow (K := K) hf (n + 1)).exists_smul_mem_of_le_span
    p.primeCompl fun z hz ↦ Submodule.span_mono hn (hspan z (mem_integralPow.mp hz).1)
  exact ⟨n, fun hle ↦ Ideal.mem_primeCompl_iff.mp hu (hle (Submodule.mem_colon.mpr hzu))⟩
theorem TauCeti.Ring.IsN1.of_isIntegrallyClosed_localization_away_of_isN1_localization_atPrime [IsDomain R]
    [IsNoetherianRing R] {f : R} (hf : f ≠ 0) (hfn : IsIntegrallyClosed (Localization.Away f))
    (H : ∀ (m : Ideal R) [m.IsMaximal], IsN1 (Localization.AtPrime m)) : IsN1 R := by
  let K := FractionRing R
  have hfK (x : K) (hx : IsIntegral R x) : ∃ n, x ∈ integralPow f n := by
    let := Localization.Away.algebraOfIsFractionRing K hf
    have := Localization.Away.isScalarTower_of_isFractionRing K hf
    have := Localization.Away.isFractionRing K hf
    obtain ⟨y, rfl⟩ :=
      (IsIntegrallyClosed.isIntegral_iff (R := Localization.Away f) (K := K)).mp hx.tower_top
    obtain ⟨⟨r, s⟩, hy⟩ := IsLocalization.surj (Submonoid.powers f) y
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
    refine ⟨n, mem_integralPow.mpr ⟨hx, r, ?_⟩⟩
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R (Localization.Away f) K r,
      IsScalarTower.algebraMap_apply R (Localization.Away f) K (f ^ n), ← map_mul, mul_comm, hn,
      hy]
  have hmono := integralPowColon_mono (K := K) f
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R)
    ⟨integralPowColon (K := K) f, hmono⟩
  have htop : integralPowColon (K := K) f N = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨n, hn⟩ := exists_not_integralPowColon_le hf m hfK
    exact hn ((hmono (le_max_left n N)).trans ((hN _ (le_max_right n N)).symm.le.trans hle))
  have hA (n : ℕ) : integralPow (K := K) f n ≤ integralPow f N := by
    rcases le_total n N with h | h
    · exact integralPow_mono f h
    induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      intro x hx
      have h1 : (1 : R) ∈ integralPowColon (K := K) f n := by
        have : integralPowColon (K := K) f N = integralPowColon f n := hN n hn
        rw [← this, htop]
        exact Submodule.mem_top
      exact ih (by simpa using Submodule.mem_colon.mp h1 x hx)
  have hfg : (integralClosure R K).toSubmodule.FG := by
    have : (integralClosure R K).toSubmodule = integralPow f N :=
      le_antisymm (fun x hx ↦ (hfK x hx).elim fun n hn ↦ hA n hn) inf_le_left
    rw [this]
    exact fg_integralPow hf N
  have := Module.Finite.iff_fg.mpr hfg
  exact IsN1.of_finite_integralClosure K
end LocalCriterion
theorem TauCeti.Ring.isN1_iff_exists_isIntegrallyClosed_localization_away_and_isN1_localization_atPrime
    [IsDomain R] [IsNoetherianRing R] :
    IsN1 R ↔ (∃ f : R, f ≠ 0 ∧ IsIntegrallyClosed (Localization.Away f)) ∧
      ∀ (m : Ideal R) [m.IsMaximal], IsN1 (Localization.AtPrime m) :=
  ⟨fun _ ↦ ⟨IsN1.exists_isIntegrallyClosed_localization_away, fun _ _ ↦ inferInstance⟩,
    fun ⟨⟨_, hf, hfn⟩, H⟩ ↦
      .of_isIntegrallyClosed_localization_away_of_isN1_localization_atPrime hf hfn H⟩
end
end
end

-- TauCeti.RingTheory.MvPolynomial.IntegrallyClosed
section
open MvPolynomial
section
namespace TauCeti.MvPolynomial
noncomputable local instance instAlgebramvpolynomialAt646L3 {R0 S0 I0 : Type*} [CommSemiring R0] [CommSemiring S0] [Algebra R0 S0] :
    Algebra (MvPolynomial I0 R0) (MvPolynomial I0 S0) :=
  MvPolynomial.algebraMvPolynomial
instance isIntegrallyClosed {σ R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    IsIntegrallyClosed (MvPolynomial σ R) := by
  let K := FractionRing R
  have : IsIntegrallyClosed (MvPolynomial σ K) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  suffices IsIntegrallyClosedIn (MvPolynomial σ R) (MvPolynomial σ K) from
    .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ (MvPolynomial σ K)
  refine isIntegrallyClosedIn_iff.mpr ⟨map_injective _ (IsFractionRing.injective _ _), ?_⟩
  refine fun {f} hf ↦ (mem_range_map_iff_coeffs_subset (f := algebraMap R K)).mpr ?_
  intro c hc
  obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.mp hc
  exact IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_iff_isIntegral_coeff.mp hf n)
end TauCeti.MvPolynomial
end
end

-- TauCeti.LinearAlgebra.Dimension.BaseChange
section
section
namespace IsBaseChange
variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
variable [IsScalarTower R S N] {f : M →ₗ[R] N}
theorem finite (hf : IsBaseChange S f) [Module.Finite R M] : Module.Finite S N :=
  Module.Finite.equiv hf.equiv
theorem finrank_eq_of_free (hf : IsBaseChange S f) [Nontrivial S] [Module.Free R M] :
    Module.finrank S N = Module.finrank R M := by
  have := (algebraMap R S).domain_nontrivial
  rw [← hf.equiv.finrank_eq, Module.finrank_baseChange]
end IsBaseChange
end
end

-- TauCeti.RingTheory.MvPolynomial.Basic
section
section
namespace TauCeti
noncomputable local instance instAlgebramvpolynomialAt648L2 {R0 S0 I0 : Type*} [CommSemiring R0] [CommSemiring S0] [Algebra R0 S0] :
    Algebra (MvPolynomial I0 R0) (MvPolynomial I0 S0) :=
  MvPolynomial.algebraMvPolynomial
theorem MvPolynomial.finite_map {σ R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.Finite) : (MvPolynomial.map (σ := σ) f).Finite := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Module.Finite R S := hf
  have h : Module.Finite (MvPolynomial σ R) (MvPolynomial σ S) :=
    IsBaseChange.finite
      (Algebra.IsPushout.out (R := R) (S := MvPolynomial σ R) (R' := S) (S' := MvPolynomial σ S))
  exact h
end TauCeti
end
end

-- TauCeti.Data.Finsupp.DivMod
section
section
namespace Finsupp
variable {σ : Type*} (p : ℕ)
theorem nsmul_mapRange_div_add_mapRange_mod (α : σ →₀ ℕ) :
    p • α.mapRange (· / p) (Nat.zero_div p) + α.mapRange (· % p) (Nat.zero_mod p) = α := by
  ext i
  simp [Nat.div_add_mod]
section ModDivEquiv
variable [NeZero p]
noncomputable def modDivEquiv : (σ →₀ ℕ) ≃ (σ →₀ Fin p) × (σ →₀ ℕ) where
  toFun α := (α.mapRange (Fin.ofNat p) (Fin.ofNat_zero p), α.mapRange (· / p) (Nat.zero_div p))
  invFun βγ := βγ.1.mapRange Fin.val (Fin.val_zero p) + p • βγ.2
  left_inv α := by
    ext i
    simp [Nat.mod_add_div]
  right_inv βγ := by
    have hp : 0 < p := Nat.pos_of_neZero p
    ext i
    · simp [Nat.mod_eq_of_lt (βγ.1 i).isLt]
    · simp [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (βγ.1 i).isLt]
@[simp]
theorem modDivEquiv_apply_fst (α : σ →₀ ℕ) :
    (modDivEquiv p α).1 = α.mapRange (Fin.ofNat p) (Fin.ofNat_zero p) :=
  (rfl)
@[simp]
theorem modDivEquiv_apply_snd (α : σ →₀ ℕ) :
    (modDivEquiv p α).2 = α.mapRange (· / p) (Nat.zero_div p) :=
  (rfl)
@[simp]
theorem modDivEquiv_symm_apply (βγ : (σ →₀ Fin p) × (σ →₀ ℕ)) :
    (modDivEquiv p).symm βγ = βγ.1.mapRange Fin.val (Fin.val_zero p) + p • βγ.2 :=
  (rfl)
theorem modDivEquiv_nsmul_add (γ α : σ →₀ ℕ) :
    modDivEquiv p (p • γ + α) = ((modDivEquiv p α).1, γ + (modDivEquiv p α).2) := by
  have hp : 0 < p := Nat.pos_of_neZero p
  ext i
  · simp
  · simp [Nat.mul_add_div hp]
end ModDivEquiv
end Finsupp
end
end

-- TauCeti.RingTheory.RingHom.Basis
section
section
namespace RingHom
section Semiring
variable {A B ι : Type*} [CommSemiring A] [CommSemiring B] (φ : A →+* B) (L : B ≃+ (ι →₀ A))
  (hL : ∀ a b, L (φ a * b) = a • L b)
include hL
noncomputable def basisOfAddEquiv : letI := φ.toAlgebra; Module.Basis ι A B :=
  letI := φ.toAlgebra
  .ofRepr { L with
    map_smul' a b := by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hL a b }
@[simp]
theorem basisOfAddEquiv_repr_apply (b : B) :
    letI := φ.toAlgebra; (basisOfAddEquiv φ L hL).repr b = L b := by
  simp [basisOfAddEquiv]
@[simp]
theorem basisOfAddEquiv_apply (i : ι) :
    letI := φ.toAlgebra; basisOfAddEquiv φ L hL i = L.symm (Finsupp.single i 1) := by
  simp [basisOfAddEquiv]
end Semiring
section Ring
variable {A B ι : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (L : B ≃+ (ι →₀ A))
  (hL : ∀ a b, L (φ a * b) = a • L b)
include hL
theorem flat_of_addEquiv : φ.Flat :=
  letI := φ.toAlgebra
  have := Module.Free.of_basis (basisOfAddEquiv φ L hL)
  Module.Flat.of_free
theorem finrank_of_addEquiv : φ.finrank = fun _ ↦ Nat.card ι := by
  ext x
  let := φ.toAlgebra
  have := Module.Free.of_basis (basisOfAddEquiv φ L hL)
  have : Nontrivial A := x.nontrivial
  rw [RingHom.finrank, Module.rankAtStalk_eq_finrank_of_free,
    Module.finrank_eq_nat_card_basis (basisOfAddEquiv φ L hL), Pi.natCast_apply, Nat.cast_id]
end Ring
end RingHom
end
end

-- TauCeti.RingTheory.MvPolynomial.Expand
section
open MvPolynomial
section
section
namespace TauCeti
end TauCeti
open TauCeti
private theorem TauCeti.MvPolynomial.monomial_mem_span_monomial_lt {σ R : Type*} [CommSemiring R]
    [Finite σ]
    {n : ℕ} (hn : 0 < n) (d : σ →₀ ℕ) (r : R) :
    MvPolynomial.monomial d r ∈
      Submodule.span (MvPolynomial.expand (σ := σ) (R := R) n).range
        (Set.range fun β : σ → Fin n =>
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (β i : ℕ)) (1 : R)) := by
  classical
  have hexp :
      n • (Finsupp.equivFunOnFinite.symm fun i => d i / n)
        + (Finsupp.equivFunOnFinite.symm fun i =>
            ((⟨d i % n, Nat.mod_lt _ hn⟩ : Fin n) : ℕ)) = d := by
    ext i
    simp [Nat.div_add_mod]
  have hmem :
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i =>
          ((⟨d i % n, Nat.mod_lt _ hn⟩ : Fin n) : ℕ)) (1 : R) ∈
        Submodule.span (MvPolynomial.expand (σ := σ) (R := R) n).range
          (Set.range fun β : σ → Fin n =>
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (β i : ℕ)) (1 : R)) :=
    Submodule.subset_span ⟨fun i => ⟨d i % n, Nat.mod_lt _ hn⟩, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : (MvPolynomial.expand (σ := σ) (R := R) n).range,
      (a : MvPolynomial σ R)
        = (MvPolynomial.expand (σ := σ) (R := R) n)
            (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => d i / n) r) :=
    ⟨⟨_, AlgHom.mem_range_self _ _⟩, rfl⟩
  have key : (MvPolynomial.monomial d r : MvPolynomial σ R)
      = (MvPolynomial.expand (σ := σ) (R := R) n)
            (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => d i / n) r) *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i =>
            ((⟨d i % n, Nat.mod_lt _ hn⟩ : Fin n) : ℕ)) (1 : R) := by
    rw [MvPolynomial.expand_monomial, MvPolynomial.monomial_mul_monomial, mul_one, hexp]
  rw [key, ← ha]
  exact Submodule.smul_mem _ a hmem
theorem TauCeti.MvPolynomial.span_monomial_lt_eq_top {σ R : Type*} [CommSemiring R] [Finite σ] {n : ℕ}
    (hn : 0 < n) :
    Submodule.span (MvPolynomial.expand (σ := σ) (R := R) n).range
      (Set.range fun β : σ → Fin n =>
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (β i : ℕ)) (1 : R)) = ⊤ := by
  rw [eq_top_iff]
  rintro f -
  exact MvPolynomial.induction_on' f (fun d r => MvPolynomial.monomial_mem_span_monomial_lt hn d r)
    (fun p q hp hq => Submodule.add_mem _ hp hq)
theorem TauCeti.MvPolynomial.finite_expand {σ R : Type*} [CommRing R] [Finite σ] {n : ℕ} (hn : 0 < n) :
    (MvPolynomial.expand (σ := σ) (R := R) n).toRingHom.Finite := by
  classical
  have hfin : Module.Finite (MvPolynomial.expand (σ := σ) (R := R) n).range
      (MvPolynomial σ R) :=
    Module.Finite.of_fg_top (Submodule.fg_def.2 ⟨_, Set.finite_range _,
      MvPolynomial.span_monomial_lt_eq_top hn⟩)
  have h₁ : ((MvPolynomial.expand (σ := σ) (R := R) n).rangeRestrict.toRingHom).Finite :=
    RingHom.Finite.of_surjective _ (AlgHom.rangeRestrict_surjective _)
  have h₂ : ((MvPolynomial.expand (σ := σ) (R := R) n).range.val.toRingHom).Finite := hfin
  have hfac : (MvPolynomial.expand (σ := σ) (R := R) n).toRingHom
      = ((MvPolynomial.expand (σ := σ) (R := R) n).range.val.toRingHom).comp
        ((MvPolynomial.expand (σ := σ) (R := R) n).rangeRestrict.toRingHom) :=
    congrArg AlgHom.toRingHom
      (MvPolynomial.expand (σ := σ) (R := R) n).val_comp_rangeRestrict.symm
  rw [hfac]
  exact RingHom.Finite.comp h₂ h₁
theorem TauCeti.MvPolynomial.exists_pow_eq_map_expand {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : ℕ) [ExpChar S p] (n : ℕ) {g : MvPolynomial σ R}
    (hg : ∀ i ∈ g.support, ∃ d : S, d ^ p ^ n = f (g.coeff i)) :
    ∃ h : MvPolynomial σ S, h ^ p ^ n = MvPolynomial.map f (MvPolynomial.expand (p ^ n) g) := by
  classical
  have hg' : ∀ i : σ →₀ ℕ, ∃ d : S, i ∈ g.support → d ^ p ^ n = f (g.coeff i) := by
    intro i
    by_cases hi : i ∈ g.support
    · obtain ⟨d, hd⟩ := hg i hi
      exact ⟨d, fun _ ↦ hd⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose d hd using hg'
  refine ⟨∑ α ∈ g.support, MvPolynomial.monomial α (d α), ?_⟩
  have hmap : MvPolynomial.map (iterateFrobenius S p n)
      (∑ α ∈ g.support, MvPolynomial.monomial α (d α)) = MvPolynomial.map f g := by
    rw [map_sum]
    conv_rhs => rw [MvPolynomial.as_sum g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.map_monomial, iterateFrobenius_def, hd α hα]
  rw [← MvPolynomial.map_iterateFrobenius_expand (p := p) _ n, MvPolynomial.map_expand, hmap,
    ← MvPolynomial.map_expand]
section
namespace TauCeti.MvPolynomial
end TauCeti.MvPolynomial
open TauCeti.MvPolynomial
section Repr
variable (σ R : Type*) [CommSemiring R] (n : ℕ) [NeZero n]
private noncomputable def TauCeti.MvPolynomial.expandRepr : MvPolynomial σ R ≃+ ((σ →₀ Fin n) →₀ MvPolynomial σ R) :=
  AddMonoidAlgebra.coeffAddEquiv.trans <|
    (Finsupp.domCongr (Finsupp.modDivEquiv (σ := σ) n)).trans <|
    Finsupp.curryAddEquiv.trans <| Finsupp.mapRange.addEquiv AddMonoidAlgebra.coeffAddEquiv.symm
variable {σ R n}
private theorem TauCeti.MvPolynomial.expandRepr_monomial (d : σ →₀ ℕ) (r : R) :
    expandRepr σ R n (monomial d r) =
      Finsupp.single (Finsupp.modDivEquiv n d).1 (monomial (Finsupp.modDivEquiv n d).2 r) := by
  simp [expandRepr, ← single_eq_monomial]
private theorem MvPolynomial.expandRepr_expand_mul (a b : MvPolynomial σ R) :
    expandRepr σ R n (expand n a * b) = a • expandRepr σ R n b := by
  induction a using MvPolynomial.induction_on' with
  | monomial γ r =>
    induction b using MvPolynomial.induction_on' with
    | monomial d s =>
      rw [expand_monomial, monomial_mul_monomial, expandRepr_monomial,
        Finsupp.modDivEquiv_nsmul_add, expandRepr_monomial, Finsupp.smul_single, smul_eq_mul,
        monomial_mul_monomial]
    | add b₁ b₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, smul_add]
  | add a₁ a₂ h₁ h₂ => rw [map_add, add_mul, map_add, h₁, h₂, add_smul]
variable (σ R n) in
noncomputable def TauCeti.MvPolynomial.basisExpand :
    @Module.Basis (σ →₀ Fin n) (MvPolynomial σ R) (MvPolynomial σ R) _ _
      (expand n : MvPolynomial σ R →ₐ[R] _).toRingHom.toAlgebra.toModule :=
  RingHom.basisOfAddEquiv _ (expandRepr σ R n) expandRepr_expand_mul
@[simp]
theorem TauCeti.MvPolynomial.basisExpand_apply (β : σ →₀ Fin n) :
    basisExpand σ R n β = monomial (β.mapRange Fin.val (Fin.val_zero n)) 1 := by
  have hβ : Finsupp.modDivEquiv n (β.mapRange Fin.val (Fin.val_zero n)) = (β, 0) :=
    (Equiv.eq_symm_apply _).1 (by simp)
  rw [basisExpand, RingHom.basisOfAddEquiv_apply, AddEquiv.symm_apply_eq, expandRepr_monomial, hβ,
    ← C_apply, C_1]
end Repr
variable {σ R : Type*} [CommRing R] {n : ℕ}
theorem TauCeti.MvPolynomial.flat_expand (hn : 0 < n) : (expand n : MvPolynomial σ R →ₐ[R] _).toRingHom.Flat :=
  have : NeZero n := ⟨hn.ne'⟩
  RingHom.flat_of_addEquiv _ _ expandRepr_expand_mul
theorem TauCeti.MvPolynomial.finitePresentation_expand [Finite σ] (n : ℕ) :
    (expand n : MvPolynomial σ R →ₐ[R] _).toRingHom.FinitePresentation := by
  refine .of_comp_finiteType (algebraMap R (MvPolynomial σ R)) ?_
    (RingHom.finiteType_algebraMap.2 inferInstance)
  rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
  exact RingHom.finitePresentation_algebraMap.2 inferInstance
theorem TauCeti.MvPolynomial.finrank_expand [Finite σ] (hn : 0 < n) :
    (expand n : MvPolynomial σ R →ₐ[R] _).toRingHom.finrank = fun _ ↦ n ^ Nat.card σ := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [RingHom.finrank_of_addEquiv _ _ expandRepr_expand_mul,
    Nat.card_congr Finsupp.equivFunOnFinite, Nat.card_fun, Nat.card_fin]
end
end
end
end

-- TauCeti.FieldTheory.IntermediateField.Adjoin.Roots
section
section
universe u
namespace TauCeti
theorem exists_finiteDimensional_forall_exists_pow_eq (F : Type u) [Field F] (s : Finset F)
    {n : ℕ} (hn : 0 < n) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra F E),
      FiniteDimensional F E ∧ ∀ c ∈ s, ∃ d : E, d ^ n = algebraMap F E c := by
  classical
  choose d hd using fun c : F ↦
    IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) c) hn
  exact ⟨IntermediateField.adjoin F (s.image d : Set (AlgebraicClosure F)), inferInstance,
    inferInstance, IntermediateField.finiteDimensional_adjoin fun x _ ↦
      Algebra.IsIntegral.isIntegral x,
    fun c hc ↦ ⟨⟨d c, IntermediateField.subset_adjoin F _ (Finset.mem_image_of_mem d hc)⟩,
      Subtype.ext (by simpa using hd c)⟩⟩
end TauCeti
end
end

-- TauCeti.FieldTheory.PurelyInseparable.Embedding
section
section
universe u
namespace TauCeti
theorem IsPurelyInseparable.nonempty_algHom_of_forall_exists_pow_eq (K M : Type*) [Field K]
    [Field M] [Algebra K M] [IsPurelyInseparable.HasExponent K M] (p : ℕ) [ExpChar K p] {n : ℕ}
    (hn : IsPurelyInseparable.exponent K M ≤ n) (K' : Type*) [Field K'] [Algebra K K']
    {s : Set M} (hs : IntermediateField.adjoin K s = ⊤)
    (h : ∀ x ∈ s, ∃ y : K',
      y ^ p ^ n = algebraMap K K' (IsPurelyInseparable.iterateFrobenius K M p hn x)) :
    Nonempty (M →ₐ[K] K') := by
  classical
  have : ExpChar K' p := expChar_of_injective_algebraMap (algebraMap K K').injective p
  set φ := IsPurelyInseparable.iterateFrobenius K M p hn with hφ
  set ψ := iterateFrobenius K' p n
  set θ : M →+* K' := (algebraMap K K').comp φ with hθ
  have hψ_apply : ∀ y : K', ψ y = y ^ p ^ n := fun y ↦
    iterateFrobenius_def (R := K') (p := p) (n := n) (x := y)
  have hKθ : ∀ a : K, θ (algebraMap K M a) = ψ (algebraMap K K' a) := fun a ↦ by
    rw [hθ, RingHom.comp_apply, hφ, IsPurelyInseparable.iterateFrobenius_algebraMap, hψ_apply,
      map_pow]
  have hKmem : ∀ a : K, algebraMap K M a ∈ Subfield.comap θ ψ.fieldRange := fun a ↦
    RingHom.mem_fieldRange.mpr ⟨algebraMap K K' a, (hKθ a).symm⟩
  set G : IntermediateField K M :=
    (Subfield.comap θ ψ.fieldRange).toIntermediateField hKmem
  have hsG : s ⊆ (G : Set M) := by
    intro x hx
    obtain ⟨y, hy⟩ := h x hx
    exact RingHom.mem_fieldRange.mpr ⟨y, by simpa [hθ, hφ, hψ_apply] using hy⟩
  have hGtop : G = ⊤ := by
    rw [eq_top_iff, ← hs]
    exact IntermediateField.adjoin_le_iff.mpr hsG
  have hgood : ∀ x : M, θ x ∈ ψ.fieldRange := by
    intro x
    have hx : x ∈ G := by rw [hGtop]; exact IntermediateField.mem_top
    exact hx
  let σ : M →+* K' :=
    (ψ.rangeRestrictFieldEquiv.symm.toRingHom).comp (θ.codRestrict ψ.fieldRange hgood)
  have hσ : ∀ x : M, ψ (σ x) = θ x := fun x ↦
    RingHom.rangeRestrictFieldEquiv_apply_symm_apply ψ _
  exact ⟨{ toRingHom := σ
           commutes' := fun a ↦ ψ.injective ((hσ _).trans (hKθ a)) }⟩
end TauCeti
end
end

-- TauCeti.FieldTheory.PurelyInseparable.Exponent
section
open IsPurelyInseparable
section
namespace TauCeti.IsPurelyInseparable
theorem exists_basis_iterateFrobenius_eq_algebraMap (A K L : Type*) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [HasExponent K L] (p : ℕ) [ExpChar K p] {n : ℕ} (hn : exponent K L ≤ n) :
    ∃ (m : ℕ) (b : Module.Basis (Fin m) K L) (g : Fin m → A), ∀ j,
      algebraMap A K (g j) = iterateFrobenius K L p hn (b j) := by
  let b₀ := Module.finBasis K L
  choose a s hs has using fun j ↦ IsFractionRing.div_surjective (A := A)
    (iterateFrobenius K L p hn (b₀ j))
  have hs0 (j) : algebraMap A K (s j) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hs j)
  let b := b₀.unitsSMul fun j ↦ Units.mk0 _ (hs0 j)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_pos (expChar_pos K p) n).ne'
  refine ⟨_, b, fun j ↦ s j ^ k * a j, fun j ↦ ?_⟩
  have hscale : iterateFrobenius K L p hn (b j) =
      algebraMap A K (s j) ^ p ^ n * iterateFrobenius K L p hn (b₀ j) := by
    simp [b, Module.Basis.unitsSMul_apply, Units.smul_def, Algebra.smul_def,
      iterateFrobenius_algebraMap]
  rw [hscale, ← has j, hk, map_mul, map_pow]
  field_simp [hs0 j]
  ring
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [IsPurelyInseparable K L]
  [FiniteDimensional K L] (p : ℕ) [ExpChar K p]
theorem pow_mem_of_finrank_le_pow {n : ℕ} (h : Module.finrank K L ≤ p ^ n) (a : L) :
    a ^ p ^ n ∈ (algebraMap K L).range := by
  rcases ‹ExpChar K p› with _ | ⟨hp⟩
  ·
    obtain ⟨k, hk⟩ := IsPurelyInseparable.pow_mem K 1 a
    simpa using hk
  ·
    have he : elemExponent K a ≤ n := by
      have h1 := minpoly.natDegree_le (A := K) a
      rw [minpoly_natDegree_eq' K p a] at h1
      exact (Nat.pow_le_pow_iff_right hp.one_lt).1 (h1.trans h)
    obtain ⟨b, hb⟩ := elemExponent_def' K p a
    exact ⟨b ^ p ^ (n - elemExponent K a), by
      rw [map_pow, hb, ← pow_mul, ← pow_add, Nat.add_sub_cancel' he]⟩
theorem exponent_le_of_finrank_le_pow {n : ℕ} (h : Module.finrank K L ≤ p ^ n) :
    exponent K L ≤ n := by
  by_contra hn
  obtain ⟨a, ha⟩ := exponent_min' p (not_le.1 hn)
  exact ha (pow_mem_of_finrank_le_pow K L p h a)
end TauCeti.IsPurelyInseparable
end
end

-- TauCeti.RingTheory.IntegralClosure.PurelyInseparable
section
section
section
namespace TauCeti
end TauCeti
open TauCeti
universe u
theorem IsIntegral.exists_algebraMap_eq_iterateFrobenius {A K M : Type*} [CommRing A]
    [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] [Field M] [Algebra K M]
    [Algebra A M] [IsScalarTower A K M] [IsPurelyInseparable.HasExponent K M]
    (p : ℕ) [ExpChar K p] {n : ℕ} (hn : IsPurelyInseparable.exponent K M ≤ n) {x : M}
    (hx : IsIntegral A x) :
    ∃ a : A, algebraMap A K a = IsPurelyInseparable.iterateFrobenius K M p hn x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.tower_bot (algebraMap K M).injective ?_)
  rw [IsPurelyInseparable.algebraMap_iterateFrobenius]
  exact hx.pow _
theorem TauCeti.IsIntegralClosure.finite_of_forall_exists_pow_eq (A K M C A' K' : Type*) [CommRing A]
    [IsNoetherianRing A] [Field K] [Field M] [Algebra A K] [Algebra K M]
    [Algebra A M] [IsScalarTower A K M] [CommRing C] [Algebra A C] [Algebra C M]
    [IsScalarTower A C M] [IsIntegralClosure C A M] [CommRing A'] [Field K'] [Algebra A A']
    [Module.Finite A A'] [Algebra A' K'] [Algebra A K'] [Algebra K K'] [IsScalarTower A A' K']
    [IsScalarTower A K K'] [IsIntegralClosure A' A K']
    [IsPurelyInseparable.HasExponent K M] (p : ℕ) [ExpChar K p] {n : ℕ}
    (hn : IsPurelyInseparable.exponent K M ≤ n) {s : Set M}
    (hs : IntermediateField.adjoin K s = ⊤)
    (h : ∀ x ∈ s, ∃ y : A', algebraMap A' K' y ^ p ^ n =
      algebraMap K K' (IsPurelyInseparable.iterateFrobenius K M p hn x)) :
    Module.Finite A C := by
  obtain ⟨ι⟩ := IsPurelyInseparable.nonempty_algHom_of_forall_exists_pow_eq K M p hn K' hs
    fun x hx ↦ ((h x hx).elim fun y hy ↦ ⟨algebraMap A' K' y, hy⟩)
  have := IsIntegralClosure.isIntegral_algebra A (A := C) M
  exact IsIntegralClosure.finite_of_injective (C' := A')
    ((ι.restrictScalars A).comp (IsScalarTower.toAlgHom A C M))
    (ι.toRingHom.injective.comp (IsIntegralClosure.algebraMap_injective C A M))
private theorem TauCeti.exists_finite_forall_coeff_exists_pow_eq {R : Type u} [CommRing R] [IsDomain R]
    [Ring.IsJapanese R] {σ ι : Type*} [Finite ι] (g : ι → MvPolynomial σ R) {m : ℕ} (hm : 0 < m) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : Algebra R R'),
      Module.Finite R R' ∧ IsIntegrallyClosed R' ∧ Function.Injective (algebraMap R R') ∧
      ∀ j, ∀ d ∈ (g j).support, ∃ y : R', y ^ m = algebraMap R R' ((g j).coeff d) := by
  classical
  have := Fintype.ofFinite ι
  let F := FractionRing R
  obtain ⟨F', _, _, _, hroot⟩ := exists_finiteDimensional_forall_exists_pow_eq F
    (Finset.univ.biUnion fun j ↦ (g j).support.image fun d ↦ algebraMap R F ((g j).coeff d)) hm
  let _ : Algebra R F' := ((algebraMap F F').comp (algebraMap R F)).toAlgebra
  have : IsScalarTower R F F' := .of_algebraMap_eq' rfl
  have hRF' : Function.Injective (algebraMap R F') := by
    rw [IsScalarTower.algebraMap_eq R F F']
    exact (algebraMap F F').injective.comp (IsFractionRing.injective R F)
  refine ⟨integralClosure R F', inferInstance, inferInstance, inferInstance,
    Ring.IsJapanese.finite_integralClosure F F',
    integralClosure.isIntegrallyClosedOfFiniteExtension F, fun x y hxy ↦ hRF' ?_,
    fun j d hd ↦ ?_⟩
  · simpa using congrArg (algebraMap (integralClosure R F') F') hxy
  obtain ⟨y, hy⟩ := hroot _ (Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩)
  rw [← IsScalarTower.algebraMap_apply] at hy
  exact ⟨⟨y, IsIntegral.of_pow hm (hy ▸ isIntegral_algebraMap)⟩, Subtype.ext (by simpa using hy)⟩
private theorem TauCeti.adjoin_range_eq_top_of_basis {K M ι : Type*} [Field K] [Field M] [Algebra K M]
    (b : Module.Basis ι K M) : IntermediateField.adjoin K (Set.range b) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦
    (Submodule.span_le (p := (IntermediateField.adjoin K (Set.range b)).toSubmodule)).mpr
      (IntermediateField.subset_adjoin K _) (b.mem_span x)
theorem TauCeti.IsIntegralClosure.finite_mvPolynomial_of_isPurelyInseparable (R : Type*) [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [Ring.IsJapanese R]
    {σ : Type*} [Finite σ] (K M : Type*) [Field K] [Field M] [Algebra (MvPolynomial σ R) K]
    [IsFractionRing (MvPolynomial σ R) K] [Algebra K M] [Algebra (MvPolynomial σ R) M]
    [IsScalarTower (MvPolynomial σ R) K M] [IsPurelyInseparable K M] [FiniteDimensional K M]
    (C : Type*) [CommRing C] [Algebra (MvPolynomial σ R) C] [Algebra C M]
    [IsScalarTower (MvPolynomial σ R) C M] [IsIntegralClosure C (MvPolynomial σ R) M] :
    Module.Finite (MvPolynomial σ R) C := by
  classical
  obtain ⟨p, _⟩ := ExpChar.exists R
  have _ : ExpChar K p := expChar_of_injective_algebraMap
    (IsFractionRing.injective (MvPolynomial σ R) K) p
  set n := IsPurelyInseparable.exponent K M
  obtain ⟨m, b, g, hgg⟩ :=
    IsPurelyInseparable.exists_basis_iterateFrobenius_eq_algebraMap (MvPolynomial σ R) K M p
      (le_refl n)
  obtain ⟨R', _, _, _, hR'fin, _, hR'inj, hR'root⟩ :=
    exists_finite_forall_coeff_exists_pow_eq g (pow_pos (expChar_pos K p) n)
  have _ : ExpChar R' p := expChar_of_injective_algebraMap hR'inj p
  set f : MvPolynomial σ R →+* MvPolynomial σ R' :=
    (MvPolynomial.map (algebraMap R R')).comp
      (MvPolynomial.expand (σ := σ) (R := R) (p ^ n)).toRingHom
  have hfinj : Function.Injective f :=
    (MvPolynomial.map_injective _ hR'inj).comp
      (MvPolynomial.expand_injective (pow_pos (expChar_pos K p) n))
  have hffin : f.Finite :=
    RingHom.Finite.comp (MvPolynomial.finite_map (RingHom.finite_algebraMap.mpr hR'fin))
      (MvPolynomial.finite_expand (pow_pos (expChar_pos K p) n))
  let _ : Algebra (MvPolynomial σ R) (MvPolynomial σ R') := f.toAlgebra
  have : Module.Finite (MvPolynomial σ R) (MvPolynomial σ R') := hffin
  have hPK' : Function.Injective
      (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R'))) :=
    (IsFractionRing.injective (MvPolynomial σ R') _).comp hfinj
  let _ : Algebra K (FractionRing (MvPolynomial σ R')) := (IsFractionRing.lift hPK').toAlgebra
  have : IsScalarTower (MvPolynomial σ R) K (FractionRing (MvPolynomial σ R')) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap hPK' x).symm
  refine IsIntegralClosure.finite_of_forall_exists_pow_eq (MvPolynomial σ R) K M C
    (MvPolynomial σ R') (FractionRing (MvPolynomial σ R')) p (le_refl n)
    (s := Set.range b) ?_ ?_
  · exact adjoin_range_eq_top_of_basis b
  ·
    rintro _ ⟨j, rfl⟩
    obtain ⟨y, hy⟩ := MvPolynomial.exists_pow_eq_map_expand (algebraMap R R') p n
      (g := g j) (hR'root j)
    refine ⟨y, ?_⟩
    rw [← map_pow, hy]
    have hfg : MvPolynomial.map (algebraMap R R') (MvPolynomial.expand (p ^ n) (g j))
        = algebraMap (MvPolynomial σ R) (MvPolynomial σ R') (g j) := by
      rw [RingHom.algebraMap_toAlgebra]
      rfl
    rw [hfg, ← IsScalarTower.algebraMap_apply, ← hgg j, ← IsScalarTower.algebraMap_apply]
end
end
end

-- TauCeti.RingTheory.IntegralClosure.MvPolynomial
section
open IntermediateField IntermediateField.algebraAdjoinAdjoin
section
open Polynomial
namespace TauCeti
section Japanese
variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.IsJapanese R]
instance Ring.IsJapanese.mvPolynomial {σ : Type*} [Finite σ] :
    Ring.IsJapanese (MvPolynomial σ R) :=
  .of_isPurelyInseparable (FractionRing (MvPolynomial σ R)) fun M _ _ _ _ _ _ ↦
    IsIntegralClosure.finite_mvPolynomial_of_isPurelyInseparable R
      (FractionRing (MvPolynomial σ R)) M _
instance Ring.IsJapanese.polynomial : Ring.IsJapanese R[X] :=
  (MvPolynomial.uniqueAlgEquiv R Unit).toRingEquiv.isJapanese
namespace IsIntegralClosure
variable (R) {σ : Type*} [Finite σ] (K : Type*) [Field K] [Algebra (MvPolynomial σ R) K]
  [IsFractionRing (MvPolynomial σ R) K]
theorem finite_mvPolynomial (L : Type*) [Field L] [Algebra K L]
    [Algebra (MvPolynomial σ R) L] [IsScalarTower (MvPolynomial σ R) K L] [FiniteDimensional K L]
    (C : Type*) [CommRing C] [Algebra (MvPolynomial σ R) C] [Algebra C L]
    [IsScalarTower (MvPolynomial σ R) C L] [IsIntegralClosure C (MvPolynomial σ R) L] :
    Module.Finite (MvPolynomial σ R) C :=
  have := Ring.IsJapanese.finite_integralClosure (R := MvPolynomial σ R) K L
  .equiv (IsIntegralClosure.equiv (MvPolynomial σ R) (integralClosure (MvPolynomial σ R) L) L
    C).toLinearEquiv
theorem finite_polynomial (K : Type*) [Field K] [Algebra R[X] K] [IsFractionRing R[X] K]
    (L : Type*) [Field L] [Algebra K L] [Algebra R[X] L] [IsScalarTower R[X] K L]
    [FiniteDimensional K L] (C : Type*) [CommRing C] [Algebra R[X] C] [Algebra C L]
    [IsScalarTower R[X] C L] [IsIntegralClosure C R[X] L] :
    Module.Finite R[X] C :=
  have := Ring.IsJapanese.finite_integralClosure (R := R[X]) K L
  .equiv (IsIntegralClosure.equiv R[X] (integralClosure R[X] L) L C).toLinearEquiv
end IsIntegralClosure
end Japanese
namespace IsIntegralClosure
variable (k : Type*) [Field k]
section Adjoin
theorem finite_adjoin_of_transcendental {E : Type*} [Field E] [Algebra k E] {x : E}
    (hx : Transcendental k x) (L : Type*) [Field L] [Algebra k⟮x⟯ L]
    [Algebra (Algebra.adjoin k {x}) L] [IsScalarTower (Algebra.adjoin k {x}) k⟮x⟯ L]
    [FiniteDimensional k⟮x⟯ L] (C : Type*) [CommRing C] [Algebra (Algebra.adjoin k {x}) C]
    [Algebra C L] [IsScalarTower (Algebra.adjoin k {x}) C L]
    [IsIntegralClosure C (Algebra.adjoin k {x}) L] :
    Module.Finite (Algebra.adjoin k {x}) C := by
  let e := (Polynomial.algEquivOfTranscendental k x hx).toRingEquiv
  let _ : Algebra k[X] (Algebra.adjoin k {x}) := e.toRingHom.toAlgebra
  let _ : Algebra k[X] k⟮x⟯ :=
    ((algebraMap (Algebra.adjoin k {x}) k⟮x⟯).comp e.toRingHom).toAlgebra
  let _ : Algebra k[X] L := ((algebraMap (Algebra.adjoin k {x}) L).comp e.toRingHom).toAlgebra
  let _ : Algebra k[X] C := ((algebraMap (Algebra.adjoin k {x}) C).comp e.toRingHom).toAlgebra
  have : IsScalarTower k[X] (Algebra.adjoin k {x}) C := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k[X] (Algebra.adjoin k {x}) L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k[X] k⟮x⟯ L := IsScalarTower.of_algebraMap_eq fun a ↦ by
    simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
    exact IsScalarTower.algebraMap_apply (Algebra.adjoin k {x}) k⟮x⟯ L _
  have : IsScalarTower k[X] C L := IsScalarTower.of_algebraMap_eq fun a ↦ by
    simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
    exact IsScalarTower.algebraMap_apply (Algebra.adjoin k {x}) C L _
  have : IsFractionRing k[X] k⟮x⟯ :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (R := Algebra.adjoin k {x})
      (S := k⟮x⟯) (h := e.symm)).mp inferInstance
  have : Algebra.IsIntegral k[X] (Algebra.adjoin k {x}) := ⟨fun b ↦ by
    have hb : algebraMap k[X] (Algebra.adjoin k {x}) (e.symm b) = b := e.apply_symm_apply b
    exact hb ▸ isIntegral_algebraMap⟩
  have : IsIntegralClosure C k[X] L := IsIntegralClosure.tower_bot (A := Algebra.adjoin k {x})
  have : Module.Finite k[X] C := finite_polynomial k k⟮x⟯ L C
  exact Module.Finite.of_restrictScalars_finite k[X] (Algebra.adjoin k {x}) C
theorem finite_integralClosure_integralClosure_adjoin {E : Type*} [Field E] [Algebra k E]
    {x : E} (hx : Transcendental k x) (L : Type*) [Field L] [Algebra E L]
    [FiniteDimensional k⟮x⟯ L] :
    Module.Finite (integralClosure (Algebra.adjoin k {x}) E)
      (integralClosure (integralClosure (Algebra.adjoin k {x}) E) L) := by
  let R := integralClosure (Algebra.adjoin k {x}) E
  let S := integralClosure R L
  have : IsIntegralClosure S (Algebra.adjoin k {x}) L := IsIntegralClosure.tower_bot (A := R)
  have : Module.Finite (Algebra.adjoin k {x}) S := finite_adjoin_of_transcendental k hx L S
  exact Module.Finite.of_restrictScalars_finite (Algebra.adjoin k {x}) R S
end Adjoin
end IsIntegralClosure
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
section
open IntermediateField.algebraAdjoinAdjoin
section
open IsDedekindDomain
open scoped IntermediateField
namespace TauCeti
universe u v
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
namespace Place
@[simp]
theorem forall_algebraMap_mem_integers_integralClosure_adjoin_iff (P : Place k F) {x : F} :
    (∀ a ∈ integralClosure (Algebra.adjoin k {x}) F, P.valuation a ≤ 1) ↔
      x ∈ P.integers :=
  ⟨fun h ↦ by
      rw [P.mem_integers_iff]
      exact h x ((integralClosure (Algebra.adjoin k {x}) F).algebraMap_mem
        ⟨x, Algebra.self_mem_adjoin_singleton k x⟩),
    fun hx a ha ↦ by
      rw [← P.mem_integers_iff]
      exact P.mem_integers_of_isIntegral_adjoin hx ha⟩
end Place
theorem restrictScalars_integralClosure_adjoin_eq_holomorphyRing (hF : IsFunctionField k F)
    (x : F) :
    (integralClosure (Algebra.adjoin k {x}) F).restrictScalars k =
      holomorphyRing {P : Place k F | x ∈ P.integers} := by
  rw [restrictScalars_integralClosure_eq_holomorphyRing hF]
  congr 1
  ext P
  exact P.adjoin_le_integers_iff
theorem mem_integralClosure_adjoin_iff (hF : IsFunctionField k F) {x z : F} :
    z ∈ integralClosure (Algebra.adjoin k {x}) F ↔
      ∀ P : Place k F, x ∈ P.integers → z ∈ P.integers := by
  rw [← Subalgebra.mem_restrictScalars k,
    restrictScalars_integralClosure_adjoin_eq_holomorphyRing hF, mem_holomorphyRing_iff]
  rfl
theorem isIntegral_map_holomorphyRing_setOf_mem (hF : IsFunctionField k F) {x : F}
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (φ : holomorphyRing {P : Place k F | x ∈ P.integers} →+* S)
    (hk : ∀ c : k, IsIntegral R (φ (algebraMap k _ c)))
    (hx : IsIntegral R (φ ⟨x, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩))
    (z : holomorphyRing {P : Place k F | x ∈ P.integers}) : IsIntegral R (φ z) := by
  let A := holomorphyRing {P : Place k F | x ∈ P.integers}
  have hBA : Algebra.adjoin k {x} ≤ A :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_holomorphyRing_iff.mpr fun _ hP ↦ hP))
  let ι := Subalgebra.inclusion hBA
  let _ : Algebra (Algebra.adjoin k {x}) A := ι.toRingHom.toAlgebra
  have hzF : IsIntegral (Algebra.adjoin k {x}) (z : F) := (mem_integralClosure_iff _ _).mp <|
    (Subalgebra.ext_iff.mp (restrictScalars_integralClosure_adjoin_eq_holomorphyRing hF x) z).mpr
      z.2
  let val : A →ₐ[Algebra.adjoin k {x}] F := { A.val.toRingHom with commutes' := fun _ ↦ rfl }
  have hz : IsIntegral (Algebra.adjoin k {x}) z :=
    (isIntegral_algHom_iff val Subtype.val_injective).mp hzF
  have hB (b : Algebra.adjoin k {x}) : φ (ι b) ∈ integralClosure R S := by
    obtain ⟨b, hb⟩ := b
    induction hb using Algebra.adjoin_induction with
    | mem y hy =>
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact hx
    | algebraMap c => exact hk c
    | add y w hy hw hy' hw' =>
      rw [← AddMemClass.mk_add_mk (hx := hy) (hy := hw), map_add, map_add]
      exact add_mem hy' hw'
    | mul y w hy hw hy' hw' =>
      rw [← MulMemClass.mk_mul_mk (hx := hy) (hy := hw), map_mul, map_mul]
      exact mul_mem hy' hw'
  exact isIntegral_trans _ (hz.map_of_comp_eq ((φ.comp ι.toRingHom).codRestrict _ hB) φ rfl)
section Model
variable {x : F}
theorem isDedekindDomain_integralClosure_adjoin (hF : IsFunctionField k F)
    (hx : Transcendental k x) : IsDedekindDomain (integralClosure (Algebra.adjoin k {x}) F) := by
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
    .of_surjective _ (Polynomial.algEquivOfTranscendental k x hx).surjective
  exact integralClosure.isDedekindDomain _ k⟮x⟯ F
theorem isFractionRing_integralClosure_adjoin (hF : IsFunctionField k F)
    (hx : Transcendental k x) : IsFractionRing (integralClosure (Algebra.adjoin k {x}) F) F := by
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  exact integralClosure.isFractionRing_of_finite_extension k⟮x⟯ F
theorem finiteType_integralClosure_adjoin [FiniteDimensional k⟮x⟯ F] (hx : Transcendental k x) :
    Algebra.FiniteType k (integralClosure (Algebra.adjoin k {x}) F) := by
  have := Subalgebra.isScalarTower_mid (α := Algebra.adjoin k {x}) (β := F)
    (integralClosure (Algebra.adjoin k {x}) F)
  have : Module.Finite (Algebra.adjoin k {x}) (integralClosure (Algebra.adjoin k {x}) F) :=
    IsIntegralClosure.finite_adjoin_of_transcendental k hx F _
  have : Algebra.FiniteType k (Algebra.adjoin k {x}) :=
    .adjoin_of_finite (Set.finite_singleton x)
  exact .trans (S := Algebra.adjoin k {x}) inferInstance inferInstance
theorem isDedekindDomain_holomorphyRing_setOf_mem (hF : IsFunctionField k F)
    (hx : Transcendental k x) :
    IsDedekindDomain (holomorphyRing {P : Place k F | x ∈ P.integers}) := by
  rw [← restrictScalars_integralClosure_adjoin_eq_holomorphyRing hF x]
  exact isDedekindDomain_integralClosure_adjoin hF hx
theorem finiteType_holomorphyRing_setOf_mem (hF : IsFunctionField k F)
    (hx : Transcendental k x) :
    Algebra.FiniteType k (holomorphyRing {P : Place k F | x ∈ P.integers}) := by
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  rw [← restrictScalars_integralClosure_adjoin_eq_holomorphyRing hF x]
  exact finiteType_integralClosure_adjoin hx
end Model
private theorem transcendental_of_setOf_mem_integers_eq_compl {T : Set (Place k F)}
    (hne : T.Nonempty) {x : F} (hx : {P : Place k F | x ∈ P.integers} = Tᶜ) :
    Transcendental k x := by
  obtain ⟨P, hP⟩ := hne
  have hxP : x ∉ P.integers := fun h ↦ (Set.ext_iff.mp hx P).mp h hP
  exact P.transcendental_of_ord_ne_zero fun h ↦
    hxP (P.mem_integers_iff_ord_nonneg.mpr h.ge)
theorem isDedekindDomain_holomorphyRing_compl (hF : IsFunctionField k F) {T : Set (Place k F)}
    (hT : T.Finite) (hne : T.Nonempty) : IsDedekindDomain (holomorphyRing Tᶜ) := by
  obtain ⟨x, hx⟩ := exists_setOf_mem_integers_eq_compl hF hT
  rw [← hx]
  exact isDedekindDomain_holomorphyRing_setOf_mem hF
    (transcendental_of_setOf_mem_integers_eq_compl hne hx)
theorem finiteType_holomorphyRing_compl (hF : IsFunctionField k F) {T : Set (Place k F)}
    (hT : T.Finite) (hne : T.Nonempty) : Algebra.FiniteType k (holomorphyRing Tᶜ) := by
  obtain ⟨x, hx⟩ := exists_setOf_mem_integers_eq_compl hF hT
  rw [← hx]
  exact finiteType_holomorphyRing_setOf_mem hF
    (transcendental_of_setOf_mem_integers_eq_compl hne hx)
section HeightOneSpectrum
variable (x : F) [IsDedekindDomain (integralClosure (Algebra.adjoin k {x}) F)]
  [IsFractionRing (integralClosure (Algebra.adjoin k {x}) F) F]
noncomputable def integralClosureAdjoinHeightOneSpectrumEquiv :
    {P : Place k F // x ∈ P.integers} ≃
      HeightOneSpectrum (integralClosure (Algebra.adjoin k {x}) F) :=
  (Equiv.subtypeEquivRight fun P ↦
      (P.forall_algebraMap_mem_integers_integralClosure_adjoin_iff).symm.trans (by
        simp only [Subalgebra.algebraMap_apply, Place.mem_integers_iff, Subtype.forall])).trans
    (Place.heightOneSpectrumEquiv k F _)
@[simp]
theorem integralClosureAdjoinHeightOneSpectrumEquiv_apply
    (P : {P : Place k F // x ∈ P.integers}) :
    integralClosureAdjoinHeightOneSpectrumEquiv x P =
      (P : Place k F).center
        (fun r : integralClosure (Algebra.adjoin k {x}) F ↦ (P : Place k F).mem_integers_iff.mpr
          ((P : Place k F).forall_algebraMap_mem_integers_integralClosure_adjoin_iff.mpr P.2
            (r : F) r.2)) :=
  Place.heightOneSpectrumEquiv_apply k F _
@[simp]
theorem coe_integralClosureAdjoinHeightOneSpectrumEquiv_symm_apply
    (𝔭 : HeightOneSpectrum (integralClosure (Algebra.adjoin k {x}) F)) :
    ((integralClosureAdjoinHeightOneSpectrumEquiv x).symm 𝔭 : Place k F) =
      Place.ofPrime k F 𝔭 :=
  Place.coe_heightOneSpectrumEquiv_symm_apply k F 𝔭
end HeightOneSpectrum
end TauCeti
end
end
