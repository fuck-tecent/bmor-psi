import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.CharP.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.SnakeLemma
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T14

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Authors include Chris Birkbeck, The Tau Ceti contributors
-- Authors include Chris Birkbeck
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.RingTheory.IntegralClosure.Quotient
section
section
open Polynomial
namespace TauCeti
section Quotient
variable {A R : Type*} [CommRing A] [Ring R] [Algebra A R]
theorem isIntegral_quotient_iff (x : R) (J : Ideal R) [J.IsTwoSided] :
    IsIntegral A (Ideal.Quotient.mk J x) ↔
      ∃ f : A[X], f.Monic ∧ aeval x f ∈ J := by
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  rw [aeval_def, ← Ideal.Quotient.mk_comp_algebraMap, ← hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
end Quotient
section Prime
variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
private def monicValues (A : Type*) [CommRing A] [Algebra A R] (x : R) : Submonoid R where
  carrier := {r | ∃ f : A[X], f.Monic ∧ aeval x f = r}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, map_mul _ _ _⟩
  one_mem' := ⟨1, monic_one, map_one _⟩
theorem isIntegral_of_forall_isMinimalPrime {x : R}
    (h : ∀ J : Ideal R, IsMinimalPrime J → IsIntegral A (Ideal.Quotient.mk J x)) :
    IsIntegral A x := by
  by_contra hni
  have hdisj : Disjoint ((⊥ : Ideal R) : Set R) (monicValues A x) := by
    rw [Set.disjoint_left]
    rintro r hr ⟨f, hf, hfr⟩
    exact hni ⟨f, hf, by rw [← aeval_def, hfr, Ideal.mem_bot.1 hr]⟩
  obtain ⟨J, hJ, -, hJdisj⟩ := (⊥ : Ideal R).exists_le_prime_disjoint (monicValues A x) hdisj
  obtain ⟨P, hP, hPJ⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ J)
  obtain ⟨f, hf, hfx⟩ := (isIntegral_quotient_iff x P).1 (h P hP)
  exact Set.disjoint_left.1 hJdisj (hPJ hfx) ⟨f, hf, rfl⟩
end Prime
section Subring
variable {R : Type*} [CommRing R]
private def quotMap (B : Subring R) (J : Ideal R) : B →+* B.map (Ideal.Quotient.mk J) :=
  (Ideal.Quotient.mk J).restrict B _ fun b hb ↦ Subring.mem_map.2 ⟨b, hb, rfl⟩
private theorem quotMap_surjective (B : Subring R) (J : Ideal R) :
    Function.Surjective (quotMap B J) := by
  rintro ⟨y, hy⟩
  obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 hy
  exact ⟨⟨b, hb⟩, rfl⟩
private theorem algebraMap_comp_quotMap (B : Subring R) (J : Ideal R) :
    (algebraMap (B.map (Ideal.Quotient.mk J)) (R ⧸ J)).comp (quotMap B J) = algebraMap B (R ⧸ J) :=
  rfl
private theorem isIntegral_of_isIntegral_map (B : Subring R) (x : R) (J : Ideal R)
    (h : IsIntegral (B.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J x)) :
    IsIntegral B (Ideal.Quotient.mk J x) := by
  obtain ⟨g, hg, hgx⟩ := h
  obtain ⟨f, hfg, -, hfm⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts _).2 (map_surjective _ (quotMap_surjective B J) g)) hg
  refine ⟨f, hfm, ?_⟩
  rw [← hgx, ← hfg, eval₂_map, algebraMap_comp_quotMap]
theorem isIntegral_of_forall_isMinimalPrime_map {B : Subring R} {x : R}
    (h : ∀ J : Ideal R, IsMinimalPrime J →
      IsIntegral (B.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J x)) : IsIntegral B x :=
  isIntegral_of_forall_isMinimalPrime fun J hJ ↦ isIntegral_of_isIntegral_map B x J (h J hJ)
end Subring
end TauCeti
end
end

-- TauCeti.Algebra.CharP.LocalRing
section
section
section
namespace TauCeti
end TauCeti
open TauCeti
@[simp]
theorem IsLocalRing.isUnit_natCast_iff_not_dvd {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} :
    IsUnit (n : R) ↔ ¬ ringChar (IsLocalRing.ResidueField R) ∣ n := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast, ne_eq, ← ringChar.spec]
theorem IsLocalRing.ringChar_residueField_of_ringChar_ne_zero {R : Type*} [CommRing R]
    [IsDomain R] [IsLocalRing R] (h : ringChar R ≠ 0) :
    ringChar (IsLocalRing.ResidueField R) = ringChar R :=
  have := CharP.of_ringHom_of_ne_zero (IsLocalRing.residue R) (ringChar R) h
  ringChar.eq _ _
end
end
end

-- TauCeti.RingTheory.Valuation.ValuativeRel.Basic
section
section
namespace TauCeti.ValuativeRel
theorem not_vle_zero_of_isUnit {A : Type*} [Semiring A] [ValuativeRel A] {f : A}
    (hf : IsUnit f) : ¬ f ≤ᵥ (0 : A) := by
  obtain ⟨u, rfl⟩ := hf
  intro h
  simpa [Units.inv_mul, ValuativeRel.not_vle.mpr ValuativeRel.zero_vlt_one] using
    ValuativeRel.mul_vle_mul_right h ↑u⁻¹
theorem vle_of_vle_inv_mul {A : Type*} [Semiring A] [ValuativeRel A] (ϖ : Aˣ) {t : A}
    (h : 1 ≤ᵥ (ϖ⁻¹ : Aˣ) * t) : (ϖ : A) ≤ᵥ t := by
  have h' := ValuativeRel.mul_vle_mul_right h ϖ
  rwa [mul_one, ← mul_assoc, Units.mul_inv, one_mul] at h'
theorem vle_of_inv_mul_vle {A : Type*} [Semiring A] [ValuativeRel A] (ϖ : Aˣ) {t : A}
    (h : (ϖ⁻¹ : Aˣ) * t ≤ᵥ 1) : t ≤ᵥ (ϖ : A) := by
  have h' := ValuativeRel.mul_vle_mul_right h ϖ
  rwa [mul_one, ← mul_assoc, Units.mul_inv, one_mul] at h'
end TauCeti.ValuativeRel
open ValuativeRel
namespace TauCeti
instance valuativeExtension_self (K : Type*) [CommSemiring K] [ValuativeRel K] :
    ValuativeExtension K K := ⟨by intro a b; simp⟩
variable {K : Type*} [Ring K] [ValuativeRel K]
theorem natCast_ne_zero_of_isUnit {n : ℕ}
    (hn : IsUnit (n : (valuation K).integer)) : (n : K) ≠ 0 := by
  have hunit : IsUnit (n : K) := by
    simpa only [map_natCast] using hn.map (Subring.subtype ((valuation K).integer))
  intro h
  exact ValuativeRel.not_vle_zero_of_isUnit hunit (by simp [h])
theorem two_ne_zero_of_isUnit_two (h2 : IsUnit (2 : (valuation K).integer)) : (2 : K) ≠ 0 := by
  exact_mod_cast natCast_ne_zero_of_isUnit (K := K) (n := 2) (by exact_mod_cast h2)
theorem valuation_le_one_of_sub_sq_le_one {u ξ : K} (hu : valuation K u ≤ 1)
    (hξ : valuation K (u - ξ ^ 2) ≤ 1) : valuation K ξ ≤ 1 := by
  rw [← pow_le_one_iff two_ne_zero, ← map_pow]
  simpa using (valuation K).map_sub_le hu hξ
theorem one_add_pow_ne_zero_of_valuation_lt_one {x : K} (hx : valuation K x < 1)
    {n : ℕ} (hn : n ≠ 0) : 1 + x ^ n ≠ 0 := by
  have hxpow : valuation K (x ^ n) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le hx hn
  intro h
  simpa [h] using (valuation K).map_one_add_of_lt hxpow
theorem valuation_lt_one_iff_mem_image_maximalIdeal {K : Type*} [Field K] [ValuativeRel K]
    {x : K} :
    valuation K x < 1 ↔
      x ∈ ((↑) : (valuation K).integer → K) ''
        ↑(IsLocalRing.maximalIdeal (valuation K).integer) := by
  refine ⟨fun hx ↦ ⟨⟨x, (Valuation.mem_integer_iff _ _).2 hx.le⟩,
    (valuation K).mem_maximalIdeal_iff.2 hx, rfl⟩, ?_⟩
  rintro ⟨c, hc, rfl⟩
  exact (valuation K).mem_maximalIdeal_iff.1 hc
theorem natCast_eq_zero_iff_ringChar_eq_ringChar_residueField_and_dvd {K : Type*} [Field K]
    [ValuativeRel K] {n : ℕ} (hn : 0 < n) :
    (n : K) = 0 ↔ ringChar K = ringChar (IsLocalRing.ResidueField (valuation K).integer) ∧
      ringChar (IsLocalRing.ResidueField (valuation K).integer) ∣ n := by
  refine ⟨fun h ↦ ?_, fun ⟨h, hdvd⟩ ↦ (ringChar.spec K n).2 (h ▸ hdvd)⟩
  have hdvd := (ringChar.spec K n).1 h
  have hK : ringChar K ≠ 0 := by
    rintro hK
    rw [hK, zero_dvd_iff] at hdvd
    omega
  have : CharP (valuation K).integer (ringChar K) :=
    (Subring.subtype _).charP Subtype.val_injective _
  have hO : ringChar (valuation K).integer = ringChar K := ringChar.eq _ _
  rw [IsLocalRing.ringChar_residueField_of_ringChar_ne_zero (hO ▸ hK), hO]
  exact ⟨rfl, hdvd⟩
end TauCeti
end
end

-- TauCeti.RingTheory.Valuation.ValuativeRel.Comap
section
section
section
variable {A B : Type*} [Semiring A] [Semiring B]
abbrev ValuativeRel.comap (φ : A →+* B) (v : ValuativeRel B) : ValuativeRel A where
  vle a₁ a₂ := (φ a₁) ≤ᵥ (φ a₂)
  vle_total a₁ a₂ := v.vle_total (φ a₁) (φ a₂)
  vle_trans h₁ h₂ := v.vle_trans h₁ h₂
  vle_add h₁ h₂ := by simpa [map_add] using v.vle_add h₁ h₂
  mul_vle_mul_left h z := by simpa [map_mul] using v.mul_vle_mul_left h (φ z)
  vle_mul_cancel h₀ h := by
    rw [map_zero] at h₀
    simpa [map_mul] using v.vle_mul_cancel h₀ (by simpa [map_mul] using h)
  not_vle_one_zero := by simp [v.not_vle_one_zero]
  vle_mul_comm := by simp only [map_mul]; exact v.vle_mul_comm
@[simp]
theorem ValuativeRel.comap_vle (φ : A →+* B) (v : ValuativeRel B) (a₁ a₂ : A) :
    (ValuativeRel.comap φ v).vle a₁ a₂ ↔ v.vle (φ a₁) (φ a₂) := Iff.rfl
@[simp]
theorem ValuativeRel.comap_vlt (φ : A →+* B) (v : ValuativeRel B) (a₁ a₂ : A) :
    (ValuativeRel.comap φ v).vlt a₁ a₂ ↔ v.vlt (φ a₁) (φ a₂) := Iff.rfl
@[simp]
theorem ValuativeRel.comap_id (v : ValuativeRel A) :
    ValuativeRel.comap (RingHom.id A) v = v := by
  ext a₁ a₂; rfl
@[simp]
theorem ValuativeRel.comap_comp {C : Type*} [Semiring C] (φ : A →+* B) (ψ : B →+* C)
    (v : ValuativeRel C) :
    ValuativeRel.comap (ψ.comp φ) v =
      ValuativeRel.comap φ (ValuativeRel.comap ψ v) := by
  ext a₁ a₂; rfl
end
end
end

-- TauCeti.RingTheory.Valuation.Integral.OfValuationLeOne
section
section
open ValuativeRel
namespace TauCeti
private theorem vle_ofValuation {S Γ : Type*} [Ring S] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation S Γ) (x y : S) : (ofValuation v).vle x y ↔ v x ≤ v y := Iff.rfl
private theorem isIntegral_of_forall_valuation_le_one_of_isDomain {R : Type*} [CommRing R]
    [IsDomain R] {B : Subring R} {x : R}
    (hvle : ∀ v : ValuativeRel R, (∀ b ∈ B, v.vle b 1) → v.vle x 1) : IsIntegral B x := by
  by_contra hni
  let i := algebraMap R (FractionRing R)
  have hxni : i x ∉ (integralClosure B (FractionRing R)).toSubring := by
    rw [Subalgebra.mem_toSubring, mem_integralClosure_iff]
    exact mt isIntegral_algebraMap_iff.mp hni
  obtain ⟨V, hVle, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxni
  have hvle_iff : ∀ y z : R, (ofValuation (V.valuation.comap i)).vle y z ↔
      V.valuation (i y) ≤ V.valuation (i z) := fun y z ↦ by
    rw [vle_ofValuation, Valuation.comap_apply, Valuation.comap_apply]
  have hB : ∀ b ∈ B, (ofValuation (V.valuation.comap i)).vle b 1 := by
    intro b hb
    rw [hvle_iff]
    simp only [map_one, ValuationSubring.valuation_le_one_iff]
    exact hVle (Subalgebra.algebraMap_mem (integralClosure B (FractionRing R)) ⟨b, hb⟩)
  refine hxV ?_
  rw [← V.valuation_le_one_iff]
  simpa only [map_one] using (hvle_iff x 1).mp (hvle _ hB)
theorem isIntegral_of_forall_valuation_le_one {R : Type*} [CommRing R] {B : Subring R} {x : R}
    (hvle : ∀ v : ValuativeRel R, (∀ b ∈ B, v.vle b 1) → v.vle x 1) : IsIntegral B x := by
  refine isIntegral_of_forall_isMinimalPrime_map fun J hJ ↦
    have := hJ.isPrime
    isIntegral_of_forall_valuation_le_one_of_isDomain fun w hw ↦ ?_
  have hB : ∀ b ∈ B, (ValuativeRel.comap (Ideal.Quotient.mk J) w).vle b 1 := by
    intro b hb
    rw [ValuativeRel.comap_vle, map_one]
    exact hw _ (Subring.mem_map.2 ⟨b, hb, rfl⟩)
  simpa only [ValuativeRel.comap_vle, map_one] using hvle _ hB
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InfinityPlace
section
section
open Polynomial WeierstrassCurve.Affine
namespace TauCeti
open scoped Polynomial.Bivariate
namespace Isogeny
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} (φ : Isogeny W₁ W₂)
theorem one_lt_infinityPlace_pullback_X :
    1 < infinityPlace W₁ (φ.pullback (algebraMap F[X] W₂.CoordinateRing Polynomial.X)) := by
  rw [← comap_fieldPullback_apply_algebraMap φ (infinityPlace W₁),
    ← IsScalarTower.algebraMap_apply F[X] W₂.CoordinateRing W₂.FunctionField]
  set u := (infinityPlace W₁).comap φ.fieldPullback.toRingHom with hu
  by_contra hle
  rw [not_lt] at hle
  have hpoly : ∀ q : F[X], u (algebraMap F[X] W₂.FunctionField q) ≤ 1 := fun q ↦ by
    rw [WeierstrassCurve.Affine.algebraMap_eq_aeval_genericX]
    have hle' : u W₂.genericX ≤ 1 := by rwa [genericX_eq_algebraMap]
    exact u.aeval_le_one (Valuation.IsTrivialOn.valuation_algebraMap_le_one u) hle' q
  have hy : u (algebraMap W₂.CoordinateRing W₂.FunctionField (CoordinateRing.mk W₂ Y)) ≤ 1 := by
    by_contra hy
    rw [not_le] at hy
    have h1 := congrArg u (mk_Y_mul_add_eq W₂)
    rw [map_mul, u.map_add_eq_of_lt_left (lt_of_le_of_lt (hpoly _) hy)] at h1
    exact absurd (h1 ▸ hpoly _) (not_le.2 (one_lt_mul_of_lt_of_le hy hy.le))
  have hcr : ∀ c : W₂.CoordinateRing,
      u (algebraMap W₂.CoordinateRing W₂.FunctionField c) ≤ 1 := by
    intro c
    obtain ⟨a, b, rfl⟩ := CoordinateRing.exists_smul_basis_eq c
    rw [map_add, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_one, mul_one,
      ← IsScalarTower.algebraMap_apply F[X] W₂.CoordinateRing W₂.FunctionField,
      ← IsScalarTower.algebraMap_apply F[X] W₂.CoordinateRing W₂.FunctionField]
    refine (u.map_add _ _).trans (max_le (hpoly a) ?_)
    rw [map_mul]
    exact mul_le_one' (hpoly b) hy
  have hmem : ∀ c : W₂.CoordinateRing, φ.pullback c ∈ (infinityPlace W₁).integer := by
    intro c
    have h := hcr c
    rwa [hu, comap_fieldPullback_apply_algebraMap] at h
  let _ : Algebra W₂.CoordinateRing W₁.FunctionField := φ.pullback.toRingHom.toAlgebra
  let _ : Algebra W₂.CoordinateRing (infinityPlace W₁).integer :=
    (φ.pullback.toRingHom.codRestrict _ hmem).toAlgebra
  have : IsScalarTower W₂.CoordinateRing (infinityPlace W₁).integer W₁.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hint : IsIntegral (infinityPlace W₁).integer
      (algebraMap W₁.CoordinateRing W₁.FunctionField
        (algebraMap F[X] W₁.CoordinateRing Polynomial.X)) :=
    (((CoordinatePullback.mapsInfinity_iff φ.pullback).1 φ.mapsInfinity) _).tower_top
  have hle₁ := (Valuation.Integers.isIntegral_iff_v_le_one (Valuation.integer.integers _)).1 hint
  rw [← IsScalarTower.algebraMap_apply F[X] W₁.CoordinateRing W₁.FunctionField] at hle₁
  exact absurd hle₁ (not_le.2 (one_lt_infinityPlace_X W₁))
theorem isEquiv_comap_infinityPlace :
    ((infinityPlace W₁).comap φ.fieldPullback.toRingHom).IsEquiv (infinityPlace W₂) := by
  refine isEquiv_infinityPlace_of_one_lt _ ?_
  rw [IsScalarTower.algebraMap_apply F[X] W₂.CoordinateRing W₂.FunctionField,
    comap_fieldPullback_apply_algebraMap]
  exact one_lt_infinityPlace_pullback_X φ
end Isogeny
namespace CoordinatePullback
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
private theorem isIntegral_X_over_range_of_one_lt_infinityPlace {A : Type*} [CommRing A]
    [Algebra F A] (f : A →ₐ[F] W₁.FunctionField) (a : A) (h : 1 < infinityPlace W₁ (f a)) :
    IsIntegral f.toRingHom.range (algebraMap F[X] W₁.FunctionField X) :=
  isIntegral_of_forall_valuation_le_one fun v hvle ↦ by
    let _ : ValuativeRel W₁.FunctionField := v
    let u := ValuativeRel.valuation W₁.FunctionField
    have hmemV : ∀ c : A, f c ∈ u.valuationSubring := fun c ↦
      (Valuation.mem_valuationSubring_iff _ _).2
        ((Valuation.vle_one_iff u).1 (hvle (f c) ⟨c, rfl⟩))
    have hFV : ∀ c : F, algebraMap F W₁.FunctionField c ∈ u.valuationSubring := fun c ↦ by
      rw [← f.commutes]
      exact hmemV _
    by_cases hu : u.valuationSubring = ⊤
    · exact (Valuation.vle_one_iff u).2
        ((Valuation.mem_valuationSubring_iff _ _).1 (hu ▸ trivial))
    · set P := Place.ofValuationSubring W₁.isFunctionField hFV hu
      have hPint : P.integers = u.valuationSubring :=
        Place.integers_ofValuationSubring _ hFV hu
      by_contra hx
      have hpole : 1 < P.valuation (algebraMap F[X] W₁.FunctionField X) :=
        not_le.1 fun hle ↦ hx ((Valuation.vle_one_iff u).2
          ((Valuation.mem_valuationSubring_iff _ _).1
            (hPint ▸ P.mem_integers_iff.2 hle)))
      have hequiv := isEquiv_infinityPlace_of_one_lt (W := W₁) (v := P.valuation) hpole
      refine absurd ((Valuation.isEquiv_iff_val_le_one.1 hequiv).1 ?_) (not_le.2 h)
      exact P.mem_integers_iff.1 (hPint ▸ hmemV _)
theorem mapsInfinity_of_one_lt_infinityPlace (p : CoordinatePullback W₁ W₂) (a : W₂.CoordinateRing)
    (h : 1 < infinityPlace W₁ (p a)) : p.MapsInfinity := by
  rw [mapsInfinity_iff_isIntegralElem_genericX, genericX_eq_algebraMap]
  let _ := p.toRingHom.toAlgebra
  let _ := p.toRingHom.rangeRestrict.toAlgebra
  have : IsScalarTower W₂.CoordinateRing p.toRingHom.range W₁.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral W₂.CoordinateRing p.toRingHom.range :=
    ⟨RingHom.isIntegral_of_surjective _ p.toRingHom.rangeRestrict_surjective⟩
  exact isIntegral_trans _ (isIntegral_X_over_range_of_one_lt_infinityPlace p a h)
theorem mapsInfinity_iff_one_lt_infinityPlace (p : CoordinatePullback W₁ W₂) :
    p.MapsInfinity ↔ 1 < infinityPlace W₁ (p (algebraMap F[X] W₂.CoordinateRing X)) :=
  ⟨fun hp ↦ Isogeny.one_lt_infinityPlace_pullback_X ⟨p, hp⟩,
    mapsInfinity_of_one_lt_infinityPlace p _⟩
private theorem comap_one_lt {A B : Type*} [Field A] [Field B]
    (u : Valuation A (WithZero (Multiplicative ℤ))) (v : Valuation B (WithZero (Multiplicative ℤ)))
    (f : A →+* B) (h : (v.comap f).IsEquiv u) (x : A) : 1 < v (f x) ↔ 1 < u x := by
  change 1 < (v.comap f) x ↔ _
  exact not_le.symm.trans ((not_congr (Valuation.isEquiv_iff_val_le_one.mp h)).trans not_le)
@[simp]
theorem mapsInfinity_map_iff {K : Type*} [Field K]
    (p : CoordinatePullback W₁ W₂) (f : F →+* K) :
    (p.map f).MapsInfinity ↔ p.MapsInfinity := by
  refine ⟨?_, fun hp ↦ hp.map f⟩
  intro hp
  rw [mapsInfinity_iff_one_lt_infinityPlace] at hp ⊢
  have hequiv := isEquiv_comap_infinityPlace_map W₁ f
  have hcoord := p.map_of_X f
  change 1 < infinityPlace (W₁.map f)
    ((p.map f) (AdjoinRoot.of (W₂.map f).polynomial Polynomial.X)) at hp
  change 1 < infinityPlace W₁ (p (AdjoinRoot.of W₂.polynomial Polynomial.X))
  rw [hcoord] at hp
  exact (comap_one_lt (infinityPlace W₁) (infinityPlace (W₁.map f)) (FunctionField.map W₁ f)
    hequiv (p (AdjoinRoot.of W₂.polynomial Polynomial.X))).mp hp
theorem mapsInfinity_iff_isEquiv_comap_infinityPlace (σ : W₂.FunctionField →ₐ[F] W₁.FunctionField) :
    MapsInfinity (σ.comp (IsScalarTower.toAlgHom F W₂.CoordinateRing W₂.FunctionField)) ↔
      ((infinityPlace W₁).comap σ.toRingHom).IsEquiv (infinityPlace W₂) := by
  constructor
  · intro hσ
    have hfield : ({ pullback := _, mapsInfinity := hσ } :
        Isogeny W₁ W₂).fieldPullback = σ :=
      (Isogeny.fieldPullback_unique _ σ fun _ ↦ rfl).symm
    exact hfield ▸ Isogeny.isEquiv_comap_infinityPlace ⟨_, hσ⟩
  · intro hσ
    apply mapsInfinity_of_one_lt_infinityPlace _ (algebraMap F[X] W₂.CoordinateRing X)
    rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, ← IsScalarTower.algebraMap_apply]
    exact (comap_one_lt (infinityPlace W₂) (infinityPlace W₁) σ.toRingHom
      hσ (algebraMap F[X] W₂.FunctionField X)).mpr (one_lt_infinityPlace_X W₂)
end CoordinatePullback
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PullbackAdd
section
section
open Polynomial WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace TauCeti
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
namespace CoordinatePullback
variable [W₂.IsElliptic]
noncomputable def add (p q : CoordinatePullback W₁ W₂)
    (h : p.tautologicalPoint + q.tautologicalPoint ≠ 0) : CoordinatePullback W₁ W₂ :=
  CoordinateRing.evalAlgHom (Point.nonsingular_coords h).left
@[simp]
theorem add_of_X (p q : CoordinatePullback W₁ W₂)
    (h : p.tautologicalPoint + q.tautologicalPoint ≠ 0) :
    add p q h (AdjoinRoot.of W₂.polynomial X) =
      Point.xCoord (p.tautologicalPoint + q.tautologicalPoint) := by
  rw [add, CoordinateRing.evalAlgHom_of_X]
@[simp]
theorem add_root (p q : CoordinatePullback W₁ W₂)
    (h : p.tautologicalPoint + q.tautologicalPoint ≠ 0) :
    add p q h (AdjoinRoot.root W₂.polynomial) =
      Point.yCoord (p.tautologicalPoint + q.tautologicalPoint) := by
  rw [add, CoordinateRing.evalAlgHom_root]
@[simp]
theorem tautologicalPoint_add (p q : CoordinatePullback W₁ W₂)
    (h : p.tautologicalPoint + q.tautologicalPoint ≠ 0) :
    (add p q h).tautologicalPoint = p.tautologicalPoint + q.tautologicalPoint :=
  Point.eq_of_coords (tautologicalPoint_ne_zero _) h
    (by rw [xCoord_tautologicalPoint, add, CoordinateRing.evalAlgHom_of_X])
    (by rw [yCoord_tautologicalPoint, add, CoordinateRing.evalAlgHom_root])
theorem mapsInfinity_add (p q : CoordinatePullback W₁ W₂) (hp : p.MapsInfinity)
    (hq : q.MapsInfinity) (h : p.tautologicalPoint + q.tautologicalPoint ≠ 0) :
    (p.add q h).MapsInfinity := by
  have key : ∀ r : CoordinatePullback W₁ W₂, r.MapsInfinity →
      1 < (Place.infinity W₁).valuation (Point.xCoord r.tautologicalPoint) := fun r hr ↦ by
    rw [xCoord_tautologicalPoint, Place.valuation_infinity, ← AdjoinRoot.algebraMap_eq]
    exact (mapsInfinity_iff_one_lt_infinityPlace r).1 hr
  rw [mapsInfinity_iff_one_lt_infinityPlace, AdjoinRoot.algebraMap_eq, add_of_X,
    ← Place.valuation_infinity]
  exact one_lt_valuation_xCoord_add W₂ (Place.infinity W₁) (key p hp) (key q hq) h
end CoordinatePullback
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.GenericPoint
section
section
open Polynomial
open WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace TauCeti
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F}
namespace Isogeny
variable [W₂.IsElliptic]
@[simp]
theorem tautologicalPoint_eq_map_genericPoint (φ : Isogeny W₁ W₂) :
    φ.pullback.tautologicalPoint = Point.map φ.fieldPullback (genericPoint W₂) := by
  refine Point.eq_of_coords (CoordinatePullback.tautologicalPoint_ne_zero _) ?_ ?_ ?_
  · rw [genericPoint_eq_some, Point.map_some]
    exact Point.some_ne_zero _
  · rw [CoordinatePullback.xCoord_tautologicalPoint, Point.xCoord_map, xCoord_genericPoint,
      genericX_def, φ.fieldPullback_algebraMap, AdjoinRoot.mk_C]
  · rw [CoordinatePullback.yCoord_tautologicalPoint, Point.yCoord_map, yCoord_genericPoint,
      genericY_def, φ.fieldPullback_algebraMap, AdjoinRoot.mk_X]
variable [W₃.IsElliptic]
omit [W₂.IsElliptic] in
theorem tautologicalPoint_comp (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    (ψ.comp φ).pullback.tautologicalPoint =
      Point.map φ.fieldPullback ψ.pullback.tautologicalPoint := by
  rw [comp_pullback, CoordinatePullback.tautologicalPoint_comp]
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Add
section
section
open Polynomial WeierstrassCurve.Affine
namespace TauCeti
variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F}
namespace Isogeny
variable [W₂.IsElliptic]
namespace Hom
open scoped Classical in
noncomputable def tautologicalPoint (f : Hom W₁ W₂) : (W₂⁄W₁.FunctionField).toAffine.Point :=
  if hf : f = 0 then 0 else (toIsogeny hf).pullback.tautologicalPoint
@[simp]
theorem tautologicalPoint_zero : (0 : Hom W₁ W₂).tautologicalPoint = 0 :=
  dite_eq_left_of_eq_true (eq_true rfl)
@[simp]
theorem tautologicalPoint_ofIsogeny (φ : Isogeny W₁ W₂) :
    (ofIsogeny φ).tautologicalPoint = φ.pullback.tautologicalPoint := by
  rw [tautologicalPoint, dite_eq_right_of_eq_false (eq_false (ofIsogeny_ne_zero φ)),
    toIsogeny_ofIsogeny]
@[simp]
theorem tautologicalPoint_eq_zero_iff {f : Hom W₁ W₂} : f.tautologicalPoint = 0 ↔ f = 0 := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · exact iff_of_true tautologicalPoint_zero rfl
  · exact iff_of_false
      (tautologicalPoint_ofIsogeny φ ▸ CoordinatePullback.tautologicalPoint_ne_zero _)
      (ofIsogeny_ne_zero φ)
theorem tautologicalPoint_injective :
    Function.Injective (tautologicalPoint (W₁ := W₁) (W₂ := W₂)) := by
  intro f g h
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · exact (tautologicalPoint_eq_zero_iff.1 (h.symm.trans tautologicalPoint_zero)).symm
  rcases eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
  · exact tautologicalPoint_eq_zero_iff.1 (h.trans tautologicalPoint_zero)
  rw [tautologicalPoint_ofIsogeny, tautologicalPoint_ofIsogeny] at h
  rw [Isogeny.ext (CoordinatePullback.tautologicalPoint_injective h)]
theorem ext_tautologicalPoint {f g : Hom W₁ W₂} (h : f.tautologicalPoint = g.tautologicalPoint) :
    f = g :=
  tautologicalPoint_injective h
@[simp]
theorem tautologicalPoint_inj {f g : Hom W₁ W₂} :
    f.tautologicalPoint = g.tautologicalPoint ↔ f = g :=
  tautologicalPoint_injective.eq_iff
@[simp]
theorem tautologicalPoint_neg (f : Hom W₁ W₂) : (-f).tautologicalPoint = -f.tautologicalPoint := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · rw [Hom.neg_zero, tautologicalPoint_zero]; simp
  · simp only [neg_ofIsogeny, tautologicalPoint_ofIsogeny, Isogeny.tautologicalPoint_comp,
      negIsogeny_pullback, tautologicalPoint_negPullback, map_neg]
    rw [tautologicalPoint_eq_map_genericPoint]
theorem tautologicalPoint_mem_polePoints (f : Hom W₁ W₂) :
    f.tautologicalPoint ∈ polePoints W₂ (Place.infinity W₁) := by
  rw [mem_polePoints_iff]
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · exact Or.inl tautologicalPoint_zero
  · refine Or.inr ?_
    rw [tautologicalPoint_ofIsogeny, Place.valuation_infinity,
      CoordinatePullback.xCoord_tautologicalPoint, ← AdjoinRoot.algebraMap_eq]
    exact Isogeny.one_lt_infinityPlace_pullback_X φ
open scoped Classical in
noncomputable def ofPolePoint (Q : polePoints W₂ (Place.infinity W₁)) : Hom W₁ W₂ :=
  if hQ : (Q : (W₂⁄W₁.FunctionField).toAffine.Point) = 0 then 0 else
    ofIsogeny ⟨CoordinateRing.evalAlgHom (Point.nonsingular_coords hQ).left,
      CoordinatePullback.mapsInfinity_of_one_lt_infinityPlace _ (algebraMap F[X] _ X) (by
        rw [AdjoinRoot.algebraMap_eq, CoordinateRing.evalAlgHom_of_X, ← Place.valuation_infinity]
        exact ((mem_polePoints_iff _ _ _).1 Q.2).resolve_left hQ)⟩
@[simp]
theorem tautologicalPoint_ofPolePoint (Q : polePoints W₂ (Place.infinity W₁)) :
    (ofPolePoint Q).tautologicalPoint = Q := by
  by_cases hQ : (Q : (W₂⁄W₁.FunctionField).toAffine.Point) = 0
  · rw [ofPolePoint, dite_eq_left_of_eq_true (eq_true hQ), tautologicalPoint_zero, hQ]
  · rw [ofPolePoint, dite_eq_right_of_eq_false (eq_false hQ), tautologicalPoint_ofIsogeny]
    exact Point.eq_of_coords (CoordinatePullback.tautologicalPoint_ne_zero _) hQ
      (by rw [CoordinatePullback.xCoord_tautologicalPoint, CoordinateRing.evalAlgHom_of_X])
      (by rw [CoordinatePullback.yCoord_tautologicalPoint, CoordinateRing.evalAlgHom_root])
noncomputable instance : Add (Hom W₁ W₂) :=
  ⟨fun f g ↦ ofPolePoint (⟨f.tautologicalPoint, tautologicalPoint_mem_polePoints f⟩ +
    ⟨g.tautologicalPoint, tautologicalPoint_mem_polePoints g⟩)⟩
noncomputable instance : Sub (Hom W₁ W₂) := ⟨fun f g ↦ f + -g⟩
noncomputable instance : SMul ℕ (Hom W₁ W₂) := ⟨nsmulRec⟩
noncomputable instance : SMul ℤ (Hom W₁ W₂) := ⟨zsmulRec⟩
@[simp]
theorem tautologicalPoint_add (f g : Hom W₁ W₂) :
    (f + g).tautologicalPoint = f.tautologicalPoint + g.tautologicalPoint :=
  tautologicalPoint_ofPolePoint _
@[simp]
theorem tautologicalPoint_sub (f g : Hom W₁ W₂) :
    (f - g).tautologicalPoint = f.tautologicalPoint - g.tautologicalPoint := by
  rw [sub_eq_add_neg, ← tautologicalPoint_neg, ← tautologicalPoint_add]; rfl
@[simp]
theorem tautologicalPoint_nsmul (f : Hom W₁ W₂) (n : ℕ) :
    (n • f).tautologicalPoint = n • f.tautologicalPoint := by
  induction n with
  | zero => exact tautologicalPoint_zero.trans (zero_nsmul _).symm
  | succ n ih => rw [succ_nsmul, ← ih, ← tautologicalPoint_add]; rfl
@[simp]
theorem tautologicalPoint_zsmul (f : Hom W₁ W₂) (n : ℤ) :
    (n • f).tautologicalPoint = n • f.tautologicalPoint := by
  cases n with
  | ofNat n => exact (tautologicalPoint_nsmul f n).trans (natCast_zsmul _ _).symm
  | negSucc n => rw [negSucc_zsmul, ← tautologicalPoint_nsmul, ← tautologicalPoint_neg]; rfl
noncomputable instance : AddCommGroup (Hom W₁ W₂) :=
  Function.Injective.addCommGroup
    (fun f : Hom W₁ W₂ ↦ (⟨f.tautologicalPoint, tautologicalPoint_mem_polePoints f⟩ :
      polePoints W₂ (Place.infinity W₁)))
    (fun _ _ h ↦ tautologicalPoint_injective (congrArg Subtype.val h))
    (Subtype.ext tautologicalPoint_zero)
    (fun _ _ ↦ Subtype.ext (tautologicalPoint_add _ _))
    (fun _ ↦ Subtype.ext (tautologicalPoint_neg _))
    (fun _ _ ↦ Subtype.ext (tautologicalPoint_sub _ _))
    (fun _ _ ↦ Subtype.ext (tautologicalPoint_nsmul _ _))
    (fun _ _ ↦ Subtype.ext (tautologicalPoint_zsmul _ _))
noncomputable def polePointsAddEquiv : Hom W₁ W₂ ≃+ polePoints W₂ (Place.infinity W₁) where
  toFun f := ⟨f.tautologicalPoint, tautologicalPoint_mem_polePoints f⟩
  invFun := ofPolePoint
  left_inv _ := tautologicalPoint_injective (tautologicalPoint_ofPolePoint _)
  right_inv Q := Subtype.ext (tautologicalPoint_ofPolePoint Q)
  map_add' _ _ := Subtype.ext (tautologicalPoint_add _ _)
@[simp]
theorem polePointsAddEquiv_symm_apply (Q : polePoints W₂ (Place.infinity W₁)) :
    polePointsAddEquiv.symm Q = ofPolePoint Q :=
  (rfl)
@[simp]
theorem ofPolePoint_zero : ofPolePoint (0 : polePoints W₂ (Place.infinity W₁)) = 0 := by
  rw [← polePointsAddEquiv_symm_apply, map_zero]
@[simp]
theorem ofPolePoint_add (Q R : polePoints W₂ (Place.infinity W₁)) :
    ofPolePoint (Q + R) = ofPolePoint Q + ofPolePoint R := by
  rw [← polePointsAddEquiv_symm_apply, map_add, polePointsAddEquiv_symm_apply,
    polePointsAddEquiv_symm_apply]
@[simp]
theorem ofPolePoint_neg (Q : polePoints W₂ (Place.infinity W₁)) :
    ofPolePoint (-Q) = -ofPolePoint Q := by
  rw [← polePointsAddEquiv_symm_apply, map_neg, polePointsAddEquiv_symm_apply]
@[simp]
theorem coe_polePointsAddEquiv_apply (f : Hom W₁ W₂) :
    (polePointsAddEquiv f : (W₂⁄W₁.FunctionField).toAffine.Point) = f.tautologicalPoint :=
  (rfl)
theorem ofIsogeny_add_ofIsogeny_eq_zero {φ ψ : Isogeny W₁ W₂}
    (h : φ.pullback.tautologicalPoint + ψ.pullback.tautologicalPoint = 0) :
    ofIsogeny φ + ofIsogeny ψ = 0 :=
  tautologicalPoint_injective (by
    rw [tautologicalPoint_add, tautologicalPoint_ofIsogeny, tautologicalPoint_ofIsogeny, h,
      tautologicalPoint_zero])
theorem ofIsogeny_add_ofIsogeny (φ ψ : Isogeny W₁ W₂)
    (h : φ.pullback.tautologicalPoint + ψ.pullback.tautologicalPoint ≠ 0) :
    ofIsogeny φ + ofIsogeny ψ = ofIsogeny ⟨φ.pullback.add ψ.pullback h,
      CoordinatePullback.mapsInfinity_add _ _ φ.mapsInfinity ψ.mapsInfinity h⟩ :=
  tautologicalPoint_injective (by
    rw [tautologicalPoint_add, tautologicalPoint_ofIsogeny, tautologicalPoint_ofIsogeny,
      tautologicalPoint_ofIsogeny, CoordinatePullback.tautologicalPoint_add])
omit [W₂.IsElliptic] in
@[simp]
theorem tautologicalPoint_comp_ofIsogeny [W₃.IsElliptic] (g : Hom W₂ W₃) (φ : Isogeny W₁ W₂) :
    (g.comp (ofIsogeny φ)).tautologicalPoint = Point.map φ.fieldPullback g.tautologicalPoint := by
  rcases eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
  · rw [zero_comp, tautologicalPoint_zero, tautologicalPoint_zero, map_zero]
  · simp only [ofIsogeny_comp_ofIsogeny, tautologicalPoint_ofIsogeny,
      Isogeny.tautologicalPoint_comp]
omit [W₂.IsElliptic] in
@[simp]
theorem add_comp [W₃.IsElliptic] (g g' : Hom W₂ W₃) (f : Hom W₁ W₂) :
    (g + g').comp f = g.comp f + g'.comp f := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · rw [comp_zero, comp_zero, comp_zero, add_zero]
  · exact tautologicalPoint_injective (by
      simp only [tautologicalPoint_add, tautologicalPoint_comp_ofIsogeny, map_add])
omit [W₂.IsElliptic] in
@[simp]
theorem sub_comp [W₃.IsElliptic] (g g' : Hom W₂ W₃) (f : Hom W₁ W₂) :
    (g - g').comp f = g.comp f - g'.comp f := by
  rw [sub_eq_add_neg, add_comp, neg_comp, sub_eq_add_neg]
omit [W₂.IsElliptic] in
noncomputable def compRightHom [W₃.IsElliptic] (f : Hom W₁ W₂) : Hom W₂ W₃ →+ Hom W₁ W₃ where
  toFun g := g.comp f
  map_zero' := zero_comp f
  map_add' g g' := add_comp g g' f
omit [W₂.IsElliptic] in
@[simp]
theorem compRightHom_apply [W₃.IsElliptic] (f : Hom W₁ W₂) (g : Hom W₂ W₃) :
    compRightHom f g = g.comp f := (rfl)
omit [W₂.IsElliptic] in
@[simp]
theorem zsmul_comp [W₃.IsElliptic] (n : ℤ) (g : Hom W₂ W₃) (f : Hom W₁ W₂) :
    (n • g).comp f = n • g.comp f :=
  (compRightHom (W₃ := W₃) f).map_zsmul n g
omit [W₂.IsElliptic] in
@[simp]
theorem nsmul_comp [W₃.IsElliptic] (n : ℕ) (g : Hom W₂ W₃) (f : Hom W₁ W₂) :
    (n • g).comp f = n • g.comp f :=
  (compRightHom (W₃ := W₃) f).map_nsmul n g
end Hom
end Isogeny
end TauCeti
end
end

-- TauCeti.Algebra.Module.Torsion.Snake
section
section
open Function Submodule
open scoped Pointwise
namespace TauCeti
section Map
variable {R : Type*} [CommSemiring R] (r : R) {M N P : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
def torsionByMap (f : M →ₗ[R] N) : torsionBy R M r →ₗ[R] torsionBy R N r :=
  f.restrict fun x hx ↦ by
    rw [mem_torsionBy_iff] at hx ⊢
    rw [← map_smul, hx, map_zero]
@[simp]
theorem coe_torsionByMap_apply (f : M →ₗ[R] N) (x : torsionBy R M r) :
    (torsionByMap r f x : N) = f x :=
  (rfl)
@[simp]
theorem torsionByMap_id : torsionByMap r (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext
  rfl
theorem torsionByMap_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    torsionByMap r (g ∘ₗ f) = torsionByMap r g ∘ₗ torsionByMap r f := by
  ext
  rfl
theorem subtype_comp_torsionByMap (f : M →ₗ[R] N) :
    (torsionBy R N r).subtype ∘ₗ torsionByMap r f = f ∘ₗ (torsionBy R M r).subtype := by
  ext
  rfl
variable (M) in
theorem exact_subtype_torsionBy :
    Exact (torsionBy R M r).subtype (DistribSMul.toLinearMap R M r) := fun x ↦
  ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩
variable {r}
theorem injective_torsionByMap {f : M →ₗ[R] N} (hf : Injective f) :
    Injective (torsionByMap r f) := fun _ _ h ↦
  Subtype.ext <| hf <| congrArg Subtype.val h
theorem exact_torsionByMap {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfg : Exact f g) (hf : Injective f) :
    Exact (torsionByMap r f) (torsionByMap r g) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (hfg y).1 (congrArg Subtype.val hy)
    have hrx : r • x = 0 := hf <| by
      rw [map_smul, hx, map_zero]
      exact (mem_torsionBy_iff _ _).1 y.2
    exact ⟨⟨x, (mem_torsionBy_iff _ _).2 hrx⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext <| hfg.apply_apply_eq_zero x
end Map
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
section
section
open WeierstrassCurve
section
namespace TauCeti
end TauCeti
open TauCeti
section
variable {R S : Type*} [CommRing R] [CommRing S] {W : WeierstrassCurve R} (f : R →+* S)
  (hf : Function.Injective f)
def WeierstrassCurve.Affine.Point.mapAlong
    : W.toAffine.Point → (W.map f).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (f x) (f y) ((Affine.map_nonsingular W.toAffine hf x y).mpr h)
@[simp]
lemma WeierstrassCurve.Affine.Point.mapAlong_zero
    : WeierstrassCurve.Affine.Point.mapAlong f hf (0 : W.toAffine.Point) = 0 := by
  rfl
@[simp]
lemma WeierstrassCurve.Affine.Point.mapAlong_some
    {x y : R} (h : W.toAffine.Nonsingular x y) :
    WeierstrassCurve.Affine.Point.mapAlong f hf (.some x y h)
      = .some (f x) (f y) ((Affine.map_nonsingular W.toAffine hf x y).mpr h) := by
  simp [WeierstrassCurve.Affine.Point.mapAlong]
@[simp]
lemma WeierstrassCurve.Affine.Point.mapAlong_neg (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.mapAlong f hf (-P) = -WeierstrassCurve.Affine.Point.mapAlong f hf
        P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [Affine.Point.neg_some, WeierstrassCurve.Affine.Point.mapAlong_some,
      Affine.map_negY]
@[simp]
lemma WeierstrassCurve.Affine.Point.mapAlong_id (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.mapAlong (RingHom.id R) (fun _ _ h => h) P = P := by
  rcases P with _ | ⟨x, y, h⟩ <;> simp [WeierstrassCurve.Affine.Point.mapAlong]
@[simp]
lemma WeierstrassCurve.Affine.Point.mapAlong_mapAlong
    {T : Type*} [CommRing T] (g : S →+* T) (hg : Function.Injective g)
    (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.mapAlong g hg (WeierstrassCurve.Affine.Point.mapAlong f hf P) =
        WeierstrassCurve.Affine.Point.mapAlong (g.comp f) (hg.comp hf) P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl
lemma WeierstrassCurve.Affine.Point.mapAlong_injective
    : Function.Injective (WeierstrassCurve.Affine.Point.mapAlong f hf (W := W)) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) hP <;> simp only
      [WeierstrassCurve.Affine.Point.mapAlong] at hP
  · rfl
  · exact absurd hP (by simp)
  · exact absurd hP (by simp)
  · obtain ⟨hx, hy⟩ := Affine.Point.some.inj hP
    simp only [hf hx, hf hy]
lemma WeierstrassCurve.Affine.Point.mapAlong_surjective (hf' : Function.Surjective f) :
    Function.Surjective (WeierstrassCurve.Affine.Point.mapAlong f hf (W := W)) := by
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, rfl⟩
  · obtain ⟨x, rfl⟩ := hf' x
    obtain ⟨y, rfl⟩ := hf' y
    exact ⟨.some x y ((Affine.map_nonsingular W.toAffine hf x y).mp h), rfl⟩
section Field
variable {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K] [Algebra F K]
  {W : WeierstrassCurve F}
@[simp]
lemma WeierstrassCurve.Affine.Point.mapAlong_eq_map (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.mapAlong (algebraMap F K) (algebraMap F K).injective P
      = Affine.Point.map (W' := W) (Algebra.ofId F K) P := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (Affine.Point.map_zero (Algebra.ofId F K)).symm
  · rw [WeierstrassCurve.Affine.Point.mapAlong_some]
    exact (Affine.Point.map_some (W' := W) (F := F) (K := K) (Algebra.ofId F K) h).symm
end Field
section AlgHom
variable {F : Type*} [CommRing F] {W : WeierstrassCurve F}
lemma WeierstrassCurve.Affine.Point.map_eq_cast_mapAlong {L M : Type*} [Field L] [Field M]
    [Algebra F L] [Algebra F M] [DecidableEq L] [DecidableEq M] (σ : L →ₐ[F] M)
    (P : (W⁄L).toAffine.Point) :
    Affine.Point.map σ P = cast (congrArg (fun V : WeierstrassCurve M ↦ V.toAffine.Point)
      (W.map_baseChange σ)) (P.mapAlong (σ : L →+* M) (σ : L →+* M).injective) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, map_zero, WeierstrassCurve.Affine.Point.mapAlong_zero,
      Affine.Point.cast_zero (W.map_baseChange σ)]
  · rw [WeierstrassCurve.Affine.Point.mapAlong_some, Affine.Point.cast_some (W.map_baseChange σ),
      Affine.Point.map_some]
    simp only [AlgHom.coe_toRingHom]
end AlgHom
section FieldHom
variable {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
  {W : WeierstrassCurve F} (f : F →+* K) (hf : Function.Injective f)
@[simp]
theorem WeierstrassCurve.Affine.Point.mapAlong_add (P Q : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.mapAlong f hf (P + Q) =
      WeierstrassCurve.Affine.Point.mapAlong f hf P +
        WeierstrassCurve.Affine.Point.mapAlong f hf Q := by
  let _ : Algebra F K := f.toAlgebra
  have hmap (R : W.toAffine.Point) :
      WeierstrassCurve.Affine.Point.mapAlong f hf R =
        Affine.Point.map (W' := W) (Algebra.ofId F K) R := by
    simpa only [f.algebraMap_toAlgebra] using
      WeierstrassCurve.Affine.Point.mapAlong_eq_map (F := F) (K := K) R
  rw [hmap, hmap, hmap]
  simpa only using!
    (Affine.Point.map (W' := W) (Algebra.ofId F K)).map_add P Q
@[simp]
theorem WeierstrassCurve.Affine.Point.mapAlong_zsmul (n : ℤ) (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.mapAlong f hf (n • P) =
      n • WeierstrassCurve.Affine.Point.mapAlong f hf P :=
  map_zsmul (AddMonoidHom.mk' (WeierstrassCurve.Affine.Point.mapAlong f hf)
    (WeierstrassCurve.Affine.Point.mapAlong_add f hf)) n P
variable (W) in
noncomputable def WeierstrassCurve.torsionMapAlong (N : ℤ) :
    Submodule.torsionBy ℤ W.toAffine.Point N →+ Submodule.torsionBy ℤ (W.map f).toAffine.Point N :=
  (torsionByMap N (AddMonoidHom.mk' (WeierstrassCurve.Affine.Point.mapAlong f f.injective)
    (WeierstrassCurve.Affine.Point.mapAlong_add f f.injective)).toIntLinearMap).toAddMonoidHom
variable (W) in
@[simp]
theorem WeierstrassCurve.coe_torsionMapAlong_apply (N : ℤ)
    (S : Submodule.torsionBy ℤ W.toAffine.Point N) :
    (W.torsionMapAlong f N S : (W.map f).toAffine.Point) =
      (S : W.toAffine.Point).mapAlong f f.injective := by
  simp [WeierstrassCurve.torsionMapAlong]
variable (W) in
theorem WeierstrassCurve.torsionMapAlong_injective (N : ℤ) :
    Function.Injective (W.torsionMapAlong f N) :=
  injective_torsionByMap (WeierstrassCurve.Affine.Point.mapAlong_injective f f.injective)
end FieldHom
section IterateFrobenius
variable (p : ℕ) [ExpChar R p]
theorem WeierstrassCurve.Affine.Point.mapAlong_iterateFrobenius_some (n : ℕ)
    (hinj : Function.Injective (iterateFrobenius R p n)) {x y : R}
    (h : W.toAffine.Nonsingular x y) :
    WeierstrassCurve.Affine.Point.mapAlong (iterateFrobenius R p n) hinj (.some x y h) =
      .some (x ^ p ^ n) (y ^ p ^ n)
        ((Affine.map_nonsingular W.toAffine hinj x y).mpr h) := by
  simp [iterateFrobenius_def]
end IterateFrobenius
end
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.Chord
section
section
namespace WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] {W : Affine R} {x₁ y₁ x₂ y₂ : R}
theorem Y_sub_Y_mul_Y_add_Y_eq (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂) :
    (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₁ + W.a₃) =
      (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂) := by
  rw [equation_iff] at h₁ h₂
  linear_combination h₁ - h₂
theorem Y_sub_Y_mul_Y_sub_negY_eq (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂) :
    (y₁ - y₂) * (y₁ - W.negY x₂ y₂) =
      (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) := by
  rw [negY]
  linear_combination -Y_sub_Y_mul_Y_add_Y_eq h₂ h₁
end WeierstrassCurve.Affine
end
end
