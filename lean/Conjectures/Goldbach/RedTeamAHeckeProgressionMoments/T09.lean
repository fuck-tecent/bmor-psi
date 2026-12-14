import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Basic.Finite.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T08

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.FunctionField.AffineModel.Prime
section
section
open IsDedekindDomain
namespace TauCeti
namespace Place
universe u v w
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  {R : Type w} [CommRing R] [Algebra R F]
section Correspondence
variable [Algebra k R] [IsScalarTower k R F]
variable [IsDedekindDomain R] [IsFractionRing R F]
variable (k F)
@[simp]
theorem center_ofPrime (𝔭 : HeightOneSpectrum R) :
    (ofPrime k F 𝔭).center (algebraMap_mem_integers_ofPrime k F 𝔭) = 𝔭 :=
  ((ofPrime k F 𝔭).eq_center _ (valuation_ofPrime k F 𝔭).symm).symm
@[simp]
theorem ofPrime_center (P : Place k F) (hR : ∀ r : R, algebraMap R F r ∈ P.integers) :
    ofPrime k F (P.center hR) = P :=
  Place.ext (by rw [valuation_ofPrime, P.valuation_center hR])
variable (R) in
noncomputable def heightOneSpectrumEquiv :
    {P : Place k F // ∀ r : R, algebraMap R F r ∈ P.integers} ≃ HeightOneSpectrum R where
  toFun P := P.1.center P.2
  invFun 𝔭 := ⟨ofPrime k F 𝔭, algebraMap_mem_integers_ofPrime k F 𝔭⟩
  left_inv P := Subtype.ext (ofPrime_center k F P.1 P.2)
  right_inv 𝔭 := center_ofPrime k F 𝔭
@[simp]
theorem heightOneSpectrumEquiv_apply
    (P : {P : Place k F // ∀ r : R, algebraMap R F r ∈ P.integers}) :
    heightOneSpectrumEquiv k F R P = P.1.center P.2 := (rfl)
@[simp]
theorem coe_heightOneSpectrumEquiv_symm_apply (𝔭 : HeightOneSpectrum R) :
    ((heightOneSpectrumEquiv k F R).symm 𝔭).1 = ofPrime k F 𝔭 := (rfl)
theorem exists_eq_ofPrime_iff (P : Place k F) :
    (∃ 𝔭 : HeightOneSpectrum R, ofPrime k F 𝔭 = P) ↔ ∀ r : R, algebraMap R F r ∈ P.integers :=
  ⟨fun ⟨𝔭, h⟩ r ↦ h ▸ algebraMap_mem_integers_ofPrime k F 𝔭 r,
    fun hR ↦ ⟨P.center hR, ofPrime_center k F P hR⟩⟩
variable (R) in
theorem range_ofPrime :
    Set.range (ofPrime (R := R) k F) = {P : Place k F | ∀ r : R, algebraMap R F r ∈ P.integers} :=
  Set.ext fun P ↦ exists_eq_ofPrime_iff k F P
variable (R) in
theorem compl_range_ofPrime :
    (Set.range (ofPrime (R := R) k F))ᶜ =
      {P : Place k F | ∃ r : R, algebraMap R F r ∉ P.integers} := by
  rw [range_ofPrime]
  ext P
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall]
end Correspondence
section ResidueField
variable (P : Place k F) (hR : ∀ r : R, algebraMap R F r ∈ P.integers)
include hR
noncomputable def residueRingHom : R →+* P.ResidueField :=
  (IsLocalRing.residue P.integers).comp ((algebraMap R F).codRestrict P.integers hR)
@[simp]
theorem residueRingHom_apply (r : R) :
    P.residueRingHom hR r = IsLocalRing.residue P.integers ⟨algebraMap R F r, hR r⟩ := (rfl)
variable [IsFractionRing R F]
@[simp]
theorem ker_residueRingHom : RingHom.ker (P.residueRingHom hR) = (P.center hR).asIdeal := by
  ext r
  rw [RingHom.mem_ker, residueRingHom_apply, P.residue_eq_zero_iff_valuation_lt_one,
    P.mem_center_asIdeal hR]
variable [IsDedekindDomain R]
theorem residueRingHom_surjective : Function.Surjective (P.residueRingHom hR) := by
  intro y
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨c, hc⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer (P.center hR)
    (by rw [P.valuation_center hR]; exact P.mem_integers_iff.mp a.2) 1
  rw [Units.val_one, P.valuation_center hR] at hc
  refine ⟨c, ?_⟩
  rw [residueRingHom_apply, ← sub_eq_zero, ← map_sub, P.residue_eq_zero_iff_valuation_lt_one]
  push_cast
  exact hc
noncomputable def quotientRingEquivResidueField :
    (R ⧸ (P.center hR).asIdeal) ≃+* P.ResidueField :=
  (Ideal.quotEquivOfEq (P.ker_residueRingHom hR).symm).trans
    (RingHom.quotientKerEquivOfSurjective (P.residueRingHom_surjective hR))
@[simp]
theorem quotientRingEquivResidueField_mk (r : R) :
    P.quotientRingEquivResidueField hR (Ideal.Quotient.mk (P.center hR).asIdeal r)
      = P.residueRingHom hR r := (rfl)
variable [Algebra k R] [IsScalarTower k R F]
noncomputable def residueHom : R →ₐ[k] P.ResidueField :=
  { P.residueRingHom hR with
    commutes' := fun c ↦ show
      P.residueRingHom hR (algebraMap k R c) = algebraMap k P.ResidueField c from by
        rw [residueRingHom_apply, IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
          IsLocalRing.ResidueField.algebraMap_eq]
        exact congrArg (IsLocalRing.residue _)
          (Subtype.ext (IsScalarTower.algebraMap_apply k R F c).symm) }
omit [IsFractionRing R F] [IsDedekindDomain R] in
@[simp]
theorem residueHom_apply (r : R) :
    P.residueHom hR r = IsLocalRing.residue P.integers ⟨algebraMap R F r, hR r⟩ := (rfl)
noncomputable def quotientAlgEquivResidueField :
    (R ⧸ (P.center hR).asIdeal) ≃ₐ[k] P.ResidueField :=
  { P.quotientRingEquivResidueField hR with
    commutes' := fun c ↦ show
      P.quotientRingEquivResidueField hR (algebraMap k _ c) = algebraMap k P.ResidueField c from by
        rw [← Ideal.Quotient.mk_comp_algebraMap, RingHom.comp_apply,
          quotientRingEquivResidueField_mk]
        exact (P.residueHom hR).commutes c }
@[simp]
theorem quotientAlgEquivResidueField_mk (r : R) :
    P.quotientAlgEquivResidueField hR (Ideal.Quotient.mk (P.center hR).asIdeal r)
      = P.residueHom hR r := (rfl)
theorem degree_eq_finrank_quotient_center :
    P.degree = Module.finrank k (R ⧸ (P.center hR).asIdeal) := by
  rw [P.degree_eq_finrank]
  exact ((P.quotientAlgEquivResidueField hR).toLinearEquiv.finrank_eq).symm
end ResidueField
end Place
section HolomorphyRing
universe u v
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F] {S : Set (Place k F)}
  [IsDedekindDomain ↥(holomorphyRing S)] [IsFractionRing ↥(holomorphyRing S) F]
noncomputable def holomorphyRingHeightOneSpectrumEquiv (hF : IsFunctionField k F) :
    S ≃ HeightOneSpectrum ↥(holomorphyRing S) :=
  (Equiv.subtypeEquivRight fun _ ↦
      (forall_algebraMap_mem_integers_holomorphyRing_iff hF).symm).trans
    (Place.heightOneSpectrumEquiv k F ↥(holomorphyRing S))
@[simp]
theorem holomorphyRingHeightOneSpectrumEquiv_apply (hF : IsFunctionField k F) (P : S) :
    holomorphyRingHeightOneSpectrumEquiv hF P =
      (P : Place k F).center
        ((forall_algebraMap_mem_integers_holomorphyRing_iff hF).mpr P.2) :=
  Place.heightOneSpectrumEquiv_apply k F _
@[simp]
theorem coe_holomorphyRingHeightOneSpectrumEquiv_symm_apply (hF : IsFunctionField k F)
    (𝔭 : HeightOneSpectrum ↥(holomorphyRing S)) :
    ((holomorphyRingHeightOneSpectrumEquiv hF).symm 𝔭 : Place k F) = Place.ofPrime k F 𝔭 :=
  Place.coe_heightOneSpectrumEquiv_symm_apply k F 𝔭
end HolomorphyRing
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.CoordinateRingIntegral
section
section
open Polynomial WeierstrassCurve.Affine
namespace Valuation
variable {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {W : WeierstrassCurve.Affine F} (v : Valuation W.FunctionField Γ₀) [v.IsTrivialOn F]
theorem algebraMap_coordinateRing_le_one
    (hx : v (algebraMap F[X] W.FunctionField Polynomial.X) ≤ 1) (r : W.CoordinateRing) :
    v (algebraMap W.CoordinateRing W.FunctionField r) ≤ 1 := by
  have hpoly : ∀ q : F[X], v (algebraMap F[X] W.FunctionField q) ≤ 1 := fun q ↦ by
    rw [algebraMap_eq_aeval_genericX]
    have hx' : v W.genericX ≤ 1 := by rwa [genericX_eq_algebraMap]
    exact v.aeval_le_one (Valuation.IsTrivialOn.valuation_algebraMap_le_one v) hx' q
  let _ : Algebra F[X] v.integer :=
    ((algebraMap F[X] W.FunctionField).codRestrict _ fun q ↦ hpoly q).toAlgebra
  have halgebraMap : ∀ q : F[X],
      algebraMap v.integer W.FunctionField (algebraMap F[X] v.integer q)
        = algebraMap F[X] W.FunctionField q := fun _ ↦ rfl
  have _ : IsScalarTower F[X] v.integer W.FunctionField :=
    IsScalarTower.of_algebraMap_eq halgebraMap
  have : Algebra.IsIntegral F[X] W.CoordinateRing := Algebra.IsIntegral.of_finite _ _
  have hint : IsIntegral F[X] (algebraMap W.CoordinateRing W.FunctionField r) :=
    (Algebra.IsIntegral.isIntegral r).map
      (IsScalarTower.toAlgHom F[X] W.CoordinateRing W.FunctionField)
  exact (Valuation.Integers.isIntegral_iff_v_le_one (Valuation.integer.integers v)).1
    hint.tower_top
end Valuation
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
section
section
open Polynomial Polynomial.Bivariate WeierstrassCurve IsDedekindDomain
open scoped RatFunc WithZero
namespace TauCeti
namespace Place
variable {F : Type*} [Field F]
variable (W : WeierstrassCurve.Affine F)
noncomputable def infinity : Place F W.FunctionField where
  valuation := W.infinityPlace
  valuation_surjective := by
    intro z
    rcases GroupWithZero.eq_zero_or_unit z with rfl | ⟨z, rfl⟩
    · exact ⟨0, map_zero _⟩
    · refine ⟨(algebraMap W.CoordinateRing W.FunctionField
          (algebraMap F[X] W.CoordinateRing Polynomial.X) /
          algebraMap W.CoordinateRing W.FunctionField
            (WeierstrassCurve.Affine.CoordinateRing.mk W Y)) ^
          (-WithZero.log z.val), ?_⟩
      rw [map_zpow₀, WeierstrassCurve.Affine.infinityPlace.X_div_mk_Y W,
        ← WithZero.exp_zsmul]
      simp [WithZero.exp_log]
  isTrivialOn := inferInstance
@[simp]
theorem valuation_infinity : (infinity W).valuation = W.infinityPlace := by
  rw [infinity]
private theorem exists_sub_C_eq_zero_or_intDegree_neg (A : RatFunc F)
    (hA : A.intDegree ≤ 0) :
    ∃ c : F, A - RatFunc.C c = 0 ∨ (A - RatFunc.C c).intDegree < 0 := by
  have hden : A.denom.Monic := A.monic_denom
  have hdenMap0 : algebraMap F[X] (RatFunc F) A.denom ≠ 0 := by simpa using A.denom_ne_zero
  obtain ⟨c, hc⟩ : ∃ c : F, A.num /ₘ A.denom = Polynomial.C c := by
    refine ⟨_, Polynomial.eq_C_of_natDegree_eq_zero ?_⟩
    rw [Polynomial.natDegree_divByMonic _ hden]
    rw [RatFunc.intDegree] at hA
    omega
  refine ⟨c, ?_⟩
  have hnum : A.num %ₘ A.denom = A.num - Polynomial.C c * A.denom := by
    have h := Polynomial.modByMonic_add_div A.num A.denom
    rw [hc] at h
    linear_combination h
  have hnumA : algebraMap F[X] (RatFunc F) A.num = A * algebraMap F[X] (RatFunc F) A.denom :=
    (div_eq_iff hdenMap0).mp (RatFunc.num_div_denom A)
  have key : A - RatFunc.C c = algebraMap F[X] (RatFunc F) (A.num %ₘ A.denom) /
      algebraMap F[X] (RatFunc F) A.denom := by
    rw [eq_div_iff hdenMap0, hnum]
    simp only [map_sub, map_mul, RatFunc.algebraMap_C, hnumA]
    ring
  rw [key]
  rcases eq_or_ne (A.num %ₘ A.denom) 0 with h0 | h0
  · exact Or.inl (by simp [h0])
  · refine Or.inr ?_
    rw [RatFunc.intDegree_div (by simpa using h0) hdenMap0, RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial]
    have h := Polynomial.natDegree_lt_natDegree h0 (Polynomial.degree_modByMonic_lt A.num hden)
    omega
variable {W}
theorem exists_eq_ofPrime_iff_valuation_X_le_one [IsDedekindDomain W.CoordinateRing]
    (P : Place F W.FunctionField) :
    (∃ 𝔭 : HeightOneSpectrum W.CoordinateRing,
        ofPrime F W.FunctionField 𝔭 = P) ↔
      P.valuation (algebraMap F[X] W.FunctionField Polynomial.X) ≤ 1 := by
  rw [exists_eq_ofPrime_iff]
  constructor
  · intro hR
    simpa only [IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField] using
      P.mem_integers_iff.mp (hR (algebraMap F[X] W.CoordinateRing Polynomial.X))
  · intro hx r
    exact P.mem_integers_iff.mpr (P.valuation.algebraMap_coordinateRing_le_one hx r)
theorem eq_infinity_or_existsUnique_eq_ofPrime [IsDedekindDomain W.CoordinateRing]
    (P : Place F W.FunctionField) :
    P = infinity W ∨ ∃! 𝔭 : HeightOneSpectrum W.CoordinateRing,
      ofPrime F W.FunctionField 𝔭 = P := by
  rcases lt_or_ge 1 (P.valuation (algebraMap F[X] W.FunctionField Polynomial.X)) with hx | hx
  · left
    exact P.eq_of_isEquiv (W.isEquiv_infinityPlace_of_one_lt (v := P.valuation) hx)
  · right
    obtain ⟨𝔭, h𝔭⟩ := (exists_eq_ofPrime_iff_valuation_X_le_one P).mpr hx
    refine ⟨𝔭, h𝔭, fun 𝔮 h𝔮 ↦ ?_⟩
    exact ofPrime_injective F W.FunctionField (h𝔮.trans h𝔭.symm)
theorem valuation_algebraMap_le_one_of_ne_infinity {Q : Place F W.FunctionField}
    (hQ : Q ≠ infinity W) (r : W.CoordinateRing) :
    Q.valuation (algebraMap W.CoordinateRing W.FunctionField r) ≤ 1 :=
  Q.valuation.algebraMap_coordinateRing_le_one (le_of_not_gt fun hx ↦
    hQ (Q.eq_of_isEquiv (W.isEquiv_infinityPlace_of_one_lt (v := Q.valuation) hx))) r
@[simp]
theorem exists_one_lt_valuation_algebraMap_iff_eq_infinity [IsDedekindDomain W.CoordinateRing]
    (Q : Place F W.FunctionField) :
    (∃ r : W.CoordinateRing, 1 < Q.valuation (algebraMap W.CoordinateRing W.FunctionField r)) ↔
      Q = infinity W := by
  constructor
  · rintro ⟨r, hr⟩
    rcases eq_infinity_or_existsUnique_eq_ofPrime (W := W) Q with h | ⟨𝔭, h𝔭, -⟩
    · exact h
    · exact absurd ((exists_eq_ofPrime_iff F W.FunctionField Q).mp ⟨𝔭, h𝔭⟩ r)
        (by simpa using hr)
  · rintro rfl
    refine ⟨algebraMap F[X] W.CoordinateRing X, ?_⟩
    rw [valuation_infinity,
      ← IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField]
    exact W.one_lt_infinityPlace_X
@[simp]
theorem degree_infinity : (infinity W).degree = 1 := by
  classical
  rw [(infinity W).degree_eq_one_iff_forall_exists_valuation_sub_lt_one]
  intro f hf
  rw [(infinity W).mem_integers_iff, valuation_infinity] at hf
  obtain ⟨A, B, hAB⟩ := WeierstrassCurve.Affine.exists_ratFunc_add_mul_mk_Y W f
  have hdegrees := (WeierstrassCurve.Affine.val_add_mul_mk_Y_le_one_iff W.infinityPlace
    (WeierstrassCurve.Affine.one_lt_infinityPlace_X W) A B).mp (hAB.symm ▸ hf)
  have hAdegree : A.intDegree ≤ 0 := hdegrees.1.elim (fun h ↦ h ▸ by simp) id
  obtain ⟨c, hAc⟩ := exists_sub_C_eq_zero_or_intDegree_neg A hAdegree
  refine ⟨c, ?_⟩
  have hAval : W.infinityPlace
      (algebraMap (RatFunc F) W.FunctionField (A - RatFunc.C c)) < 1 := by
    rcases hAc with hAc | hAc
    · simp [hAc]
    · have hAc0 : A - RatFunc.C c ≠ 0 := by
        intro h
        simp [h] at hAc
      rw [WeierstrassCurve.Affine.infinityPlace_algebraMap_ratFunc W hAc0,
        ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
  have hBval : W.infinityPlace
      (algebraMap (RatFunc F) W.FunctionField B *
        algebraMap W.CoordinateRing W.FunctionField
          (WeierstrassCurve.Affine.CoordinateRing.mk W Y)) < 1 := by
    rcases hdegrees.2 with hB | hBdegree
    · simp [hB]
    · by_cases hB0 : B = 0
      · simp [hB0]
      · rw [map_mul, WeierstrassCurve.Affine.infinityPlace_algebraMap_ratFunc W hB0,
          WeierstrassCurve.Affine.infinityPlace.mk_Y, ← WithZero.exp_add,
          ← WithZero.exp_zero, WithZero.exp_lt_exp]
        omega
  calc
    W.infinityPlace (f - algebraMap F W.FunctionField c) =
        W.infinityPlace
          (algebraMap (RatFunc F) W.FunctionField (A - RatFunc.C c) +
            algebraMap (RatFunc F) W.FunctionField B *
              algebraMap W.CoordinateRing W.FunctionField
                (WeierstrassCurve.Affine.CoordinateRing.mk W Y)) := by
      congr 1
      rw [← hAB, map_sub, IsScalarTower.algebraMap_apply F (RatFunc F) W.FunctionField,
        RatFunc.algebraMap_eq_C]
      ring
    _ < 1 := W.infinityPlace.map_add_lt hAval hBval
@[simp]
theorem infinity_ne_ofPrime [IsDedekindDomain W.CoordinateRing]
    (𝔭 : HeightOneSpectrum W.CoordinateRing) :
    infinity W ≠ ofPrime F W.FunctionField 𝔭 := by
  intro h
  have hvaluation := congrArg Place.valuation h
  rw [valuation_infinity, valuation_ofPrime] at hvaluation
  exact WeierstrassCurve.Affine.infinityPlace_ne_heightOneSpectrum_valuation W 𝔭 hvaluation
theorem not_isEquiv_infinityPlace_valuation [IsDedekindDomain W.CoordinateRing]
    (𝔭 : HeightOneSpectrum W.CoordinateRing) :
    ¬ W.infinityPlace.IsEquiv (𝔭.valuation W.FunctionField) := fun hE ↦
  infinity_ne_ofPrime 𝔭 (Place.eq_of_isEquiv (by rwa [valuation_infinity, valuation_ofPrime]))
variable (W) [IsDedekindDomain W.CoordinateRing]
private noncomputable def affineOrInfinityToDegreeOnePlace :
    WithZero { 𝔭 : HeightOneSpectrum W.CoordinateRing //
      Module.finrank F (W.CoordinateRing ⧸ 𝔭.asIdeal) = 1 } →
      { P : Place F W.FunctionField // P.degree = 1 }
  | none => ⟨infinity W, degree_infinity (W := W)⟩
  | some 𝔭 => ⟨ofPrime F W.FunctionField 𝔭.1, by
      rw [degree_ofPrime]
      exact 𝔭.2⟩
private theorem affineOrInfinityToDegreeOnePlace_bijective :
    Function.Bijective (affineOrInfinityToDegreeOnePlace W) := by
  constructor
  · rintro (_ | 𝔭) (_ | 𝔮) h
    · rfl
    · exact (infinity_ne_ofPrime (W := W) 𝔮.1 (congrArg Subtype.val h)).elim
    · exact (infinity_ne_ofPrime (W := W) 𝔭.1 (congrArg Subtype.val h).symm).elim
    · congr 1
      apply Subtype.ext
      exact ofPrime_injective F W.FunctionField (congrArg Subtype.val h)
  · intro P
    rcases eq_infinity_or_existsUnique_eq_ofPrime P.1 with hP | ⟨𝔭, h𝔭, -⟩
    · refine ⟨none, Subtype.ext hP.symm⟩
    · have hdegree : Module.finrank F (W.CoordinateRing ⧸ 𝔭.asIdeal) = 1 := by
        rw [← degree_ofPrime F W.FunctionField 𝔭, h𝔭]
        exact P.2
      exact ⟨some ⟨𝔭, hdegree⟩, Subtype.ext h𝔭⟩
noncomputable def degreeOneAffineOrInfinityEquiv :
    WithZero { 𝔭 : HeightOneSpectrum W.CoordinateRing //
      Module.finrank F (W.CoordinateRing ⧸ 𝔭.asIdeal) = 1 } ≃
      { P : Place F W.FunctionField // P.degree = 1 } :=
  Equiv.ofBijective (affineOrInfinityToDegreeOnePlace W)
    (affineOrInfinityToDegreeOnePlace_bijective W)
@[simp]
theorem coe_degreeOneAffineOrInfinityEquiv_none :
    (degreeOneAffineOrInfinityEquiv W (0 : WithZero
      { 𝔭 : HeightOneSpectrum W.CoordinateRing //
        Module.finrank F (W.CoordinateRing ⧸ 𝔭.asIdeal) = 1 })).1 = infinity W := by
  rfl
@[simp]
theorem coe_degreeOneAffineOrInfinityEquiv_some
    (𝔭 : { 𝔭 : HeightOneSpectrum W.CoordinateRing //
      Module.finrank F (W.CoordinateRing ⧸ 𝔭.asIdeal) = 1 }) :
    (degreeOneAffineOrInfinityEquiv W (𝔭 : WithZero _)).1 =
      ofPrime F W.FunctionField 𝔭.1 := by
  rfl
end Place
end TauCeti
namespace WeierstrassCurve.Affine
open TauCeti WeierstrassCurve.Affine
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
noncomputable def pointEquivDegreeOnePlace :
    W.Point ≃ { P : Place F W.FunctionField // P.degree = 1 } :=
  W.pointEquiv.trans <|
    (CoordinateRing.equationEquivDegreeOnePlace W).optionCongr.trans
      (Place.degreeOneAffineOrInfinityEquiv W)
@[simp]
theorem coe_pointEquivDegreeOnePlace_zero :
    (pointEquivDegreeOnePlace W .zero).1 = Place.infinity W := by
  exact Place.coe_degreeOneAffineOrInfinityEquiv_none W
@[simp]
theorem coe_pointEquivDegreeOnePlace_mk {x y : F} (h : W.Equation x y) :
    (pointEquivDegreeOnePlace W (.mk h)).1 =
      Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h) := by
  rw [← CoordinateRing.equationEquivDegreeOnePlace_apply_coe ⟨(x, y), h⟩]
  exact Place.coe_degreeOneAffineOrInfinityEquiv_some W
    (CoordinateRing.equationEquivDegreeOnePlace W ⟨(x, y), h⟩)
@[simp]
theorem coe_pointEquivDegreeOnePlace_some {x y : F} (h : W.Nonsingular x y) :
    (pointEquivDegreeOnePlace W (.some x y h)).1 =
      Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h.left) :=
  coe_pointEquivDegreeOnePlace_mk W h.left
@[simp]
theorem pointEquivDegreeOnePlace_symm_infinity :
    (pointEquivDegreeOnePlace W).symm
      ⟨Place.infinity W, Place.degree_infinity (W := W)⟩ = .zero := by
  apply (pointEquivDegreeOnePlace W).injective
  apply Subtype.ext
  simp
@[simp]
theorem pointEquivDegreeOnePlace_symm_ofPrime {x y : F} (h : W.Equation x y) :
    (pointEquivDegreeOnePlace W).symm
      ⟨Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h), by
        rw [Place.degree_ofPrime]
        exact CoordinateRing.pointPlace.finrank_residueField_eq_one h⟩ = .mk h := by
  apply (pointEquivDegreeOnePlace W).injective
  apply Subtype.ext
  simp
end WeierstrassCurve.Affine
end
end

-- TauCeti.RingTheory.PowerSeries.SelfConvolution
section
section
open Finset
namespace PowerSeries
section Convolution
variable {R : Type*} [AddCommMonoid R] [Mul R]
def selfConvTwo (f : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range (n + 1), f i * f (n - i)
theorem selfConvTwo_def (f : ℕ → R) (n : ℕ) :
    selfConvTwo f n = ∑ i ∈ range (n + 1), f i * f (n - i) := (rfl)
def selfConvThree (f : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1), f i * f j * f (n - i - j)
theorem selfConvThree_def (f : ℕ → R) (n : ℕ) :
    selfConvThree f n = ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1), f i * f j * f (n - i - j) :=
  (rfl)
theorem selfConvTwo_congr_le {f g : ℕ → R} {m : ℕ} (h : ∀ k, k ≤ m → f k = g k) :
    selfConvTwo f m = selfConvTwo g m := by
  rw [selfConvTwo_def, selfConvTwo_def]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [h i (by omega), h _ (by omega)]
theorem selfConvThree_congr_le {f g : ℕ → R} {m : ℕ} (h : ∀ k, k ≤ m → f k = g k) :
    selfConvThree f m = selfConvThree g m := by
  rw [selfConvThree_def, selfConvThree_def]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hi hj
  rw [h i (by omega), h j (by omega), h _ (by omega)]
theorem selfConvTwo_truncate_of_lt (f : ℕ → R) {k n : ℕ} (h : k < n) :
    selfConvTwo (fun m => if m < n then f m else 0) k = selfConvTwo f k :=
  selfConvTwo_congr_le fun j hj => by simp [show j < n by omega]
theorem selfConvThree_truncate_of_lt (f : ℕ → R) {k n : ℕ} (h : k < n) :
    selfConvThree (fun m => if m < n then f m else 0) k = selfConvThree f k :=
  selfConvThree_congr_le fun j hj => by simp [show j < n by omega]
end Convolution
section ConvolutionZero
variable {R : Type*} [NonUnitalNonAssocSemiring R]
theorem selfConvTwo_congr {f g : ℕ → R} (hf : f 0 = 0) (hg : g 0 = 0) {n : ℕ}
    (h : ∀ m, m < n → f m = g m) : selfConvTwo f n = selfConvTwo g n := by
  rw [selfConvTwo_def, selfConvTwo_def]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  obtain rfl | rfl | ⟨hi0, hin⟩ : i = 0 ∨ i = n ∨ 0 < i ∧ i < n := by omega
  · simp [hf, hg]
  · simp [hf, hg]
  · rw [h i hin, h _ (by omega)]
theorem selfConvThree_congr {f g : ℕ → R} (hf : f 0 = 0) (hg : g 0 = 0) {n : ℕ}
    (h : ∀ m, m < n → f m = g m) : selfConvThree f n = selfConvThree g n := by
  rw [selfConvThree_def, selfConvThree_def]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hi hj
  obtain rfl | rfl | ⟨hi0, hin⟩ : i = 0 ∨ i = n ∨ 0 < i ∧ i < n := by omega
  · simp [hf, hg]
  · simp [hf, hg]
  · rw [h i hin, h j (by omega), h _ (by omega)]
theorem selfConvTwo_truncate (f : ℕ → R) (hf : f 0 = 0) (n : ℕ) :
    selfConvTwo (fun m => if m < n then f m else 0) n = selfConvTwo f n :=
  selfConvTwo_congr (by simp [hf]) hf fun m hm => by simp [hm]
theorem selfConvThree_truncate (f : ℕ → R) (hf : f 0 = 0) (n : ℕ) :
    selfConvThree (fun m => if m < n then f m else 0) n = selfConvThree f n :=
  selfConvThree_congr (by simp [hf]) hf fun m hm => by simp [hm]
theorem selfConvTwo_eq_zero {f : ℕ → R} {d : ℕ} (hf : ∀ k, k < d → f k = 0) {n : ℕ}
    (hn : n < 2 * d) : selfConvTwo f n = 0 := by
  rw [selfConvTwo_def]
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  obtain h | h : i < d ∨ n - i < d := by omega
  · simp [hf i h]
  · simp [hf _ h]
theorem selfConvThree_eq_zero {f : ℕ → R} {d : ℕ} (hf : ∀ k, k < d → f k = 0) {n : ℕ}
    (hn : n < 3 * d) : selfConvThree f n = 0 := by
  rw [selfConvThree_def]
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  simp only [mem_range] at hi hj
  obtain h | h | h : i < d ∨ j < d ∨ n - i - j < d := by omega
  · simp [hf i h]
  · simp [hf j h]
  · simp [hf _ h]
end ConvolutionZero
section Coeff
variable {R : Type*} [Semiring R]
theorem coeff_mul_congr {q v v' : PowerSeries R} (hq : constantCoeff q = 0) {n : ℕ}
    (h : ∀ m, m < n → coeff m v = coeff m v') : coeff n (q * v) = coeff n (q * v') := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rcases Nat.eq_zero_or_pos p.1 with h1 | h1
  · simp [h1, hq]
  · rw [h p.2 (by omega)]
theorem coeff_pow_two_eq_selfConvTwo (w : PowerSeries R) (n : ℕ) :
    coeff n (w ^ 2) = selfConvTwo (fun k => coeff k w) n := by
  rw [sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, selfConvTwo_def]
theorem coeff_pow_three_eq_selfConvThree (w : PowerSeries R) (n : ℕ) :
    coeff n (w ^ 3) = selfConvThree (fun k => coeff k w) n := by
  rw [pow_succ', coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, selfConvThree_def]
  simp [coeff_pow_two_eq_selfConvTwo, selfConvTwo_def, mul_sum, mul_assoc]
end Coeff
end PowerSeries
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.WExpansion
section
section
namespace WeierstrassCurve
variable {R : Type*} [CommSemiring R]
private def formalWStep (W : WeierstrassCurve R) (n : ℕ) (ih : ∀ m, m < n → R) : R :=
  if n < 3 then 0 else if n = 3 then 1 else
  let w : ℕ → R := fun m => if h : m < n then ih m h else 0
  W.a₁ * w (n - 1) + W.a₂ * w (n - 2) + W.a₃ * PowerSeries.selfConvTwo w n +
    W.a₄ * PowerSeries.selfConvTwo w (n - 1) + W.a₆ * PowerSeries.selfConvThree w n
noncomputable def formalWCoeff (W : WeierstrassCurve R) : ℕ → R :=
  WellFoundedRelation.wf.fix (formalWStep W)
noncomputable def formalW (W : WeierstrassCurve R) : PowerSeries R :=
  PowerSeries.mk (formalWCoeff W)
noncomputable def formalUCoeff (W : WeierstrassCurve R) : ℕ → R :=
  fun n => formalWCoeff W (n + 3)
noncomputable def formalU (W : WeierstrassCurve R) : PowerSeries R :=
  PowerSeries.mk (formalUCoeff W)
variable (W : WeierstrassCurve R)
private theorem formalWCoeff_eq_step (n : ℕ) :
    formalWCoeff W n = formalWStep W n fun m _ => formalWCoeff W m := by
  unfold formalWCoeff
  rw [WellFoundedRelation.wf.fix_eq]
  rfl
@[simp]
theorem formalWCoeff_zero : formalWCoeff W 0 = 0 := by
  rw [formalWCoeff_eq_step]; rfl
@[simp]
theorem formalWCoeff_one : formalWCoeff W 1 = 0 := by
  rw [formalWCoeff_eq_step]; rfl
@[simp]
theorem formalWCoeff_two : formalWCoeff W 2 = 0 := by
  rw [formalWCoeff_eq_step]; rfl
@[simp]
theorem formalWCoeff_three : formalWCoeff W 3 = 1 := by
  rw [formalWCoeff_eq_step]; rfl
theorem formalWCoeff_eq_zero_of_lt {n : ℕ} (hn : n < 3) : formalWCoeff W n = 0 := by
  interval_cases n
  exacts [formalWCoeff_zero W, formalWCoeff_one W, formalWCoeff_two W]
theorem formalWCoeff_recurrence {n : ℕ} (hn : 3 < n) :
    formalWCoeff W n =
      W.a₁ * formalWCoeff W (n - 1) + W.a₂ * formalWCoeff W (n - 2) +
        W.a₃ * PowerSeries.selfConvTwo (formalWCoeff W) n +
        W.a₄ * PowerSeries.selfConvTwo (formalWCoeff W) (n - 1) +
        W.a₆ * PowerSeries.selfConvThree (formalWCoeff W) n := by
  have h1 : ¬ n < 3 := by omega
  have h2 : ¬ n = 3 := by omega
  have h5 : n - 1 < n := by omega
  have h6 : n - 2 < n := by omega
  rw [formalWCoeff_eq_step]
  unfold formalWStep
  dsimp only
  simp only [h1, h2, h5, h6, ite_true, ite_false, dite_eq_ite]
  rw [PowerSeries.selfConvTwo_truncate _ (formalWCoeff_zero W) n,
    PowerSeries.selfConvTwo_truncate_of_lt _ h5,
    PowerSeries.selfConvThree_truncate _ (formalWCoeff_zero W) n]
@[simp]
theorem formalUCoeff_apply (n : ℕ) : formalUCoeff W n = formalWCoeff W (n + 3) := (rfl)
@[simp]
theorem coeff_formalW (n : ℕ) : PowerSeries.coeff n (formalW W) = formalWCoeff W n :=
  PowerSeries.coeff_mk n _
@[simp]
theorem coeff_formalU (n : ℕ) : PowerSeries.coeff n (formalU W) = formalUCoeff W n :=
  PowerSeries.coeff_mk n _
@[simp]
theorem constantCoeff_formalW : PowerSeries.constantCoeff (formalW W) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalW, formalWCoeff_zero]
@[simp]
theorem constantCoeff_formalU : PowerSeries.constantCoeff (formalU W) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalU]
  exact formalWCoeff_three W
theorem formalW_eq_X_pow_mul_formalU : formalW W = PowerSeries.X ^ 3 * formalU W := by
  ext n
  rw [coeff_formalW, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_formalU, formalUCoeff_apply, Nat.sub_add_cancel h]
  · exact formalWCoeff_eq_zero_of_lt W (by omega)
noncomputable def wEquationRHS {A : Type*} [CommSemiring A] [Algebra R A]
    (W : WeierstrassCurve R) (q v : A) : A :=
  q ^ 3 + algebraMap R A W.a₁ * q * v + algebraMap R A W.a₂ * q ^ 2 * v +
    algebraMap R A W.a₃ * v ^ 2 + algebraMap R A W.a₄ * q * v ^ 2 + algebraMap R A W.a₆ * v ^ 3
theorem wEquationRHS_def {A : Type*} [CommSemiring A] [Algebra R A] (W : WeierstrassCurve R)
    (q v : A) :
    wEquationRHS W q v =
      q ^ 3 + algebraMap R A W.a₁ * q * v + algebraMap R A W.a₂ * q ^ 2 * v +
        algebraMap R A W.a₃ * v ^ 2 + algebraMap R A W.a₄ * q * v ^ 2 +
        algebraMap R A W.a₆ * v ^ 3 :=
  (rfl)
@[simp]
theorem algebraMap_wEquationRHS {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra R A]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] (q v : A) :
    algebraMap A B (wEquationRHS W q v) =
      wEquationRHS W (algebraMap A B q) (algebraMap A B v) := by
  simp only [wEquationRHS_def, map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
section Equation
variable {O : Type*} [CommRing O] {K : Type*} [Field K] [Algebra O K]
theorem wEquation_of_equation (W : WeierstrassCurve O) {x y : K}
    (hxy : (W.baseChange K).toAffine.Equation x y) (hy : y ≠ 0) :
    -y⁻¹ = wEquationRHS W (-(x / y)) (-y⁻¹) := by
  rw [WeierstrassCurve.Affine.equation_iff] at hxy
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at hxy
  rw [wEquationRHS_def]
  field_simp
  linear_combination -hxy
end Equation
theorem wEquationRHS_powerSeries (W : WeierstrassCurve R) (q v : PowerSeries R) :
    wEquationRHS W q v =
      q ^ 3 + PowerSeries.C W.a₁ * q * v + PowerSeries.C W.a₂ * q ^ 2 * v +
        PowerSeries.C W.a₃ * v ^ 2 + PowerSeries.C W.a₄ * q * v ^ 2 +
        PowerSeries.C W.a₆ * v ^ 3 :=
  (rfl)
private theorem coeff_wEquationRHS (w : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (wEquationRHS W PowerSeries.X w) =
      (if n = 3 then 1 else 0) +
        W.a₁ * (if 1 ≤ n then PowerSeries.coeff (n - 1) w else 0) +
        W.a₂ * (if 2 ≤ n then PowerSeries.coeff (n - 2) w else 0) +
        W.a₃ * PowerSeries.selfConvTwo (fun k => PowerSeries.coeff k w) n +
        W.a₄ * (if 1 ≤ n then
            PowerSeries.selfConvTwo (fun k => PowerSeries.coeff k w) (n - 1)
          else 0) +
        W.a₆ * PowerSeries.selfConvThree (fun k => PowerSeries.coeff k w) n := by
  rw [wEquationRHS_powerSeries]
  have hX1 : ∀ (a : R) (f : PowerSeries R),
      PowerSeries.C a * PowerSeries.X * f = PowerSeries.C a * (PowerSeries.X ^ 1 * f) := by
    intro a f
    rw [pow_one, mul_assoc]
  have hX2 : ∀ (a : R) (f : PowerSeries R),
      PowerSeries.C a * PowerSeries.X ^ 2 * f = PowerSeries.C a * (PowerSeries.X ^ 2 * f) :=
    fun a f => mul_assoc _ _ _
  rw [hX1 W.a₁ w, hX2 W.a₂ w, hX1 W.a₄ (w ^ 2)]
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow]
  simp only [PowerSeries.coeff_pow_two_eq_selfConvTwo,
    PowerSeries.coeff_pow_three_eq_selfConvThree]
theorem formalW_wEquation :
    formalW W =
      wEquationRHS W PowerSeries.X (formalW W) := by
  have hlow : ∀ k, k < 3 → formalWCoeff W k = 0 := fun _ hk => formalWCoeff_eq_zero_of_lt W hk
  have hc2 : ∀ m, m < 6 → PowerSeries.selfConvTwo (formalWCoeff W) m = 0 :=
    fun _ hm => PowerSeries.selfConvTwo_eq_zero hlow hm
  have hc3 : ∀ m, m < 9 → PowerSeries.selfConvThree (formalWCoeff W) m = 0 :=
    fun _ hm => PowerSeries.selfConvThree_eq_zero hlow hm
  ext n
  rw [coeff_wEquationRHS]
  simp only [coeff_formalW]
  rcases lt_trichotomy n 3 with h | h | h
  · interval_cases n <;> simp [hc2, hc3]
  · subst h
    simp [hc2, hc3]
  · have h2 : ¬ n = 3 := by omega
    have h3 : 1 ≤ n := by omega
    have h4 : 2 ≤ n := by omega
    rw [formalWCoeff_recurrence W h]
    simp only [h2, h3, h4, ite_true, ite_false]
    ring
private theorem coeff_wEquationRHS_congr {q v v' : PowerSeries R}
    (hq : PowerSeries.constantCoeff q = 0) (hv : PowerSeries.constantCoeff v = 0)
    (hv' : PowerSeries.constantCoeff v' = 0) {n : ℕ}
    (h : ∀ m, m < n → PowerSeries.coeff m v = PowerSeries.coeff m v') :
    PowerSeries.coeff n (wEquationRHS W q v) = PowerSeries.coeff n (wEquationRHS W q v') := by
  have hv0 : (fun k => PowerSeries.coeff k v) 0 = 0 := by
    simpa using hv
  have hv'0 : (fun k => PowerSeries.coeff k v') 0 = 0 := by
    simpa using hv'
  have hsq : ∀ m, m ≤ n → PowerSeries.coeff m (v ^ 2) = PowerSeries.coeff m (v' ^ 2) := by
    intro m hm
    rw [PowerSeries.coeff_pow_two_eq_selfConvTwo, PowerSeries.coeff_pow_two_eq_selfConvTwo]
    exact PowerSeries.selfConvTwo_congr hv0 hv'0 fun k hk => h k (by omega)
  have hcb : PowerSeries.coeff n (v ^ 3) = PowerSeries.coeff n (v' ^ 3) := by
    rw [PowerSeries.coeff_pow_three_eq_selfConvThree,
      PowerSeries.coeff_pow_three_eq_selfConvThree]
    exact PowerSeries.selfConvThree_congr hv0 hv'0 h
  have hq2 : PowerSeries.constantCoeff (q ^ 2) = 0 := by
    rw [map_pow, hq]
    simp
  rw [wEquationRHS_powerSeries, wEquationRHS_powerSeries]
  simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul]
  rw [PowerSeries.coeff_mul_congr hq h, PowerSeries.coeff_mul_congr hq2 h, hsq n le_rfl,
    PowerSeries.coeff_mul_congr hq fun m hm => hsq m hm.le, hcb]
theorem eq_of_wEquation {q v v' : PowerSeries R} (hq : PowerSeries.constantCoeff q = 0)
    (hv : PowerSeries.constantCoeff v = 0) (hv' : PowerSeries.constantCoeff v' = 0)
    (h : v = wEquationRHS W q v) (h' : v' = wEquationRHS W q v') : v = v' := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hL := congrArg (PowerSeries.coeff n) h
    have hR := congrArg (PowerSeries.coeff n) h'
    rw [hL, hR]
    exact coeff_wEquationRHS_congr W hq hv hv' ih
theorem eq_formalW_of_wEquation (w : PowerSeries R)
    (h0 : PowerSeries.constantCoeff w = 0)
    (hw : w = wEquationRHS W PowerSeries.X w) :
    w = formalW W :=
  eq_of_wEquation W (by simp) h0 (by simp) hw (formalW_wEquation W)
private theorem le_order_wEquationRHS_sub {σ S : Type*} [CommRing S] [Algebra R S]
    {q u v : MvPowerSeries σ S}
    (hq : 1 ≤ q.order) (hu : 1 ≤ u.order) (hv : 1 ≤ v.order) {k : ℕ}
    (h : (k : ℕ∞) ≤ (u - v).order) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (wEquationRHS W q u - wEquationRHS W q v).order := by
  have hmono : ∀ {m n : ℕ} {f : MvPowerSeries σ S}, m ≤ n → (n : ℕ∞) ≤ f.order →
      (m : ℕ∞) ≤ f.order := fun hmn hf => (Nat.cast_le.mpr hmn).trans hf
  have hadd : ∀ {m : ℕ} {f g : MvPowerSeries σ S}, (m : ℕ∞) ≤ f.order → (m : ℕ∞) ≤ g.order →
      (m : ℕ∞) ≤ (f + g).order :=
    fun hf hg => (le_min hf hg).trans MvPowerSeries.min_order_le_add
  have hmul : ∀ {m n : ℕ} {f g : MvPowerSeries σ S}, (m : ℕ∞) ≤ f.order → (n : ℕ∞) ≤ g.order →
      ((m + n : ℕ) : ℕ∞) ≤ (f * g).order := by
    intro m n f g hf hg
    push_cast
    exact (add_le_add hf hg).trans MvPowerSeries.le_order_mul
  have hC : ∀ {m : ℕ} (a : R) {f : MvPowerSeries σ S}, (m : ℕ∞) ≤ f.order →
      (m : ℕ∞) ≤ (algebraMap R (MvPowerSeries σ S) a * f).order := by
    intro m a f hf
    rw [MvPowerSeries.algebraMap_apply, ← MvPowerSeries.smul_eq_C_mul]
    exact hf.trans MvPowerSeries.le_order_smul
  have hq2 : ((2 : ℕ) : ℕ∞) ≤ (q * q).order := hmul hq hq
  have hlin : ((k + 1 : ℕ) : ℕ∞) ≤ (q * (u - v)).order := hmono (by omega) (hmul hq h)
  have hsq : ((k + 1 : ℕ) : ℕ∞) ≤ (u ^ 2 - v ^ 2).order := by
    have he : u ^ 2 - v ^ 2 = (u + v) * (u - v) := by ring
    rw [he]
    exact hmono (by omega) (hmul (hadd hu hv) h)
  have hcb : ((k + 1 : ℕ) : ℕ∞) ≤ (u ^ 3 - v ^ 3).order := by
    have he : u ^ 3 - v ^ 3 = (u * u + u * v + v * v) * (u - v) := by ring
    rw [he]
    exact hmono (by omega) (hmul (hadd (hadd (hmul hu hu) (hmul hu hv)) (hmul hv hv)) h)
  have hstep : wEquationRHS W q u - wEquationRHS W q v =
      algebraMap R (MvPowerSeries σ S) W.a₁ * (q * (u - v)) +
        algebraMap R (MvPowerSeries σ S) W.a₂ * (q * q * (u - v)) +
        algebraMap R (MvPowerSeries σ S) W.a₃ * (u ^ 2 - v ^ 2) +
        algebraMap R (MvPowerSeries σ S) W.a₄ * (q * (u ^ 2 - v ^ 2)) +
        algebraMap R (MvPowerSeries σ S) W.a₆ * (u ^ 3 - v ^ 3) := by
    rw [wEquationRHS_def, wEquationRHS_def]
    ring
  rw [hstep]
  refine hadd (hadd (hadd (hadd (hC _ hlin) (hC _ ?_)) (hC _ hsq)) (hC _ ?_)) (hC _ hcb)
  · exact hmono (by omega) (hmul hq2 h)
  · exact hmono (by omega) (hmul hq hsq)
theorem eq_of_wEquation_mvPowerSeries {σ S : Type*} [CommRing S] [Algebra R S]
    {q v v' : MvPowerSeries σ S}
    (hq : MvPowerSeries.constantCoeff q = 0) (hv : MvPowerSeries.constantCoeff v = 0)
    (hv' : MvPowerSeries.constantCoeff v' = 0) (h : v = wEquationRHS W q v)
    (h' : v' = wEquationRHS W q v') : v = v' := by
  rw [← MvPowerSeries.one_le_order_iff_constCoeff_eq_zero] at hq hv hv'
  have key : ∀ k : ℕ, (k : ℕ∞) ≤ (v - v').order := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := le_order_wEquationRHS_sub W hq hv hv' ih
      rwa [← h, ← h'] at this
  have hzero : (v - v').order = ⊤ := ENat.eq_top_iff_forall_ge.mpr key
  rw [MvPowerSeries.order_eq_top_iff] at hzero
  exact sub_eq_zero.mp hzero
section CommRing
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
theorem Projective.equation_neg_one_iff_wEquation (W' : Projective R) {S : Type*} [CommRing S]
    [Algebra R S] (q v : S) :
    (W'.map (algebraMap R S)).Equation ![q, -1, v] ↔ v = wEquationRHS W' q v := by
  rw [Projective.equation_iff, wEquationRHS_def]
  simp only [Matrix.cons_val, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h
theorem equation_formalW_point :
    (W.map (PowerSeries.C : R →+* PowerSeries R)).toProjective.Equation
      ![PowerSeries.X, -1, formalW W] :=
  (W.toProjective.equation_neg_one_iff_wEquation PowerSeries.X (formalW W)).mpr
    (formalW_wEquation W)
theorem subst_wEquationRHS {τ S : Type*} [CommRing S] [Algebra R S] {a : MvPowerSeries τ S}
    (ha : PowerSeries.HasSubst a) (q v : PowerSeries R) :
    PowerSeries.subst a (wEquationRHS W q v) =
      wEquationRHS W (PowerSeries.subst a q) (PowerSeries.subst a v) := by
  rw [wEquationRHS_def, wEquationRHS_def, ← PowerSeries.coe_substAlgHom ha]
  simp only [map_add, map_mul, map_pow, AlgHom.commutes]
theorem subst_formalW_wEquation {τ S : Type*} [CommRing S] [Algebra R S] {a : MvPowerSeries τ S}
    (ha : PowerSeries.HasSubst a) :
    PowerSeries.subst a (formalW W) = wEquationRHS W a (PowerSeries.subst a (formalW W)) := by
  conv_lhs => rw [formalW_wEquation W]
  rw [subst_wEquationRHS W ha, PowerSeries.subst_X ha]
theorem eq_subst_formalW_of_wEquation {q v : PowerSeries R}
    (hq : PowerSeries.constantCoeff q = 0) (hv : PowerSeries.constantCoeff v = 0)
    (h : v = wEquationRHS W q v) : v = PowerSeries.subst q (formalW W) := by
  have ha : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero' hq
  refine eq_of_wEquation W hq hv ?_ h (subst_formalW_wEquation W ha)
  exact PowerSeries.constantCoeff_subst_eq_zero hq (formalW W) (constantCoeff_formalW W)
section BaseChange
variable {S : Type*} [CommRing S] (φ : R →+* S)
@[simp]
theorem map_wEquationRHS (q v : PowerSeries R) :
    wEquationRHS (W.map φ) (PowerSeries.map φ q) (PowerSeries.map φ v) =
      PowerSeries.map φ (wEquationRHS W q v) := by
  simp only [wEquationRHS_powerSeries, map_add, map_mul, map_pow, PowerSeries.map_C,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
@[simp]
theorem map_formalW : formalW (W.map φ) = PowerSeries.map φ (formalW W) := by
  refine (eq_formalW_of_wEquation (W.map φ) _ ?_ ?_).symm
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_formalW, map_zero]
  · conv_lhs => rw [formalW_wEquation W]
    rw [← map_wEquationRHS W φ, PowerSeries.map_X]
end BaseChange
end CommRing
end WeierstrassCurve
end
end

-- TauCeti.RingTheory.MvPowerSeries.Equiv
section
section
namespace PowerSeries
variable {σ R : Type*} [CommSemiring R] [DecidableEq σ]
@[simp]
theorem coeff_toMvPowerSeries (i : σ) (w : PowerSeries R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (w.toMvPowerSeries i) =
      if d = Finsupp.single i (d i) then coeff (d i) w else 0 := by
  rw [toMvPowerSeries_apply]
  split_ifs with h
  · have hd : d = Finsupp.embDomain (⟨fun _ => i, fun _ _ _ => rfl⟩ : Unit ↪ σ)
        (Finsupp.single () (d i)) := by
      rw [Finsupp.embDomain_single]
      exact h
    have h1 := MvPowerSeries.coeff_embDomain_rename
      (⟨fun _ => i, fun _ _ _ => rfl⟩ : Unit ↪ σ) w (Finsupp.single () (d i))
    rw [← hd] at h1
    exact h1
  · refine MvPowerSeries.coeff_rename_eq_zero _ _ fun ⟨y, hy⟩ => h ?_
    rw [← hy, Finsupp.unique_single y, Finsupp.mapDomain_single]
    simp
omit [DecidableEq σ] in
@[simp]
theorem map_toMvPowerSeries {S : Type*} [CommSemiring S] (φ : R →+* S) (i : σ) (w : PowerSeries R) :
    MvPowerSeries.map φ (w.toMvPowerSeries i) = (PowerSeries.map φ w).toMvPowerSeries i := by
  simp only [toMvPowerSeries_apply, PowerSeries.map, ← MvPowerSeries.rename_map]
end PowerSeries
namespace MvPowerSeries
open Finset
section Semiring
variable (R σ τ : Type*) [Semiring R]
private noncomputable def sumEquiv :
    MvPowerSeries (σ ⊕ τ) R ≃ MvPowerSeries σ (MvPowerSeries τ R) :=
  (Equiv.arrowCongr Finsupp.sumFinsuppEquivProdFinsupp (Equiv.refl R)).trans
    (Equiv.curry (σ →₀ ℕ) (τ →₀ ℕ) R)
variable {R σ τ}
private theorem coeff_coeff_sumEquiv (f : MvPowerSeries (σ ⊕ τ) R) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : coeff b (coeff a (sumEquiv R σ τ f)) = coeff (a.sumElim b) f := (rfl)
private theorem sumEquiv_mul (f g : MvPowerSeries (σ ⊕ τ) R) :
    sumEquiv R σ τ (f * g) = sumEquiv R σ τ f * sumEquiv R σ τ g := by
  classical
  ext a b
  simp only [coeff_coeff_sumEquiv, coeff_mul, map_sum]
  rw [← Finsupp.image_sumElim_product_antidiagonal, sum_image, sum_product]
  rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ - ⟨⟨a₁', a₂'⟩, b₁', b₂'⟩ - h
  simp only [Prod.mk.injEq, Finsupp.ext_iff, Sum.forall, Finsupp.sumElim_inl,
    Finsupp.sumElim_inr] at h ⊢
  tauto
end Semiring
variable {R σ τ : Type*} [CommSemiring R]
variable (R σ τ) in
noncomputable def sumAlgEquiv :
    MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries σ (MvPowerSeries τ R) where
  toEquiv := sumEquiv R σ τ
  map_mul' := sumEquiv_mul
  map_add' f g := by
    ext a b
    simp [coeff_coeff_sumEquiv]
  commutes' r := by
    classical
    ext a b
    have h : a.sumElim b = 0 ↔ a = 0 ∧ b = 0 := by
      simp [Finsupp.ext_iff, Sum.forall]
    simp only [Equiv.toFun_as_coe, algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [coeff_coeff_sumEquiv]
    simp only [coeff_C, h]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, coeff_C]
@[simp]
theorem coeff_coeff_sumAlgEquiv (f : MvPowerSeries (σ ⊕ τ) R) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    coeff b (coeff a (sumAlgEquiv R σ τ f)) = coeff (a.sumElim b) f := (rfl)
@[simp]
theorem coeff_sumAlgEquiv_symm (g : MvPowerSeries σ (MvPowerSeries τ R)) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm g) = coeff b (coeff a g) := by
  rw [← coeff_coeff_sumAlgEquiv, AlgEquiv.apply_symm_apply]
@[simp]
theorem sumAlgEquiv_X_inl (i : σ) : sumAlgEquiv R σ τ (X (.inl i)) = X i := by
  classical
  ext a b
  rw [coeff_coeff_sumAlgEquiv, coeff_X, coeff_X, ← Finsupp.sumElim_single_zero]
  split_ifs <;> simp_all [coeff_one, Finsupp.ext_iff, Sum.forall, Finsupp.single_apply]
@[simp]
theorem sumAlgEquiv_X_inr (j : τ) : sumAlgEquiv R σ τ (X (.inr j)) = C (X j) := by
  classical
  ext a b
  rw [coeff_coeff_sumAlgEquiv, coeff_X, coeff_C, ← Finsupp.sumElim_zero_single]
  split_ifs <;> simp_all [coeff_X, Finsupp.ext_iff, Sum.forall, Finsupp.single_apply]
@[simp]
theorem sumAlgEquiv_symm_X (i : σ) : (sumAlgEquiv R σ τ).symm (X i) = X (.inl i) := by
  rw [AlgEquiv.symm_apply_eq, sumAlgEquiv_X_inl]
@[simp]
theorem sumAlgEquiv_symm_C_X (j : τ) : (sumAlgEquiv R σ τ).symm (C (X j)) = X (.inr j) := by
  rw [AlgEquiv.symm_apply_eq, sumAlgEquiv_X_inr]
end MvPowerSeries
end
end

-- TauCeti.RingTheory.MvPowerSeries.Inverse
section
section
variable {σ τ R S : Type*} [Ring R] [Ring S]
namespace MvPowerSeries
theorem map_invOfUnit {F : Type*} [FunLike F (MvPowerSeries σ R) (MvPowerSeries τ S)]
    [MonoidHomClass F (MvPowerSeries σ R) (MvPowerSeries τ S)] (φ : F) {D : MvPowerSeries σ R}
    {u : Rˣ} {v : Sˣ} (hD : constantCoeff D = u) (hD' : constantCoeff (φ D) = v) :
    φ (invOfUnit D u) = invOfUnit (φ D) v :=
  left_inv_eq_right_inv
    (map_mul_eq_one φ (invOfUnit_mul D u hD))
    (mul_invOfUnit (φ D) v hD')
@[simp]
theorem map_inv_aux (f : R →+* S) (a : R) (φ : MvPowerSeries σ R) :
    map f (inv.aux a φ) = inv.aux (f a) (map f φ) := by
  classical
  ext n
  induction n using WellFoundedLT.induction with | ind n ih =>
  rw [coeff_map, coeff_inv_aux, coeff_inv_aux]
  split_ifs with hn
  · rfl
  · rw [map_mul, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hlt
    · rw [map_mul, ← coeff_map, ← coeff_map, ih x.2 hlt]
    · exact f.map_zero
theorem val_inv_eq_invOfUnit (u : (MvPowerSeries σ R)ˣ) :
    (↑u⁻¹ : MvPowerSeries σ R) =
      invOfUnit (u : MvPowerSeries σ R)
        (Units.map (constantCoeff (σ := σ) (R := R)).toMonoidHom u) :=
  Units.inv_eq_of_mul_eq_one_right (mul_invOfUnit (u : MvPowerSeries σ R) _ rfl)
@[simp]
theorem map_invOfUnit_ringHom (f : R →+* S) (φ : MvPowerSeries σ R) (u : Rˣ) :
    map f (invOfUnit φ u) = invOfUnit (map f φ) (Units.map f u) :=
  map_inv_aux f (↑u⁻¹) φ
@[simp]
protected theorem map_inv {k l : Type*} [Field k] [Field l] (f : k →+* l) (φ : MvPowerSeries σ k) :
    map f φ⁻¹ = (map f φ)⁻¹ := by
  change map f (inv.aux (constantCoeff φ)⁻¹ φ) =
    inv.aux (constantCoeff (map f φ))⁻¹ (map f φ)
  rw [map_inv_aux, constantCoeff_map, map_inv₀]
theorem coeff_single_eq_one_of_one_sub_X_mul_eq_one {g : MvPowerSeries σ R} {i : σ}
    (hg : (1 - X i) * g = 1) (n : ℕ) : coeff (Finsupp.single i n) g = 1 := by
  classical
  have hg' : g = 1 + X i * g := by
    rwa [sub_mul, one_mul, sub_eq_iff_eq_add] at hg
  induction n with
  | zero => rw [hg']; simp
  | succ n ih =>
    have hX : coeff (Finsupp.single i (n + 1)) (X i * g) = coeff (Finsupp.single i n) g := by
      rw [X_def, show Finsupp.single i (n + 1) = Finsupp.single i 1 + Finsupp.single i n by
          rw [← Finsupp.single_add, add_comm],
        coeff_add_monomial_mul, one_mul]
    conv_lhs => rw [hg']
    rw [map_add, hX, ih]
    simp [coeff_one]
end MvPowerSeries
namespace PowerSeries
theorem map_invOfUnit {F : Type*} [FunLike F (PowerSeries R) (PowerSeries S)]
    [MonoidHomClass F (PowerSeries R) (PowerSeries S)] (φ : F) {D : PowerSeries R}
    {u : Rˣ} {v : Sˣ} (hD : constantCoeff D = u) (hD' : constantCoeff (φ D) = v) :
    φ (invOfUnit D u) = invOfUnit (φ D) v :=
  MvPowerSeries.map_invOfUnit φ hD hD'
theorem val_inv_eq_invOfUnit (u : R⟦X⟧ˣ) :
    (↑u⁻¹ : R⟦X⟧) = invOfUnit (u : R⟦X⟧) (Units.map (constantCoeff (R := R)).toMonoidHom u) :=
  MvPowerSeries.val_inv_eq_invOfUnit u
@[simp]
theorem map_inv_aux (f : R →+* S) (a : R) (φ : R⟦X⟧) :
    map f (PowerSeries.inv.aux a φ) = PowerSeries.inv.aux (f a) (map f φ) :=
  MvPowerSeries.map_inv_aux f a φ
@[simp]
theorem map_invOfUnit_ringHom (f : R →+* S) (φ : R⟦X⟧) (u : Rˣ) :
    map f (invOfUnit φ u) = invOfUnit (map f φ) (Units.map f u) :=
  MvPowerSeries.map_invOfUnit_ringHom f φ u
@[simp]
protected theorem map_inv {k l : Type*} [Field k] [Field l] (f : k →+* l) (φ : k⟦X⟧) :
    map f φ⁻¹ = (map f φ)⁻¹ :=
  MvPowerSeries.map_inv f φ
end PowerSeries
end
end

-- TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors
section
section
namespace MvPowerSeries
open Finsupp nonZeroDivisors
variable {σ R : Type*}
instance [Ring R] [IsDomain R] : IsDomain (MvPowerSeries σ R) :=
  NoZeroDivisors.to_isDomain _
variable [CommRing R]
theorem X_sub_X_mem_nonZeroDivisors {i j : σ} (hij : i ≠ j) :
    X i - X j ∈ (MvPowerSeries σ R)⁰ := by
  classical
  have main : ∀ f : MvPowerSeries σ R, f * (X i - X j) = 0 → f = 0 := by
    intro f hf
    suffices H : ∀ n (d : σ →₀ ℕ), d j = n → coeff d f = 0 by
      ext d
      simpa using H (d j) d rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd
      have hji : single j 1 ≤ d + single i 1 ↔ d j ≠ 0 := by
        simp [Finsupp.single_le_iff, Finsupp.single_eq_of_ne (Ne.symm hij), Nat.one_le_iff_ne_zero]
      have key := congr(coeff (d + single i 1) $hf)
      rw [mul_sub, map_sub, X, X, coeff_mul_monomial, coeff_mul_monomial, map_zero] at key
      simp only [le_add_self, ite_true, add_tsub_cancel_right, mul_one] at key
      rcases Nat.eq_zero_or_pos n with hn | hn
      · have hcond : ¬ single j 1 ≤ d + single i 1 := by simp [hji, hd, hn]
        simpa [hcond] using key
      · have hcond : single j 1 ≤ d + single i 1 := hji.mpr (by omega)
        simp only [hcond, ite_true, sub_eq_zero] at key
        refine key.trans (ih (n - 1) (by omega) _ ?_)
        simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hij), hd]
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx ↦ main x (by rwa [mul_comm]), main⟩
end MvPowerSeries
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Chord
section
section
namespace WeierstrassCurve
open MvPowerSeries
section CommSemiring
variable {R : Type*} [CommSemiring R] (W : WeierstrassCurve R)
noncomputable def formalSlope : MvPowerSeries (Unit ⊕ Unit) R :=
  fun d => PowerSeries.coeff (d (Sum.inl ()) + d (Sum.inr ()) + 1) (formalW W)
@[simp]
theorem coeff_formalSlope (d : Unit ⊕ Unit →₀ ℕ) :
    coeff d (formalSlope W) =
      PowerSeries.coeff (d (Sum.inl ()) + d (Sum.inr ()) + 1) (formalW W) :=
  (rfl)
@[simp]
theorem constantCoeff_formalSlope : constantCoeff (formalSlope W) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalSlope]
  simp
theorem rename_swap_formalSlope : rename Sum.swap (formalSlope W) = formalSlope W := by
  ext d
  obtain ⟨d, rfl⟩ := (Finsupp.equivCongrLeft (Equiv.sumComm Unit Unit)).surjective d
  rw [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain,
    ← Equiv.coe_toEmbedding, ← Finsupp.embDomain_eq_mapDomain]
  calc
    _ = coeff d (formalSlope W) := by
      simpa only [Equiv.coe_toEmbedding, Equiv.sumComm_apply] using
        coeff_embDomain_rename (Equiv.sumComm Unit Unit).toEmbedding (formalSlope W) d
    _ = _ := by
      rw [coeff_formalSlope, coeff_formalSlope, Finsupp.embDomain_eq_mapDomain,
        Equiv.coe_toEmbedding, Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply]
      simp [add_comm]
theorem formalSlope_mul_X_add :
    formalSlope W * X (Sum.inr ()) + (formalW W).toMvPowerSeries (Sum.inl ()) =
      formalSlope W * X (Sum.inl ()) + (formalW W).toMvPowerSeries (Sum.inr ()) := by
  ext d
  simp only [map_add, X_def, coeff_mul_monomial, PowerSeries.coeff_toMvPowerSeries,
    mul_one, Finsupp.single_le_iff, coeff_formalSlope]
  simp only [Finsupp.ext_iff, Sum.forall, Unique.forall_iff,
    Finsupp.tsub_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, and_true, true_and]
  split_ifs <;> simp_all
  congr 1
  omega
@[simp]
theorem constantCoeff_formalThirdRootDenom :
    constantCoeff (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) = 1 := by
  simp
end CommSemiring
section CommRing
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
noncomputable def formalIntercept : MvPowerSeries (Unit ⊕ Unit) R :=
  (formalW W).toMvPowerSeries (Sum.inl ()) - formalSlope W * X (Sum.inl ())
theorem formalIntercept_def :
    formalIntercept W =
      (formalW W).toMvPowerSeries (Sum.inl ()) - formalSlope W * X (Sum.inl ()) :=
  (rfl)
theorem formalIntercept_eq_inr :
    formalIntercept W =
      (formalW W).toMvPowerSeries (Sum.inr ()) - formalSlope W * X (Sum.inr ()) := by
  have h := formalSlope_mul_X_add W
  rw [formalIntercept_def]
  linear_combination h
@[simp]
theorem constantCoeff_formalIntercept : constantCoeff (formalIntercept W) = 0 := by
  have hW : constantCoeff (formalW W) = 0 := constantCoeff_formalW W
  rw [formalIntercept_def]
  simp [PowerSeries.toMvPowerSeries_apply, constantCoeff_rename, hW]
theorem rename_swap_formalIntercept :
    rename Sum.swap (formalIntercept W) = formalIntercept W := by
  rw [formalIntercept_def, map_sub, map_mul, rename_swap_formalSlope,
    MvPowerSeries.rename_toMvPowerSeries, rename_X]
  exact (formalIntercept_eq_inr W).symm
noncomputable def formalThirdRoot : MvPowerSeries (Unit ⊕ Unit) R :=
  -X (Sum.inl ()) - X (Sum.inr ()) -
    (C W.a₁ * formalSlope W + C W.a₂ * formalIntercept W + C W.a₃ * formalSlope W ^ 2 +
        2 * C W.a₄ * formalSlope W * formalIntercept W +
        3 * C W.a₆ * formalSlope W ^ 2 * formalIntercept W) *
      invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
        C W.a₆ * formalSlope W ^ 3) 1
theorem formalThirdRoot_def :
    formalThirdRoot W =
      -X (Sum.inl ()) - X (Sum.inr ()) -
        (C W.a₁ * formalSlope W + C W.a₂ * formalIntercept W + C W.a₃ * formalSlope W ^ 2 +
            2 * C W.a₄ * formalSlope W * formalIntercept W +
            3 * C W.a₆ * formalSlope W ^ 2 * formalIntercept W) *
          invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
            C W.a₆ * formalSlope W ^ 3) 1 :=
  (rfl)
@[simp]
theorem constantCoeff_formalThirdRoot : constantCoeff (formalThirdRoot W) = 0 := by
  rw [formalThirdRoot_def]
  simp
theorem rename_swap_formalThirdRoot :
    rename Sum.swap (formalThirdRoot W) = formalThirdRoot W := by
  have hD := constantCoeff_formalThirdRootDenom W
  have hD' : constantCoeff (rename Sum.swap (1 + C W.a₂ * formalSlope W +
      C W.a₄ * formalSlope W ^ 2 + C W.a₆ * formalSlope W ^ 3)) = 1 := by
    rw [constantCoeff_rename]; exact hD
  rw [formalThirdRoot_def]
  simp only [map_sub, map_neg, map_add, map_mul, map_pow, map_one, map_ofNat, rename_X,
    rename_C, rename_swap_formalSlope, rename_swap_formalIntercept,
    MvPowerSeries.map_invOfUnit (u := 1) (v := 1) (rename Sum.swap) hD hD']
  simp only [show Sum.swap (Sum.inl () : Unit ⊕ Unit) = Sum.inr () from rfl,
    show Sum.swap (Sum.inr () : Unit ⊕ Unit) = Sum.inl () from rfl]
  ring
theorem hasSubst_formalThirdRoot :
    HasSubst (fun _ : Unit ↦ formalThirdRoot W) :=
  hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_formalThirdRoot W
private theorem line_at_thirdRoot :
    formalSlope W * formalThirdRoot W + formalIntercept W =
      wEquationRHS W (formalThirdRoot W)
        (formalSlope W * formalThirdRoot W + formalIntercept W) := by
  have hline : ∀ i : Unit ⊕ Unit,
      (formalW W).toMvPowerSeries i =
        wEquationRHS W (X i) ((formalW W).toMvPowerSeries i) := by
    intro i
    rw [PowerSeries.toMvPowerSeries_eq_subst]
    exact subst_formalW_wEquation W (PowerSeries.HasSubst.X i)
  have hchord : ∀ i : Unit ⊕ Unit,
      formalSlope W * X i + formalIntercept W = (formalW W).toMvPowerSeries i := by
    rintro (⟨⟩ | ⟨⟩)
    · rw [formalIntercept_def]; ring
    · rw [formalIntercept_eq_inr]; ring
  have hC : ∀ i : Unit ⊕ Unit, formalSlope W * X i + formalIntercept W =
      wEquationRHS W (X i) (formalSlope W * X i + formalIntercept W) := fun i =>
    (hchord i).trans ((hline i).trans (by rw [hchord i]))
  have hC1 := hC (Sum.inl ())
  have hC2 := hC (Sum.inr ())
  have hAd : (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) *
      invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
        C W.a₆ * formalSlope W ^ 3) 1 = 1 :=
    mul_invOfUnit _ 1 (by simp)
  simp only [wEquationRHS_def, ← c_eq_algebraMap] at hC1 hC2 ⊢
  rw [formalThirdRoot_def]
  set Λ := formalSlope W
  set N := formalIntercept W
  set t₁ := (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) R) with ht₁
  set t₂ := (X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) R) with ht₂
  set d := invOfUnit (1 + C W.a₂ * Λ + C W.a₄ * Λ ^ 2 + C W.a₆ * Λ ^ 3) 1
  have hsub : (t₁ - t₂) * (-(1 + C W.a₂ * Λ + C W.a₄ * Λ ^ 2 + C W.a₆ * Λ ^ 3) *
      (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) -
      (C W.a₁ * Λ + C W.a₂ * N + C W.a₃ * Λ ^ 2 + 2 * C W.a₄ * Λ * N +
        3 * C W.a₆ * Λ ^ 2 * N) * (t₁ + t₂) +
      (Λ - (C W.a₁ * N + 2 * C W.a₃ * Λ * N + C W.a₄ * N ^ 2 +
        3 * C W.a₆ * Λ * N ^ 2))) = 0 := by
    linear_combination hC1 - hC2
  have hreg : ∀ x : MvPowerSeries (Unit ⊕ Unit) R, (t₁ - t₂) * x = 0 → x = 0 := by
    rw [ht₁, ht₂]
    exact (X_sub_X_mem_nonZeroDivisors (by simp)).1
  have hE1 := hreg _ hsub
  clear_value Λ N t₁ t₂ d
  set B := C W.a₁ * Λ + C W.a₂ * N + C W.a₃ * Λ ^ 2 + 2 * C W.a₄ * Λ * N +
    3 * C W.a₆ * Λ ^ 2 * N with hB
  set T := -t₁ - t₂ - B * d with hT
  clear_value B T
  linear_combination hC1 + (T - t₁) * hE1 + ((T - t₁) * (T - t₂) * B) * hAd -
    ((T - t₁) * (T - t₂) * (1 + C W.a₂ * Λ + C W.a₄ * Λ ^ 2 + C W.a₆ * Λ ^ 3)) * hT +
    (T ^ 2 - t₁ ^ 2) * hB
@[simp]
theorem subst_formalThirdRoot_formalW :
    subst (fun _ : Unit ↦ formalThirdRoot W) (formalW W) =
      formalSlope W * formalThirdRoot W + formalIntercept W := by
  refine eq_of_wEquation_mvPowerSeries W (constantCoeff_formalThirdRoot W) ?_ ?_ ?_
    (line_at_thirdRoot W)
  · exact constantCoeff_subst_eq_zero (hasSubst_formalThirdRoot W)
      (fun _ ↦ constantCoeff_formalThirdRoot W) (constantCoeff_formalW W)
  · simp
  · exact subst_formalW_wEquation W (PowerSeries.HasSubst.of_constantCoeff_zero
      (constantCoeff_formalThirdRoot W))
section BaseChange
variable {S : Type*} [CommRing S] (φ : R →+* S)
@[simp]
theorem map_formalSlope :
    formalSlope (W.map φ) = MvPowerSeries.map φ (formalSlope W) := by
  ext d
  rw [MvPowerSeries.coeff_map, coeff_formalSlope, coeff_formalSlope, map_formalW W φ,
    PowerSeries.coeff_map]
@[simp]
theorem map_formalIntercept :
    formalIntercept (W.map φ) = MvPowerSeries.map φ (formalIntercept W) := by
  rw [formalIntercept_def, formalIntercept_def, map_sub, map_mul, MvPowerSeries.map_X,
    map_formalSlope W φ, map_formalW W φ, PowerSeries.map_toMvPowerSeries]
@[simp]
theorem map_formalThirdRoot :
    formalThirdRoot (W.map φ) = MvPowerSeries.map φ (formalThirdRoot W) := by
  have hinv := MvPowerSeries.map_invOfUnit (σ := Unit ⊕ Unit) (τ := Unit ⊕ Unit)
    (MvPowerSeries.map φ)
    (D := 1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 + C W.a₆ * formalSlope W ^ 3)
    (u := 1) (v := 1) (constantCoeff_formalThirdRootDenom W)
    (by rw [MvPowerSeries.constantCoeff_map, constantCoeff_formalThirdRootDenom]; simp)
  rw [formalThirdRoot_def, formalThirdRoot_def]
  simp only [map_sub, map_neg, map_add, map_one, map_mul, map_pow, map_ofNat,
    MvPowerSeries.map_X, MvPowerSeries.map_C, map_formalSlope W φ, map_formalIntercept W φ,
    hinv, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
end BaseChange
end CommRing
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Inverse
section
section
namespace WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
noncomputable def formalInverseDenom : PowerSeries R :=
  1 - PowerSeries.C W.a₁ * PowerSeries.X - PowerSeries.C W.a₃ * formalW W
theorem formalInverseDenom_def :
    formalInverseDenom W =
      1 - PowerSeries.C W.a₁ * PowerSeries.X - PowerSeries.C W.a₃ * formalW W :=
  (rfl)
@[simp]
theorem constantCoeff_formalInverseDenom :
    PowerSeries.constantCoeff (formalInverseDenom W) = 1 := by
  rw [formalInverseDenom_def]
  simp
theorem mul_invOfUnit_formalInverseDenom :
    formalInverseDenom W * PowerSeries.invOfUnit (formalInverseDenom W) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by simp)
theorem isUnit_formalInverseDenom : IsUnit (formalInverseDenom W) :=
  IsUnit.of_mul_eq_one _ (mul_invOfUnit_formalInverseDenom W)
noncomputable def formalInverse : PowerSeries R :=
  -(PowerSeries.X * PowerSeries.invOfUnit (formalInverseDenom W) 1)
theorem formalInverse_def :
    formalInverse W = -(PowerSeries.X * PowerSeries.invOfUnit (formalInverseDenom W) 1) :=
  (rfl)
@[simp]
theorem constantCoeff_formalInverse : PowerSeries.constantCoeff (formalInverse W) = 0 := by
  rw [formalInverse_def]
  simp
theorem hasSubst_formalInverse : PowerSeries.HasSubst (formalInverse W) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_formalInverse W)
theorem subst_formalInverse_formalW :
    PowerSeries.subst (formalInverse W) (formalW W) =
      -(formalW W * PowerSeries.invOfUnit (formalInverseDenom W) 1) := by
  have hu := mul_invOfUnit_formalInverseDenom W
  have hw := formalW_wEquation W
  refine (eq_subst_formalW_of_wEquation W (constantCoeff_formalInverse W) ?_ ?_).symm
  · simp
  · refine ((isUnit_formalInverseDenom W).pow 3).mul_left_cancel ?_
    rw [wEquationRHS_powerSeries, formalInverse_def, formalInverseDenom_def] at *
    grind
theorem subst_formalInverse_formalInverseDenom :
    PowerSeries.subst (formalInverse W) (formalInverseDenom W) =
      PowerSeries.invOfUnit (formalInverseDenom W) 1 := by
  have hu := mul_invOfUnit_formalInverseDenom W
  refine (isUnit_formalInverseDenom W).mul_left_cancel ?_
  rw [mul_invOfUnit_formalInverseDenom W, formalInverseDenom_def,
    ← PowerSeries.coe_substAlgHom (hasSubst_formalInverse W)]
  simp only [map_sub, map_mul, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.substAlgHom_X, PowerSeries.subst_C, ← PowerSeries.C_apply,
    subst_formalInverse_formalW W]
  rw [formalInverse_def, formalInverseDenom_def] at *
  grind
theorem subst_formalInverse_self :
    PowerSeries.subst (formalInverse W) (formalInverse W) = PowerSeries.X := by
  have hu := mul_invOfUnit_formalInverseDenom W
  have hinv := PowerSeries.map_invOfUnit
    (PowerSeries.substAlgHom (hasSubst_formalInverse W)) (D := formalInverseDenom W)
    (u := 1) (v := 1) (constantCoeff_formalInverseDenom W)
    (by rw [PowerSeries.coe_substAlgHom, subst_formalInverse_formalInverseDenom W]
        exact PowerSeries.constantCoeff_invOfUnit _ _)
  rw [PowerSeries.coe_substAlgHom] at hinv
  have hdouble : PowerSeries.invOfUnit (PowerSeries.invOfUnit (formalInverseDenom W) 1) 1 =
      formalInverseDenom W := by
    exact (left_inv_eq_right_inv hu
      (PowerSeries.mul_invOfUnit _ 1 (by simp))).symm
  have hexp : PowerSeries.subst (formalInverse W) (formalInverse W) =
      -(formalInverse W * PowerSeries.subst (formalInverse W)
        (PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
    have h : PowerSeries.subst (formalInverse W) (formalInverse W) =
        PowerSeries.subst (formalInverse W)
          (-(PowerSeries.X * PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
      rw [← formalInverse_def]
    rw [h, ← PowerSeries.coe_substAlgHom (hasSubst_formalInverse W), map_neg, map_mul,
      PowerSeries.substAlgHom_X (hasSubst_formalInverse W)]
  rw [hexp, hinv, subst_formalInverse_formalInverseDenom W, hdouble, formalInverse_def]
  linear_combination (PowerSeries.X : PowerSeries R) * hu
section BaseChange
variable {S : Type*} [CommRing S] (φ : R →+* S)
@[simp]
theorem map_formalInverseDenom :
    formalInverseDenom (W.map φ) = PowerSeries.map φ (formalInverseDenom W) := by
  simp only [formalInverseDenom_def, map_sub, map_one, map_mul, PowerSeries.map_C,
    PowerSeries.map_X, map_formalW W φ, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
@[simp]
theorem map_formalInverse :
    formalInverse (W.map φ) = PowerSeries.map φ (formalInverse W) := by
  have hinv := PowerSeries.map_invOfUnit (PowerSeries.map φ) (D := formalInverseDenom W)
    (u := 1) (v := 1) (constantCoeff_formalInverseDenom W)
    (by rw [show (PowerSeries.map φ (formalInverseDenom W) : PowerSeries S) =
          formalInverseDenom (W.map φ) from (map_formalInverseDenom W φ).symm]
        exact constantCoeff_formalInverseDenom (W.map φ))
  rw [formalInverse_def, formalInverse_def, map_neg, map_mul, PowerSeries.map_X, hinv,
    map_formalInverseDenom W φ]
end BaseChange
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Series
section
section
namespace WeierstrassCurve
open MvPowerSeries
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
noncomputable def formalAdd : MvPowerSeries (Unit ⊕ Unit) R :=
  subst (fun _ : Unit ↦ formalThirdRoot W) (formalInverse W)
theorem formalAdd_def :
    formalAdd W = subst (fun _ : Unit ↦ formalThirdRoot W) (formalInverse W) :=
  (rfl)
@[simp]
theorem constantCoeff_formalAdd : constantCoeff (formalAdd W) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_formalThirdRoot W)
    (fun _ ↦ constantCoeff_formalThirdRoot W) (constantCoeff_formalInverse W)
@[simp]
theorem rename_swap_formalAdd : rename Sum.swap (formalAdd W) = formalAdd W := by
  rw [formalAdd_def, rename_eq_subst,
    subst_comp_subst_apply (hasSubst_formalThirdRoot W) (HasSubst.X_comp _)]
  congr 1
  funext u
  rw [← rename_eq_subst, rename_swap_formalThirdRoot W]
section BaseChange
variable {S : Type*} [CommRing S] (φ : R →+* S)
@[simp]
theorem map_formalAdd :
    formalAdd (W.map φ) = MvPowerSeries.map φ (formalAdd W) := by
  rw [formalAdd_def, formalAdd_def, MvPowerSeries.map_subst (hasSubst_formalThirdRoot W)]
  congr 1
  · funext _
    exact map_formalThirdRoot W φ
  · exact map_formalInverse W φ
end BaseChange
end WeierstrassCurve
end
end

-- TauCeti.Data.Fin.Sum
section
section
namespace Function.Embedding
theorem exists_equiv_sum_fin {α β : Type*} [Finite β] (s : α ↪ β) :
    ∃ (l : ℕ) (e : α ⊕ Fin l ≃ β), ∀ a, e (Sum.inl a) = s a := by
  classical
  obtain ⟨l, ⟨f⟩⟩ := Finite.exists_equiv_fin {b : β // b ∉ Set.range s}
  exact ⟨l, (Equiv.sumCongr (Equiv.ofInjective s s.injective) f.symm).trans
    (Equiv.sumCompl (· ∈ Set.range s)), fun a ↦ by simp⟩
end Function.Embedding
namespace TauCeti
def unitSumUnitEquivFinTwo : (Unit ⊕ Unit) ≃ Fin 2 :=
  (Equiv.sumCongr finOneEquiv.symm finOneEquiv.symm).trans finSumFinEquiv
@[simp]
theorem unitSumUnitEquivFinTwo_inl : unitSumUnitEquivFinTwo (Sum.inl ()) = 0 := by decide
@[simp]
theorem unitSumUnitEquivFinTwo_inr : unitSumUnitEquivFinTwo (Sum.inr ()) = 1 := by decide
@[simp]
theorem unitSumUnitEquivFinTwo_symm_zero :
    unitSumUnitEquivFinTwo.symm 0 = Sum.inl () := by decide
@[simp]
theorem unitSumUnitEquivFinTwo_symm_one :
    unitSumUnitEquivFinTwo.symm 1 = Sum.inr () := by decide
def unitSumUnitSumUnitEquivFinThree : (Unit ⊕ Unit ⊕ Unit) ≃ Fin 3 :=
  (Equiv.sumCongr finOneEquiv.symm unitSumUnitEquivFinTwo).trans finSumFinEquiv
@[simp]
theorem unitSumUnitSumUnitEquivFinThree_inl :
    unitSumUnitSumUnitEquivFinThree (Sum.inl ()) = 0 := by decide
@[simp]
theorem unitSumUnitSumUnitEquivFinThree_inr_inl :
    unitSumUnitSumUnitEquivFinThree (Sum.inr (Sum.inl ())) = 1 := by decide
@[simp]
theorem unitSumUnitSumUnitEquivFinThree_inr_inr :
    unitSumUnitSumUnitEquivFinThree (Sum.inr (Sum.inr ())) = 2 := by decide
@[simp]
theorem unitSumUnitSumUnitEquivFinThree_symm_zero :
    unitSumUnitSumUnitEquivFinThree.symm 0 = Sum.inl () := by decide
@[simp]
theorem unitSumUnitSumUnitEquivFinThree_symm_one :
    unitSumUnitSumUnitEquivFinThree.symm 1 = Sum.inr (Sum.inl ()) := by decide
@[simp]
theorem unitSumUnitSumUnitEquivFinThree_symm_two :
    unitSumUnitSumUnitEquivFinThree.symm 2 = Sum.inr (Sum.inr ()) := by decide
end TauCeti
end
end

-- TauCeti.Algebra.Field.Fin.Tuple
section
section
namespace Fin
theorem insertNth_one_div_eq_inv_smul {k : Type*} [Semifield k] {n : ℕ} (i : Fin (n + 1))
    (b : Fin (n + 1) → k) (hi : b i ≠ 0) :
    i.insertNth 1 (fun j ↦ b (i.succAbove j) / b i) = (b i)⁻¹ • b := by
  ext l
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) l <;> simp [hi, div_eq_mul_inv, mul_comm]
end Fin
end
end
