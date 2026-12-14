import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Filtration
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Order.Bounds.OrderIso
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sigma
import Mathlib.RingTheory.Artinian.Module
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Polynomial.DegreeLT
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T18

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Authors include Chris Birkbeck, The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
section
open IntermediateField IntermediateField.algebraAdjoinAdjoin
section
open IsDedekindDomain
namespace TauCeti
namespace Place
universe u u' v v'
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']
variable [FiniteDimensional F F'] [Algebra.IsIntegral k k']
variable (k F)
noncomputable local instance (priority := 10) instAlgebraintegersextensionAt658L11 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    Algebra P0.integers E0 :=
  TauCeti.Place.algebraIntegersExtension E0 P0
noncomputable local instance (priority := 10) instIsscalartowerintegersextensionAt658L11 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    IsScalarTower P0.integers F0 E0 :=
  TauCeti.Place.isScalarTowerIntegersExtension E0 P0
theorem sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable [Algebra.IsSeparable F F']
    (P : Place k F)
    {s : Finset (Place k' F')} (hs : ∀ P' : Place k' F', P' ∈ s ↔ P'.restrict k F = P) :
    ∑ P' ∈ s, ramificationIdx F P' * relativeDegree k F P' = Module.finrank F F' := by
  have hR : ∀ r : P.integers, algebraMap P.integers F r ∈ P.integers := fun r ↦ by
    rw [ValuationSubring.algebraMap_apply]
    exact r.2
  have : IsScalarTower k P.integers F' := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply P.integers F F',
      ← IsScalarTower.algebraMap_apply k P.integers F, ← IsScalarTower.algebraMap_apply k F F']
  have hk' : ∀ c : k', algebraMap k' F' c ∈ integralClosure P.integers F' := fun c ↦
    (IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := k) c)).tower_top
  let _ : Algebra k' (integralClosure P.integers F') :=
    ((algebraMap k' F').codRestrict (integralClosure P.integers F') hk').toAlgebra
  have : IsScalarTower k' (integralClosure P.integers F') F' := .of_algebraMap_eq fun _ ↦ rfl
  refine sum_ramificationIdx_mul_relativeDegree_eq_finrank (S := integralClosure P.integers F')
    k F (P.center hR) fun P' ↦ ?_
  rw [hs P', ofPrime_center]
theorem sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    (hF : IsFunctionField k F) (P : Place k F) {s : Finset (Place k' F')}
    (hs : ∀ P' : Place k' F', P' ∈ s ↔ P'.restrict k F = P) :
    ∑ P' ∈ s, ramificationIdx F P' * relativeDegree k F P' = Module.finrank F F' := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  have htP : P.ord t = 1 := P.isUniformizer_iff_ord_eq_one.mp ht
  have htr : Transcendental k t := P.transcendental_of_ord_ne_zero (by omega)
  have hti : t ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
  have : FiniteDimensional k⟮t⟯ F := hF.finiteDimensional_adjoin htr
  have : FiniteDimensional k⟮t⟯ F' := Module.Finite.trans F F'
  let R := integralClosure (Algebra.adjoin k {t}) F
  have : IsDedekindDomain R := isDedekindDomain_integralClosure_adjoin hF htr
  have : IsFractionRing R F := isFractionRing_integralClosure_adjoin hF htr
  let S := integralClosure R F'
  let _ : Algebra R S := Subalgebra.algebra S
  let _ : Module R S := Algebra.toModule
  let _ : SMul R S := Algebra.toSMul
  have : IsScalarTower R S F' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsDedekindDomain S := integralClosure.isDedekindDomain R F F'
  have : IsFractionRing S F' := integralClosure.isFractionRing_of_finite_extension F F'
  have : Module.Finite R S :=
    IsIntegralClosure.finite_integralClosure_integralClosure_adjoin k htr F'
  have hR : ∀ r : R, algebraMap R F r ∈ P.integers := fun r ↦
    P.mem_integers_iff.mpr
      (P.forall_algebraMap_mem_integers_integralClosure_adjoin_iff.mpr hti r r.2)
  have hk' : ∀ c : k', algebraMap k' F' c ∈ S := fun c ↦
    (IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := k) c)).tower_top
  let _ : Algebra k' S := ((algebraMap k' F').codRestrict S hk').toAlgebra
  have : IsScalarTower k' S F' := .of_algebraMap_eq fun _ ↦ rfl
  refine sum_ramificationIdx_mul_relativeDegree_eq_finrank (R := R) (S := S) k F
    (P.center hR) fun P' ↦ ?_
  rw [hs P', ofPrime_center]
end Place
end TauCeti
end
end

-- TauCeti.FieldTheory.IntermediateField.ScalarTower
section
section
namespace IntermediateField
instance instIsScalarTower {k K L : Type*} [CommSemiring k] [Field K] [Field L]
    [SMul k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    (E : IntermediateField K L) : IsScalarTower k E L :=
  Subalgebra.isScalarTower_mid E.toSubalgebra
theorem le_of_isScalarTower {K L : Type*} [Field K] [Field L] [Algebra K L]
    {E E' : IntermediateField K L} [Algebra E E'] [IsScalarTower E E' L] : E ≤ E' := fun x hx ↦ by
  have h : ((algebraMap E E' ⟨x, hx⟩ : E') : L) = x := by
    rw [← algebraMap_apply, ← IsScalarTower.algebraMap_apply, algebraMap_apply]
  exact h ▸ (algebraMap E E' ⟨x, hx⟩).2
end IntermediateField
end
end

-- TauCeti.RingTheory.Valuation.RamificationGroup
section
section
open scoped Pointwise
namespace ValuationSubring
universe w w'
variable {K : Type w} {L : Type w'} [Field K] [Field L] [Algebra K L]
@[simp]
theorem coe_decompositionSubgroup_smul (A : ValuationSubring L)
    (g : A.decompositionSubgroup K) (x : A) :
    ((g • x : A) : L) = (g : L ≃ₐ[K] L) (x : L) := by
  rw [← AlgEquiv.smul_def, ← Submonoid.smul_def]
  rfl
@[simp]
theorem decompositionSubgroup_apply_mem_iff (A : ValuationSubring L)
    (g : A.decompositionSubgroup K) {x : L} : (g : L ≃ₐ[K] L) x ∈ A ↔ x ∈ A := by
  obtain ⟨σ, hσ⟩ := g
  have h : σ • A = A := hσ
  rw [Subgroup.coe_mk, ← AlgEquiv.smul_def]
  calc σ • x ∈ A ↔ σ • x ∈ σ • A := by rw [h]
    _ ↔ x ∈ A := smul_mem_pointwise_smul_iff
theorem mem_decompositionSubgroup_iff (A : ValuationSubring L) (σ : L ≃ₐ[K] L) :
    σ ∈ A.decompositionSubgroup K ↔ ∀ x : L, σ x ∈ A ↔ x ∈ A := by
  refine ⟨fun h x ↦ decompositionSubgroup_apply_mem_iff A ⟨σ, h⟩, fun h ↦ ?_⟩
  rw [← inv_mem_iff, MulAction.mem_stabilizer_iff]
  ext x
  rw [mem_inv_pointwise_smul_iff, AlgEquiv.smul_def, h]
theorem decompositionSubgroup.ext (A : ValuationSubring L)
    {g h : A.decompositionSubgroup K}
    (hgh : ∀ x : A, (g : L ≃ₐ[K] L) x = (h : L ≃ₐ[K] L) x) : g = h :=
  Subtype.ext <| AlgEquiv.ext fun y ↦ DFunLike.congr_fun
    (IsFractionRing.ringHom_ext (A := A) (f1 := ((g : L ≃ₐ[K] L) : L →+* L))
      (f2 := ((h : L ≃ₐ[K] L) : L →+* L)) hgh) y
instance instFaithfulSMulDecompositionSubgroup (A : ValuationSubring L) :
    FaithfulSMul (A.decompositionSubgroup K) A where
  eq_of_smul_eq_smul {g h} heq := decompositionSubgroup.ext A fun x ↦ by
    simpa only [coe_decompositionSubgroup_smul] using congrArg Subtype.val (heq x)
@[simp]
theorem mem_inertiaSubgroup_iff (A : ValuationSubring L) (g : A.decompositionSubgroup K) :
    g ∈ A.inertiaSubgroup K ↔
      ∀ x : A, IsLocalRing.residue A (g • x) = IsLocalRing.residue A x := by
  rw [inertiaSubgroup, MonoidHom.mem_ker, RingEquiv.ext_iff]
  refine ⟨fun h x ↦ by simpa using h (IsLocalRing.residue A x), fun h z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := A) z
  simpa using h x
theorem mem_inertiaSubgroup_iff_sub_mem_maximalIdeal (A : ValuationSubring L)
    (g : A.decompositionSubgroup K) :
    g ∈ A.inertiaSubgroup K ↔ ∀ x : A, g • x - x ∈ IsLocalRing.maximalIdeal A := by
  refine (mem_inertiaSubgroup_iff A g).trans <| forall_congr' fun x ↦ ?_
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
end ValuationSubring
namespace Valuation
variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]
theorem mem_decompositionSubgroup_valuationSubring (v : Valuation L Γ₀) {σ : L ≃ₐ[K] L}
    (hσ : ∀ x, v (σ x) = v x) : σ ∈ v.valuationSubring.decompositionSubgroup K :=
  (ValuationSubring.mem_decompositionSubgroup_iff _ σ).mpr fun x ↦ by
    rw [mem_valuationSubring_iff, mem_valuationSubring_iff, hσ]
theorem mem_inertiaSubgroup_valuationSubring_iff (v : Valuation L Γ₀)
    (g : v.valuationSubring.decompositionSubgroup K) :
    g ∈ v.valuationSubring.inertiaSubgroup K ↔
      ∀ x, v x ≤ 1 → v ((g : L ≃ₐ[K] L) x - x) < 1 := by
  rw [ValuationSubring.mem_inertiaSubgroup_iff_sub_mem_maximalIdeal, Subtype.forall]
  refine forall₂_congr fun x hx ↦ ?_
  rw [mem_maximalIdeal_iff, AddSubgroupClass.coe_sub,
    ValuationSubring.coe_decompositionSubgroup_smul]
end Valuation
end
end

-- TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
section
section
open scoped Pointwise
namespace TauCeti
namespace Place
universe u v v'
variable {k : Type u} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Field F']
variable [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
section Action
instance instMulActionAlgEquiv : MulAction (F' ≃ₐ[F] F') (Place k F') where
  smul σ P := P.map (σ.restrictScalars k)
  one_smul P :=
    (congrArg (Place.map · P)
      (AlgEquiv.ext fun _ ↦ rfl : (1 : F' ≃ₐ[F] F').restrictScalars k = AlgEquiv.refl)).trans
      (map_refl P)
  mul_smul σ τ P :=
    (congrArg (Place.map · P) (AlgEquiv.ext fun _ ↦ rfl :
      (σ * τ).restrictScalars k = (τ.restrictScalars k).trans (σ.restrictScalars k))).trans
      (map_map (τ.restrictScalars k) P (σ.restrictScalars k)).symm
variable (σ : F' ≃ₐ[F] F') (P : Place k F')
theorem smul_eq_map : σ • P = P.map (σ.restrictScalars k) := rfl
@[simp]
private theorem restrictScalars_symm_apply (x : F') : (σ.restrictScalars k).symm x = σ.symm x :=
  rfl
@[simp]
theorem valuation_smul (x : F') : (σ • P).valuation x = P.valuation (σ.symm x) := by
  rw [smul_eq_map, valuation_map, restrictScalars_symm_apply]
theorem valuation_smul_apply (x : F') : (σ • P).valuation (σ x) = P.valuation x := by
  simp
theorem valuation_apply_sub_lt_one_of_smul_eq_of_degree_eq_one (hσ : σ • P = P)
    (hP : P.degree = 1) {z : F'} (hz : z ∈ P.integers) : P.valuation (σ z - z) < 1 := by
  obtain ⟨c, hc⟩ := P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hP z hz
  have hfix : σ (algebraMap k F' c) = algebraMap k F' c := by
    rw [IsScalarTower.algebraMap_apply k F F', AlgEquiv.commutes]
  have hval : P.valuation (σ (z - algebraMap k F' c)) = P.valuation (z - algebraMap k F' c) := by
    conv_lhs => rw [← hσ]
    exact valuation_smul_apply σ P _
  have hsub : σ z - z = σ (z - algebraMap k F' c) - (z - algebraMap k F' c) := by
    rw [map_sub, hfix, sub_sub_sub_cancel_right]
  rw [hsub]
  exact (P.valuation.map_sub _ _).trans_lt (max_lt (hval ▸ hc) hc)
@[simp]
theorem ord_smul (x : F') : (σ • P).ord x = P.ord (σ.symm x) := by
  rw [ord_def, ord_def, valuation_smul]
theorem ord_smul_apply (x : F') : (σ • P).ord (σ x) = P.ord x := by
  simp
theorem mem_integers_smul_iff {x : F'} : x ∈ (σ • P).integers ↔ σ.symm x ∈ P.integers := by
  simp
theorem integers_smul : (σ • P).integers = σ • P.integers := by
  ext x
  rw [mem_integers_smul_iff, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  rfl
theorem equivOfRingEquiv_autCongr_smul {L : Type*} [Field L] [Algebra k L] [Algebra F L]
    [IsScalarTower k F L] (e : L ≃ₐ[F] F') (τ : L ≃ₐ[F] L) (Q : Place k F') :
    equivOfRingEquiv (RingEquiv.refl k) e.symm.toRingEquiv
        e.symm.toRingEquiv_algebraMap_of_tower (e.autCongr τ • Q) =
      τ • equivOfRingEquiv (RingEquiv.refl k) e.symm.toRingEquiv
        e.symm.toRingEquiv_algebraMap_of_tower Q :=
  Place.ext (Valuation.ext fun z ↦ by simp)
@[simp]
theorem restrictScalars_smul (E : IntermediateField F F') (τ : F' ≃ₐ[E] F') (Q : Place k F') :
    τ.restrictScalars F • Q = τ • Q := rfl
theorem stabilizer_eq_decompositionSubgroup :
    MulAction.stabilizer (F' ≃ₐ[F] F') P = P.integers.decompositionSubgroup F := by
  ext σ
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← integers_smul]
  exact ⟨fun h ↦ by rw [h], fun h ↦ integers_injective h⟩
section Transport
variable (F) (g : P.integers.decompositionSubgroup F)
@[simp]
theorem valuation_decompositionSubgroup_apply (x : F') :
    P.valuation ((g : F' ≃ₐ[F] F') x) = P.valuation x := by
  have h : (g : F' ≃ₐ[F] F') • P = P := by
    have hg : (g : F' ≃ₐ[F] F') ∈ MulAction.stabilizer (F' ≃ₐ[F] F') P := by
      rw [stabilizer_eq_decompositionSubgroup]
      exact g.2
    exact hg
  calc P.valuation ((g : F' ≃ₐ[F] F') x)
      = ((g : F' ≃ₐ[F] F') • P).valuation ((g : F' ≃ₐ[F] F') x) := by rw [h]
    _ = P.valuation x := valuation_smul_apply _ _ _
@[simp]
theorem ord_decompositionSubgroup_apply (x : F') :
    P.ord ((g : F' ≃ₐ[F] F') x) = P.ord x := by
  rw [ord_def, ord_def, valuation_decompositionSubgroup_apply]
theorem mem_integers_decompositionSubgroup_apply {x : F'} :
    (g : F' ≃ₐ[F] F') x ∈ P.integers ↔ x ∈ P.integers := by
  simp only [mem_integers_iff, valuation_decompositionSubgroup_apply]
end Transport
private def integersEquivOfEq {P Q : Place k F} (h : P = Q) : P.integers ≃+* Q.integers where
  toFun x := ⟨(x : F), by rw [← h]; exact x.2⟩
  invFun x := ⟨(x : F), by rw [h]; exact x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
@[simp]
private theorem coe_integersEquivOfEq {P Q : Place k F} (h : P = Q) (x : P.integers) :
    ((integersEquivOfEq h x : Q.integers) : F) = (x : F) := rfl
@[simp]
theorem degree_smul : (σ • P).degree = P.degree := by
  rw [smul_eq_map, degree_map]
end Action
section Restrict
variable [Algebra.IsIntegral F F'] (σ : F' ≃ₐ[F] F') (P : Place k F')
@[simp]
theorem restrict_smul : (σ • P).restrict k F = P.restrict k F :=
  restrict_map_restrictScalars P σ
@[simp]
theorem ramificationIdx_smul : ramificationIdx F (σ • P) = ramificationIdx F P := by
  refine ramificationIdx_eq_of_forall_ord_eq k F (σ • P) fun f ↦ ?_
  rw [restrict_smul, ord_smul, AlgEquiv.commutes, ord_algebraMap_restrict k F P f]
@[simp]
theorem relativeDegree_smul : relativeDegree k F (σ • P) = relativeDegree k F P := by
  rw [relativeDegree_def k F (σ • P), relativeDegree_def k F P]
  refine Algebra.finrank_eq_of_equiv_equiv
    (IsLocalRing.ResidueField.mapEquiv (integersEquivOfEq (restrict_smul σ P)))
    (IsLocalRing.ResidueField.mapEquiv (integersEquivMap (σ.restrictScalars k) P).symm)
    (RingHom.ext fun z ↦ ?_)
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := ((σ • P).restrict k F).integers) z
  have hAB : algebraMap (P.restrict k F).integers P.integers
        (integersEquivOfEq (restrict_smul σ P) x) =
      (integersEquivMap (σ.restrictScalars k) P).symm
        (algebraMap ((σ • P).restrict k F).integers (σ • P).integers x) :=
    Subtype.ext (by simp)
  simpa [IsLocalRing.ResidueField.map_residue] using congrArg (IsLocalRing.residue _) hAB
end Restrict
section Galois
variable [FiniteDimensional F F'] [IsGalois F F']
theorem exists_smul_eq_of_restrict_eq {P Q : Place k F'} (h : P.restrict k F = Q.restrict k F) :
    ∃ σ : F' ≃ₐ[F] F', σ • P = Q := by
  classical
  by_contra hcon
  have hcon' : ∀ σ : F' ≃ₐ[F] F', σ • P ≠ Q := fun σ hσ ↦ hcon ⟨σ, hσ⟩
  set s : Finset (Place k F') :=
    (Finset.univ.image fun σ : F' ≃ₐ[F] F' ↦ σ • P) ∪
      (Finset.univ.image fun σ : F' ≃ₐ[F] F' ↦ σ • Q)
  obtain ⟨z, hz⟩ := exists_forall_mem_ord_eq s fun X ↦ if X = Q then 1 else 0
  have hQmem : Q ∈ s :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ Q⟩)
  have hQz : Q.ord z = 1 := by simpa using hz Q hQmem
  have hz0 : z ≠ 0 := by rintro rfl; simp at hQz
  have hσz : ∀ σ : F' ≃ₐ[F] F', σ z ≠ 0 := fun σ ↦ by simpa using hz0
  have hprod : algebraMap F F' (Algebra.norm F z) = ∏ σ : F' ≃ₐ[F] F', σ z :=
    Algebra.norm_eq_prod_automorphisms F z
  have hPord : P.ord (algebraMap F F' (Algebra.norm F z)) = 0 := by
    rw [hprod, P.ord_prod Finset.univ fun σ _ ↦ hσz σ]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hmem : σ.symm • P ∈ s :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨σ.symm, Finset.mem_univ _, rfl⟩)
    have hval : (σ.symm • P).ord z = P.ord (σ z) := by simp
    rw [← hval, hz _ hmem]
    simp [hcon' σ.symm]
  have hbelow : (P.restrict k F).ord (Algebra.norm F z) = 0 := by
    rw [ord_algebraMap_restrict k F P] at hPord
    have := ramificationIdx_pos (F := F) P
    exact (mul_eq_zero.mp hPord).resolve_left (by exact_mod_cast this.ne')
  have hQord : 0 < Q.ord (algebraMap F F' (Algebra.norm F z)) := by
    rw [hprod, Q.ord_prod Finset.univ fun σ _ ↦ hσz σ]
    refine Finset.sum_pos' (fun σ _ ↦ ?_) ⟨1, Finset.mem_univ _, by simp [hQz]⟩
    have hmem : σ.symm • Q ∈ s :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σ.symm, Finset.mem_univ _, rfl⟩)
    have hval : (σ.symm • Q).ord z = Q.ord (σ z) := by simp
    rw [← hval, hz _ hmem]
    split <;> norm_num
  rw [ord_algebraMap_restrict k F Q, ← h, hbelow, mul_zero] at hQord
  exact hQord.false
theorem restrict_eq_iff_exists_smul_eq {P Q : Place k F'} :
    P.restrict k F = Q.restrict k F ↔ ∃ σ : F' ≃ₐ[F] F', σ • P = Q :=
  ⟨exists_smul_eq_of_restrict_eq, by rintro ⟨σ, rfl⟩; rw [restrict_smul]⟩
theorem setOf_restrict_eq_eq_orbit (P : Place k F') :
    {Q : Place k F' | Q.restrict k F = P.restrict k F} = MulAction.orbit (F' ≃ₐ[F] F') P := by
  ext Q
  refine ⟨fun hQ ↦ restrict_eq_iff_exists_smul_eq.mp hQ.symm, ?_⟩
  rintro ⟨σ, rfl⟩
  exact restrict_smul σ P
theorem ncard_mul_card_stabilizer_eq_finrank (P : Place k F') :
    {Q : Place k F' | Q.restrict k F = P.restrict k F}.ncard *
      Nat.card (MulAction.stabilizer (F' ≃ₐ[F] F') P) = Module.finrank F F' := by
  rw [← Nat.card_coe_set_eq, setOf_restrict_eq_eq_orbit P, ← Nat.card_prod,
    Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup _ P), IsGalois.card_aut_eq_finrank]
theorem ramificationIdx_eq_of_restrict_eq {P Q : Place k F'}
    (h : P.restrict k F = Q.restrict k F) : ramificationIdx F P = ramificationIdx F Q := by
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_restrict_eq h
  rw [ramificationIdx_smul]
theorem relativeDegree_eq_of_restrict_eq {P Q : Place k F'}
    (h : P.restrict k F = Q.restrict k F) : relativeDegree k F P = relativeDegree k F Q := by
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_restrict_eq h
  rw [relativeDegree_smul]
theorem ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (P : Place k F') :
    {Q : Place k F' | Q.restrict k F = P.restrict k F}.ncard *
        (ramificationIdx F P * relativeDegree k F P) = Module.finrank F F' := by
  have hfin := finite_setOf_restrict_eq (k' := k) (F' := F') k F (P.restrict k F)
  have heq := sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable k F
    (P.restrict k F) (s := hfin.toFinset) fun Q ↦ hfin.mem_toFinset
  rw [Finset.sum_congr rfl fun Q hQ ↦ ?_] at heq
  · rwa [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin] at heq
  · rw [← ramificationIdx_eq_of_restrict_eq (hfin.mem_toFinset.mp hQ),
      ← relativeDegree_eq_of_restrict_eq (hfin.mem_toFinset.mp hQ)]
open scoped Classical in
noncomputable def ramificationIdxIn (P : Place k F) (F' : Type v') [Field F'] [Algebra F F']
    [Algebra k F'] [IsScalarTower k F F'] [FiniteDimensional F F'] : ℕ :=
  if h : ∃ P' : Place k F', P'.restrict k F = P then ramificationIdx F h.choose else 0
theorem ramificationIdxIn_eq_ramificationIdx {P : Place k F} {P' : Place k F'}
    (hP' : P'.restrict k F = P) : P.ramificationIdxIn F' = ramificationIdx F P' := by
  have hex : ∃ Q : Place k F', Q.restrict k F = P := ⟨P', hP'⟩
  rw [ramificationIdxIn, dite_eq_left hex]
  exact ramificationIdx_eq_of_restrict_eq (by rw [hex.choose_spec, hP'])
@[simp]
theorem ramificationIdxIn_eq_zero_iff {P : Place k F} :
    P.ramificationIdxIn F' = 0 ↔ ∀ P' : Place k F', P'.restrict k F ≠ P := by
  constructor
  · intro h P' hP'
    rw [ramificationIdxIn_eq_ramificationIdx hP'] at h
    exact absurd h (ramificationIdx_pos F P').ne'
  · intro h
    rw [ramificationIdxIn, dite_eq_right]
    exact fun ⟨P', hP'⟩ ↦ h P' hP'
theorem ramificationIdxIn_pos (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    {P : Place k F} : 0 < P.ramificationIdxIn F' := by
  obtain ⟨P', hP'⟩ := restrict_surjective_of_finiteDimensional (k' := k) hF hF' P
  rw [ramificationIdxIn_eq_ramificationIdx hP']
  exact ramificationIdx_pos F P'
theorem ramificationIdxIn_mul_sum_fibre_eq {P : Place k F} {P' : Place k F'}
    (hP' : P'.restrict k F = P) :
    (P.ramificationIdxIn F' : ℤ) *
        ∑ Q ∈ (finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset,
          ((ramificationIdx F Q : ℤ) - 1) * Q.degree =
      Module.finrank F F' * (((P.ramificationIdxIn F' : ℤ) - 1) * P.degree) := by
  classical
  have hfin := finite_setOf_restrict_eq (k' := k) (F' := F') k F P
  rw [ramificationIdxIn_eq_ramificationIdx hP']
  have hterm : ∀ Q ∈ hfin.toFinset, ((ramificationIdx F Q : ℤ) - 1) * Q.degree =
      ((ramificationIdx F P' : ℤ) - 1) * (relativeDegree k F P' * P.degree) := by
    intro Q hQ
    have hQP : Q.restrict k F = P := hfin.mem_toFinset.mp hQ
    have hres : Q.restrict k F = P'.restrict k F := by rw [hQP, hP']
    have hdeg : (Q.degree : ℤ) = P.degree * relativeDegree k F Q := by
      rw [← hQP]
      exact_mod_cast congrArg (Nat.cast : ℕ → ℤ)
        (degree_eq_degree_restrict_mul_relativeDegree k F Q)
    rw [ramificationIdx_eq_of_restrict_eq hres, hdeg, relativeDegree_eq_of_restrict_eq hres]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ hfin]
  have hfund := ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := k) (F := F) P'
  rw [hP'] at hfund
  rw [← hfund]
  push_cast
  ring
end Galois
end Place
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Reduction
section
section
open Polynomial TauCeti
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] (W : Affine F) [W.IsElliptic]
theorem valuation_pointPlace_genericX_sub_lt_one {x y : F} (h : W.Equation x y) :
    (Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h)).valuation
      (genericX W - algebraMap F W.FunctionField x) < 1 := by
  rw [← algebraMap_XClass, Place.valuation_ofPrime_algebraMap_lt_one_iff,
    CoordinateRing.pointPlace_asIdeal]
  exact Ideal.subset_span (Set.mem_insert _ _)
theorem valuation_pointPlace_genericY_sub_lt_one {x y : F} (h : W.Equation x y) :
    (Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h)).valuation
      (genericY W - algebraMap F W.FunctionField y) < 1 := by
  rw [← algebraMap_YClass, Place.valuation_ofPrime_algebraMap_lt_one_iff,
    CoordinateRing.pointPlace_asIdeal]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
section BaseChange
variable {K : Type*} [Field K] (f : F →+* K)
open IsDedekindDomain in
theorem isEquiv_comap_pointPlace_map {x y : F} (h : W.Equation x y) :
    (((Place.ofPrime K (W.map f).FunctionField (CoordinateRing.pointPlace
      ((W.map_equation f.injective x y).mpr h))).valuation).comap
        (FunctionField.map W f)).IsEquiv
      (Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h)).valuation := by
  set u := ((Place.ofPrime K (W.map f).FunctionField (CoordinateRing.pointPlace
      ((W.map_equation f.injective x y).mpr h))).valuation).comap (FunctionField.map W f) with hu
  have hx : u (genericX W - algebraMap F W.FunctionField x) < 1 := by
    rw [hu, Valuation.comap_apply, map_sub, FunctionField.map_genericX,
      FunctionField.map_algebraMap]
    exact valuation_pointPlace_genericX_sub_lt_one _ _
  have hy : u (genericY W - algebraMap F W.FunctionField y) < 1 := by
    rw [hu, Valuation.comap_apply, map_sub, FunctionField.map_genericY,
      FunctionField.map_algebraMap]
    exact valuation_pointPlace_genericY_sub_lt_one _ _
  have : u.IsNontrivial := ⟨⟨_, (Valuation.ne_zero_iff u).mpr
    (sub_ne_zero.mpr (genericX_ne_algebraMap W x)), hx.ne⟩⟩
  have hR (r : W.CoordinateRing) : u (algebraMap W.CoordinateRing W.FunctionField r) ≤ 1 := by
    rw [hu, Valuation.comap_apply, FunctionField.map_algebraMap_coordinateRing,
      Place.valuation_ofPrime]
    exact HeightOneSpectrum.valuation_le_one _ _
  obtain ⟨𝔭, he, hmem⟩ :=
    Valuation.exists_heightOneSpectrum_isEquiv_of_le_one W.CoordinateRing u hR
  have h𝔭 : 𝔭 = CoordinateRing.pointPlace h := by
    refine HeightOneSpectrum.ext (((CoordinateRing.pointPlace h).isMaximal.eq_of_le
      𝔭.isPrime.ne_top ?_).symm)
    rw [CoordinateRing.pointPlace_asIdeal, CoordinateRing.XYIdeal, Ideal.span_le]
    rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, hmem]
    · rwa [algebraMap_XClass]
    · rwa [algebraMap_YClass]
  rw [Place.valuation_ofPrime, ← h𝔭]
  exact he.symm
end BaseChange
section Automorphism
variable {K : Type*} [Field K] [Algebra F K] [DecidableEq K]
theorem map_mem_polePoints_smul_iff (σ : K ≃ₐ[F] K) (w : Place F K)
    (A : (W⁄K).toAffine.Point) :
    Point.map (σ : K →ₐ[F] K) A ∈ polePoints W (σ • w) ↔ A ∈ polePoints W w := by
  rw [mem_polePoints_iff, mem_polePoints_iff, map_eq_zero_iff _ (Point.map_injective _),
    Point.xCoord_map, AlgEquiv.coe_toAlgHom, Place.valuation_smul_apply]
variable [DecidableEq F]
@[simp]
theorem reductionOfDegreeEqOne_smul_map (σ : K ≃ₐ[F] K) {w : Place F K} (hw : w.degree = 1)
    (A : (W⁄K).toAffine.Point) :
    reductionOfDegreeEqOne W ((Place.degree_smul σ w).trans hw) (Point.map (σ : K →ₐ[F] K) A) =
      reductionOfDegreeEqOne W hw A := by
  rw [reductionOfDegreeEqOne_eq_iff, ← Point.map_baseChange (σ : K →ₐ[F] K), ← map_sub,
    map_mem_polePoints_smul_iff]
  exact sub_reductionOfDegreeEqOne_mem_polePoints W hw A
end Automorphism
variable [DecidableEq F]
@[simp]
theorem reductionOfDegreeEqOne_genericPoint (P : W.Point) :
    reductionOfDegreeEqOne W (W.pointEquivDegreeOnePlace P).2 (genericPoint W) =
      Point.equivBaseChangeSelf W P := by
  rw [reductionOfDegreeEqOne_eq_iff]
  rcases P with _ | ⟨x, y, h⟩
  · rw [coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def, map_zero, map_zero, sub_zero,
      mem_polePoints_iff, xCoord_genericPoint, Place.valuation_infinity, genericX_eq_algebraMap]
    exact Or.inr (one_lt_infinityPlace_X W)
  · rw [Point.equivBaseChangeSelf_some W h, genericPoint_eq_some,
      some_sub_baseChange_mem_polePoints_iff, coe_pointEquivDegreeOnePlace_some]
    exact ⟨valuation_pointPlace_genericX_sub_lt_one W h.1,
      valuation_pointPlace_genericY_sub_lt_one W h.1⟩
end WeierstrassCurve.Affine
end
end

-- TauCeti.Compat.B_FractionalIdeal
section
section
namespace FractionalIdeal
variable {R : Type*} [CommRing R] {S : Submonoid R} {P : Type*} [CommRing P] [Algebra R P]
  [IsLocalization S P]
theorem isUnit_spanSingleton {x : P} (hx : IsUnit x) : IsUnit (spanSingleton S x) := by
  obtain ⟨u, rfl⟩ := hx
  refine isUnit_iff_exists_inv.mpr ⟨spanSingleton S ((u⁻¹ : Pˣ) : P), ?_⟩
  rw [← map_mul, Units.mul_inv, map_one]
instance [Nontrivial P] : NeZero (1 : FractionalIdeal S P) :=
  ⟨fun h ↦ by
    have h1 : (1 : P) ∈ (1 : FractionalIdeal S P) := (mem_one_iff S).mpr ⟨1, map_one _⟩
    rw [h, mem_zero_iff] at h1
    exact one_ne_zero h1⟩
end FractionalIdeal
end
end

-- TauCeti.RingTheory.FractionalIdeal.Operations
section
section
open scoped nonZeroDivisors
namespace FractionalIdeal
section RingEquiv
variable {R R' : Type*} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
theorem canonicalEquiv_eq_ringEquivOfRingEquiv (K K' : Type*) [CommRing K] [CommRing K']
    [Algebra R K] [Algebra R K'] [IsFractionRing R K] [IsFractionRing R K'] :
    canonicalEquiv R⁰ K K' = ringEquivOfRingEquiv K K' (RingEquiv.refl R) := by
  let : RingHomInvPair (RingEquiv.refl R : R →+* R) (RingEquiv.refl R).symm :=
    RingHomInvPair.of_ringEquiv (RingEquiv.refl R)
  let : RingHomInvPair ((RingEquiv.refl R).symm : R →+* R) (RingEquiv.refl R) :=
    RingHomInvPair.of_ringEquiv (RingEquiv.refl R).symm
  ext I x
  rw [FractionalIdeal.mem_canonicalEquiv_apply]
  erw [FractionalIdeal.ringEquivOfRingEquiv_apply]
  change _ ↔ x ∈ Submodule.map
      (IsFractionRing.semilinearEquivOfRingEquiv K K' (RingEquiv.refl R)).toLinearMap I.val
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    erw [IsFractionRing.semilinearEquivOfRingEquiv_apply,
      IsFractionRing.ringEquivOfRingEquiv_apply]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    erw [IsFractionRing.semilinearEquivOfRingEquiv_apply,
      IsFractionRing.ringEquivOfRingEquiv_apply]
    rfl
@[simp]
theorem ringEquivOfRingEquiv_coeIdeal (K L : Type*)
    [CommRing K] [CommRing L] [Algebra R K] [Algebra R' L] [IsFractionRing R K]
    [IsFractionRing R' L] (f : R ≃+* R')
    (I : Ideal R) :
    ringEquivOfRingEquiv K L f (I : FractionalIdeal R⁰ K) =
      (Ideal.map (f : R →+* R') I : FractionalIdeal R'⁰ L) := by
  let : RingHomInvPair (f : R →+* R') (f.symm : R' →+* R) := RingHomInvPair.of_ringEquiv f
  let : RingHomInvPair (f.symm : R' →+* R) (f : R →+* R') := RingHomInvPair.of_ringEquiv f.symm
  apply FractionalIdeal.coeToSubmodule_injective
  dsimp only
  rw [← FractionalIdeal.val_eq_coe, FractionalIdeal.ringEquivOfRingEquiv_apply_val,
    FractionalIdeal.val_eq_coe, FractionalIdeal.coeToSubmodule_coeIdeal,
    FractionalIdeal.coeToSubmodule_coeIdeal]
  ext x
  simp only [Submodule.mem_map, FractionalIdeal.mem_coeSubmodule]
  constructor
  · rintro ⟨y, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨f r, Ideal.mem_map_of_mem _ hr, by
      erw [IsFractionRing.semilinearEquivOfRingEquiv_algebraMap]⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective (f : R →+* R') f.surjective).mp hs
    exact ⟨algebraMap R K r, ⟨r, hr, rfl⟩, by
      erw [IsFractionRing.semilinearEquivOfRingEquiv_algebraMap]; rfl⟩
end RingEquiv
section SpanSingleton
variable {R : Type*} [CommRing R] {S : Submonoid R} {P : Type*} [CommRing P] [Algebra R P]
  [IsLocalization S P]
@[simp]
theorem isUnit_num_iff {I : FractionalIdeal S P} :
    IsUnit (I.num : FractionalIdeal S P) ↔ IsUnit I := by
  rw [← den_mul_self_eq_num' S P I, IsUnit.mul_iff,
    and_iff_right (isUnit_spanSingleton (IsLocalization.map_units P I.den))]
theorem spanSingleton_inv_mul_cancel_left (x : Pˣ) (I : FractionalIdeal S P) :
    spanSingleton S ((x⁻¹ : Pˣ) : P) * (spanSingleton S (x : P) * I) = I := by
  rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
end SpanSingleton
lemma toPrincipalIdeal_eq_one_iff {R : Type*} [CommRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, ← coeToSubmodule_inj,
    coeToSubmodule_spanSingleton, coeToSubmodule_one, Submodule.span_singleton_eq_one_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Units.ext ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩⟩
@[simp] theorem toPrincipalIdeal_neg {R : Type*} [CommRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (x : Kˣ) :
    toPrincipalIdeal R K (-x) = toPrincipalIdeal R K x := by
  have hneg : toPrincipalIdeal R K (-1 : Kˣ) = 1 :=
    (toPrincipalIdeal_eq_one_iff _).mpr ⟨-1, Units.ext (by simp)⟩
  rw [← neg_one_mul x, map_mul, hneg, one_mul]
end FractionalIdeal
namespace Ideal
theorem moduleInvertible_of_isUnit_fractionalIdeal {R : Type*} [CommRing R]
    {S : Submonoid R} {P : Type*} [CommRing P] [Algebra R P] [IsLocalization S P]
    [FaithfulSMul R P] (I : Ideal R) (hI : IsUnit (I : FractionalIdeal S P)) :
    Module.Invertible R I := by
  let U : (Submodule R P)ˣ := FractionalIdeal.unitsMulEquivSubmodule hI.unit
  have hU : (U : Submodule R P) = (I : FractionalIdeal S P).coeToSubmodule :=
    congrArg FractionalIdeal.coeToSubmodule hI.unit_spec
  have hmap : Submodule.map (Algebra.linearMap R P) I =
      (I : FractionalIdeal S P).coeToSubmodule := by
    rw [FractionalIdeal.coeToSubmodule_coeIdeal, IsLocalization.coeSubmodule]
  let e : I ≃ₗ[R] U :=
    (Submodule.equivMapOfInjective (Algebra.linearMap R P)
      (FaithfulSMul.algebraMap_injective R P) I).trans
      ((LinearEquiv.ofEq _ _ hmap).trans (LinearEquiv.ofEq _ _ hU.symm))
  exact Module.Invertible.congr e.symm
end Ideal
end
end

-- TauCeti.RingTheory.ClassGroup.Basic
section
section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors
lemma ClassGroup.mk_eq_one_iff_exists {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] {I : (FractionalIdeal R⁰ K)ˣ} :
    ClassGroup.mk K I = 1 ↔ ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  rw [ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff, ← MonoidHom.mem_range,
    mem_principal_ideals_iff]
  exact exists_congr fun _ ↦ eq_comm
@[simp]
lemma ClassGroup.mk_toPrincipalIdeal {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (x : Kˣ) :
    ClassGroup.mk K (toPrincipalIdeal R K x) = 1 :=
  ClassGroup.mk_eq_one_iff_exists.mpr ⟨x, rfl⟩
@[simp]
theorem ClassGroup.mk_num {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (I : (FractionalIdeal R⁰ K)ˣ) :
    let hnum : IsUnit (I.1.num : FractionalIdeal R⁰ K) :=
      FractionalIdeal.isUnit_num_iff.mpr I.isUnit
    ClassGroup.mk K hnum.unit = ClassGroup.mk K I := by
  dsimp only
  let u : Kˣ := (IsLocalization.map_units K I.1.den).unit
  have hnum : (FractionalIdeal.isUnit_num_iff.mpr I.isUnit).unit =
      toPrincipalIdeal R K u * I := by
    apply Units.ext
    simp only [IsUnit.unit_spec, Units.val_mul, coe_toPrincipalIdeal, u]
    exact (FractionalIdeal.den_mul_self_eq_num' R⁰ K I.1).symm
  rw [hnum, map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul]
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
theorem TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup :
    IsPrincipalIdealRing R ↔ Subsingleton (ClassGroup R) := by
  refine ⟨fun _ ↦ Fintype.card_le_one_iff_subsingleton.mp (card_classGroup_eq_one (R := R)).le,
    fun _ ↦ ?_⟩
  have := Fintype.ofFinite (ClassGroup R)
  exact card_classGroup_eq_one_iff.mp
    (Fintype.card_eq_one_iff.mpr ⟨1, fun _ ↦ Subsingleton.elim _ _⟩)
noncomputable def IsDedekindDomain.HeightOneSpectrum.classGroupMk (v : HeightOneSpectrum R) :
    ClassGroup R :=
  ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
lemma IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk0 (v : HeightOneSpectrum R) :
    v.classGroupMk = ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ := by
  simp only [IsDedekindDomain.HeightOneSpectrum.classGroupMk]
lemma IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (v : HeightOneSpectrum R) :
    v.classGroupMk = ClassGroup.mk K (Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K)
      (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)) := by
  rw [classGroupMk_eq_mk0, ← ClassGroup.mk_mk0 K]
  exact congrArg _ (Units.ext (FractionalIdeal.coe_mk0 K _))
lemma Ideal.isPrincipal_pow_natCard_classGroup [Finite (ClassGroup R)] (I : Ideal R) :
    (I ^ Nat.card (ClassGroup R)).IsPrincipal := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · rw [← Ideal.zero_eq_bot, zero_pow Nat.card_pos.ne']
    exact bot_isPrincipal
  have hI' : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_of_ne_zero hI
  rw [← ClassGroup.mk0_eq_one_iff (pow_mem hI' _)]
  have h1 : ClassGroup.mk0 ⟨I, hI'⟩ ^ Nat.card (ClassGroup R) = 1 := pow_card_eq_one'
  rwa [← map_pow, SubmonoidClass.mk_pow] at h1
end
end

-- TauCeti.RingTheory.FractionalIdeal.Divisibility
section
open scoped nonZeroDivisors
namespace Ideal
section
variable {R : Type*} [CommRing R] {K : Type*} [CommRing K] [Algebra R K] [IsFractionRing R K]
theorem exists_isUnit_eq_mul_of_le {A I : Ideal R} (hAunit : IsUnit (A : FractionalIdeal R⁰ K))
    (hIunit : IsUnit (I : FractionalIdeal R⁰ K)) (hle : A ≤ I) :
    ∃ J : Ideal R, IsUnit (J : FractionalIdeal R⁰ K) ∧ A = I * J := by
  obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp <|
    calc (A : FractionalIdeal R⁰ K) * ↑hIunit.unit⁻¹ ≤ I * ↑hIunit.unit⁻¹ := by gcongr
      _ = 1 := hIunit.mul_val_inv
  have hA : A = I * J := FractionalIdeal.coeIdeal_injective' (P := K) le_rfl <| by
    simp only [FractionalIdeal.coeIdeal_mul, hJ]
    rw [mul_left_comm, hIunit.mul_val_inv, mul_one]
  have hIJ : IsUnit ((I : FractionalIdeal R⁰ K) * J) := by
    rwa [← FractionalIdeal.coeIdeal_mul, ← hA]
  exact ⟨J, (IsUnit.mul_iff.mp hIJ).2, hA⟩
theorem exists_isUnit_span_singleton_eq_mul [Nontrivial R] (I : Ideal R)
    (hIunit : IsUnit (I : FractionalIdeal R⁰ K)) {a : R} (ha : a ∈ R⁰) (ha_mem : a ∈ I) :
    ∃ J : Ideal R, IsUnit (J : FractionalIdeal R⁰ K) ∧ J ≠ ⊥ ∧ Ideal.span {a} = I * J := by
  have hspanUnit : IsUnit (Ideal.span {a} : FractionalIdeal R⁰ K) := by
    rw [FractionalIdeal.coeIdeal_span_singleton]
    exact FractionalIdeal.isUnit_spanSingleton (IsLocalization.map_units K ⟨a, ha⟩)
  obtain ⟨J, hJunit, hJ⟩ := exists_isUnit_eq_mul_of_le hspanUnit hIunit
    ((Ideal.span_singleton_le_iff_mem I).mpr ha_mem)
  refine ⟨J, hJunit, ?_, hJ⟩
  rintro rfl
  rw [mul_bot, span_singleton_eq_bot] at hJ
  exact nonZeroDivisors.ne_zero ha hJ
end
end Ideal
end

-- TauCeti.RingTheory.PicardGroup.Quotient
section
section
open scoped TensorProduct
namespace Module.Invertible
variable {R : Type*} [CommRing R]
theorem nonempty_quotientEquiv (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] (J : Ideal R) [Finite (MaximalSpectrum (R ⧸ J))] :
    Nonempty ((M ⧸ J • (⊤ : Submodule R M)) ≃ₗ[R] R ⧸ J) := by
  let A := R ⧸ J
  let e : A ⊗[R] M ≃ₗ[A] A :=
    (free_iff_linearEquiv.mp (inferInstance : Module.Free A (A ⊗[R] M))).some
  exact ⟨(TensorProduct.quotTensorEquivQuotSMul M J).symm.trans (e.restrictScalars R)⟩
end Module.Invertible
end
end

-- TauCeti.RingTheory.Ideal.Extended
section
section
namespace Ideal
section Semiring
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (I J : Ideal R)
private theorem mul_mem_smul_top (a : A) {x : A} (hx : x ∈ I • (⊤ : Submodule R A)) :
    a * x ∈ I • (⊤ : Submodule R A) := by
  refine Submodule.smul_induction_on hx (fun r hr y _ ↦ ?_) fun y z hy hz ↦ ?_
  · have : a * r • y = r • (a * y) := by
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← Algebra.commutes, mul_assoc]
    rw [this]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [mul_add]
    exact Submodule.add_mem _ hy hz
private def smulTopIdeal : Ideal A :=
  { carrier := ↑(I • (⊤ : Submodule R A)), add_mem' := Submodule.add_mem _
    zero_mem' := Submodule.zero_mem _
    smul_mem' a _ hx := mul_mem_smul_top I a hx
  }
@[simp]
theorem smul_top_eq_restrictScalars_map :
    I • (⊤ : Submodule R A) = Submodule.restrictScalars R (I.map (algebraMap R A)) := by
  refine le_antisymm (Submodule.smul_le.mpr fun r hr a _ ↦ ?_) fun x hx ↦ ?_
  · rw [Algebra.smul_def, Algebra.commutes]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hr)
  · have h : I.map (algebraMap R A) ≤ smulTopIdeal I := by
      refine Ideal.span_le.mpr ?_
      rintro - ⟨r, hr, rfl⟩
      change algebraMap R A r ∈ I • (⊤ : Submodule R A)
      rw [← mul_one (algebraMap R A r), ← Algebra.smul_def]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    exact h hx
theorem mem_map_algebraMap_iff {x : A} :
    x ∈ I.map (algebraMap R A) ↔ x ∈ I • (⊤ : Submodule R A) := by
  rw [smul_top_eq_restrictScalars_map, Submodule.restrictScalars_mem]
instance instIsTwoSidedMapAlgebraMap : (I.map (algebraMap R A)).IsTwoSided :=
  isTwoSided_span_of_subset_center (by rintro _ ⟨r, -, rfl⟩; exact Set.algebraMap_mem_center r)
theorem map_algebraMap_mul :
    (I * J).map (algebraMap R A) = I.map (algebraMap R A) * J.map (algebraMap R A) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (Ideal.mul_le.mpr fun r hr s hs ↦ ?_))
    (Ideal.mul_le.mpr fun x hx y hy ↦ ?_)
  · simpa [Ideal.mem_comap, map_mul] using
      Ideal.mul_mem_mul (Ideal.mem_map_of_mem (algebraMap R A) hr)
        (Ideal.mem_map_of_mem (algebraMap R A) hs)
  · rw [mem_map_algebraMap_iff] at hx hy ⊢
    rw [← Ideal.smul_eq_mul, Submodule.smul_assoc]
    refine Submodule.smul_induction_on hx (fun r hr a _ ↦ ?_) fun a b ha hb ↦ ?_
    · rw [smul_mul_assoc]
      exact Submodule.smul_mem_smul hr (mul_mem_smul_top J a hy)
    · rw [add_mul]
      exact Submodule.add_mem _ ha hb
theorem map_algebraMap_pow (n : ℕ) :
    (I ^ n).map (algebraMap R A) = (I.map (algebraMap R A)) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Ideal.map_top, Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih => rw [pow_succ, map_algebraMap_mul, ih, Submodule.pow_succ]
theorem pow_smul_top_eq_restrictScalars_map_pow (n : ℕ) :
    I ^ n • (⊤ : Submodule R A) =
      Submodule.restrictScalars R ((I.map (algebraMap R A)) ^ n) := by
  rw [smul_top_eq_restrictScalars_map, map_algebraMap_pow]
theorem span_pow_smul_top_eq_restrictScalars_span_image_pow (s : Set R) (n : ℕ) :
    Ideal.span s ^ n • (⊤ : Submodule R A) =
      Submodule.restrictScalars R (Ideal.span (algebraMap R A '' s) ^ n) := by
  rw [pow_smul_top_eq_restrictScalars_map_pow, Ideal.map_span]
end Semiring
section Ring
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
theorem mem_iInf_map_algebraMap_pow_iff [IsNoetherianRing R] [Module.Finite R A] (I : Ideal R)
    (x : A) :
    x ∈ ⨅ n : ℕ, (I.map (algebraMap R A)) ^ n ↔ ∃ r ∈ I, algebraMap R A r * x = x := by
  have hmem : x ∈ ⨅ n : ℕ, (I.map (algebraMap R A)) ^ n ↔
      x ∈ ⨅ n : ℕ, I ^ n • (⊤ : Submodule R A) := by
    simp only [Submodule.mem_iInf, pow_smul_top_eq_restrictScalars_map_pow,
      Submodule.restrictScalars_mem]
  rw [hmem, I.mem_iInf_smul_pow_eq_bot_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, r.2, by rwa [← Algebra.smul_def]⟩,
    fun ⟨r, hrI, hr⟩ ↦ ⟨⟨r, hrI⟩, by rwa [Algebra.smul_def]⟩⟩
theorem iInf_map_algebraMap_pow_eq_bot [IsNoetherianRing R] [Module.Finite R A] [NoZeroDivisors A]
    (I : Ideal R) (h : ∀ r ∈ I, algebraMap R A r ≠ 1) :
    ⨅ n : ℕ, (I.map (algebraMap R A)) ^ n = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨r, hrI, hr⟩ := (mem_iInf_map_algebraMap_pow_iff I x).mp hx
  have hzero : (algebraMap R A r - 1) * x = 0 := by rw [sub_mul, hr, one_mul, sub_self]
  rcases mul_eq_zero.mp hzero with hsub | hx0
  · exact absurd (sub_eq_zero.mp hsub) (h r hrI)
  · exact (Submodule.mem_bot A).mpr hx0
end Ring
end Ideal
end
end

-- TauCeti.Order.CompactlyGenerated
section
section
theorem OrderIso.isCompactElement {α β : Type*} [PartialOrder α] [PartialOrder β]
    (f : α ≃o β) {a : α} (ha : IsCompactElement a) : IsCompactElement (f a) := by
  intro s u hs hdir hlub hle
  obtain ⟨x, ⟨y, hy, rfl⟩, hay⟩ := ha (f.symm '' s) (f.symm u) (hs.image _)
    (hdir.mono_comp fun _ _ h ↦ f.symm.monotone h)
    (f.symm.isLUB_image'.mpr hlub) (f.le_symm_apply.mpr hle)
  exact ⟨y, hy, f.le_symm_apply.mp hay⟩
@[simp]
theorem OrderIso.isCompactElement_iff {α β : Type*} [PartialOrder α] [PartialOrder β]
    (f : α ≃o β) {a : α} : IsCompactElement (f a) ↔ IsCompactElement a :=
  ⟨fun h ↦ by simpa using f.symm.isCompactElement h, f.isCompactElement⟩
theorem iSupIndep.finite_ne_bot_of_isCompactElement {α ι : Type*} [CompleteLattice α]
    {a : ι → α} (ha : iSupIndep a)
    (hc : IsCompactElement (⨆ i, a i)) : {i | a i ≠ ⊥}.Finite := by
  obtain ⟨s, hs⟩ := IsCompactElement.exists_finset_of_le_iSup hc a le_rfl
  refine s.finite_toSet.subset fun i hi ↦ ?_
  by_contra his
  refine hi ((ha i).eq_bot_of_le ((le_iSup a i).trans (hs.trans (iSup₂_le fun j hj ↦ ?_))))
  exact le_iSup₂_of_le j (fun hji ↦ his (Finset.mem_coe.mpr (hji ▸ hj))) le_rfl
theorem iSupIndep.iSup₂_inf_iSup_eq_iSup₂ {α ι : Type*} [CompleteLattice α]
    [IsModularLattice α] [IsCompactlyGenerated α] {A B : ι → α}
    (hA : iSupIndep A) (hB : ∀ i, B i ≤ A i) (P : ι → Prop) :
    (⨆ (i) (_ : P i), A i) ⊓ ⨆ i, B i = ⨆ (i) (_ : P i), B i := by
  have hle : (⨆ (i) (_ : P i), B i) ≤ ⨆ (i) (_ : P i), A i := iSup₂_mono fun i _ ↦ hB i
  have hdisj : Disjoint (⨆ (i) (_ : P i), A i) (⨆ (i) (_ : ¬ P i), B i) := by
    have h₀ : Disjoint (⨆ (i) (_ : P i), A i) (⨆ (i) (_ : ¬ P i), A i) := by
      simpa only [Set.mem_ofPred_eq] using
        hA.disjoint_biSup_biSup (s := {i | P i}) (t := {i | ¬ P i})
          (Set.disjoint_left.2 fun i hi hi' ↦ hi' hi)
    exact h₀.mono_right (iSup₂_mono fun i _ ↦ hB i)
  rw [iSup_split B P, inf_comm, sup_inf_assoc_of_le _ hle, inf_comm, hdisj.eq_bot, sup_bot_eq]
theorem iSupIndep.iSup₂_inf_iSup₂_eq_iSup₂_and {α ι : Type*} [CompleteLattice α]
    [IsModularLattice α] [IsCompactlyGenerated α] {A : ι → α}
    (hA : iSupIndep A) (P Q : ι → Prop) :
    (⨆ (i) (_ : P i), A i) ⊓ (⨆ (i) (_ : Q i), A i) =
      ⨆ (i) (_ : P i ∧ Q i), A i := by
  classical
  have h := iSupIndep.iSup₂_inf_iSup_eq_iSup₂
    (A := A) (B := fun i ↦ if Q i then A i else ⊥) hA
    (fun i ↦ by split <;> simp_all) P
  simp only [iSup_ite, iSup_bot, sup_bot_eq] at h
  simpa only [iSup_and] using h
end
end

-- TauCeti.Algebra.Module.Submodule.Finite
section
section
theorem iSupIndep.finite_ne_bot_of_fg {R ι M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {A : ι → Submodule R M} (hAi : iSupIndep A) (hAf : (⨆ i, A i).FG) :
    {i | A i ≠ ⊥}.Finite :=
  hAi.finite_ne_bot_of_isCompactElement ((Submodule.fg_iff_compact _).mp hAf)
namespace TauCeti
instance instModuleFiniteToAddSubgroup {M : Type*} [AddCommGroup M] (p : Submodule ℤ M)
    [Module.Finite ℤ p] : Module.Finite ℤ p.toAddSubgroup :=
  inferInstanceAs (Module.Finite ℤ p)
end TauCeti
theorem Submodule.finite_iff_fg_restrictScalars {A R M : Type*} [Semiring A] [Semiring R]
    [AddCommMonoid M] [Module A M] [Module R M] [SMul A R] [IsScalarTower A R M]
    (N : Submodule R M) : Module.Finite A N ↔ (N.restrictScalars A).FG := by
  rw [← Module.Finite.iff_fg]
  let e := (N.restrictScalarsEquiv A).restrictScalars A
  exact ⟨fun _ ↦ .equiv e.symm, fun _ ↦ .equiv e⟩
theorem Module.Finite.of_restrictScalars_submodule_quotient
    {A R M : Type*} [Semiring A] [Ring R] [AddCommGroup M]
    [Module A M] [Module R M] [SMul A R] [IsScalarTower A R M]
    (N : Submodule R M) [Module.Finite A N] [Module.Finite A (M ⧸ N)] :
    Module.Finite A M := by
  have : Module.Finite A (N.restrictScalars A) :=
    Module.Finite.equiv ((N.restrictScalarsEquiv A).restrictScalars A).symm
  classical
  obtain ⟨s, hs⟩ := Module.finite_def.mp
    (inferInstance : Module.Finite A (M ⧸ N))
  choose lift hlift using N.mkQ_surjective
  let P := Submodule.span A (lift '' (s : Set (M ⧸ N)))
  have hP : P.map (N.mkQ.restrictScalars A) = ⊤ := by
    rw [Submodule.map_span, ← Set.image_comp]
    simpa only [Function.comp_def, LinearMap.restrictScalars_apply, hlift,
      Set.image_id'] using hs
  have htop : P ⊔ N.restrictScalars A = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    have hx : N.mkQ x ∈ P.map (N.mkQ.restrictScalars A) := by rw [hP]; trivial
    obtain ⟨y, hy, hyx⟩ := hx
    simp only [LinearMap.restrictScalars_apply] at hyx
    exact Submodule.mem_sup.mpr
      ⟨y, hy, x - y, (Submodule.Quotient.eq N).mp hyx.symm, add_sub_cancel _ _⟩
  refine ⟨?_⟩
  rw [← htop]
  exact (Submodule.fg_span (s.finite_toSet.image lift)).sup
    (Module.Finite.iff_fg.mp inferInstance)
end
end

-- TauCeti.RingTheory.Ideal.Quotient.Finite
section
section
namespace TauCeti
section Commutative
variable {A R : Type*} [CommSemiring A] [CommRing R] [Algebra A R]
theorem span_range_prod_quotient_span_pow_eq_top {s : Set R} (htop : Algebra.adjoin A s = ⊤)
    (n : ℕ) :
    Submodule.span A (Set.range fun f : (k : Fin n) × (Fin (k : ℕ) → s) =>
      Ideal.Quotient.mk (Ideal.span s ^ n) (∏ i, (f.2 i : R))) = ⊤ := by
  have key : ∀ y : R, Ideal.Quotient.mk (Ideal.span s ^ n) y ∈
      Submodule.span A (Set.range fun f : (k : Fin n) × (Fin (k : ℕ) → s) =>
        Ideal.Quotient.mk (Ideal.span s ^ n) (∏ i, (f.2 i : R))) := by
    intro y
    have hy : y ∈ Submodule.span A (Submonoid.closure s : Set R) := by
      rw [← Algebra.adjoin_eq_span, htop]; trivial
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hz
      rcases lt_or_ge l.length n with hlt | hge
      · exact Submodule.subset_span
          ⟨⟨⟨l.length, hlt⟩, fun i => ⟨l.get i, hl _ (List.get_mem l i)⟩⟩, by simp⟩
      · have hmem : l.prod ∈ Ideal.span s ^ n := by
          refine Ideal.pow_le_pow_right hge ?_
          have := Ideal.prod_mem_prod (s := (Finset.univ : Finset (Fin l.length)))
            (I := fun _ => Ideal.span s) (x := fun i => l.get i)
            (fun i _ => Ideal.subset_span (hl _ (List.get_mem l i)))
          simpa [Finset.prod_const, List.get_eq_getElem] using this
        simp [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
    | zero => simp
    | add a b ha hb iha ihb => simpa [map_add] using Submodule.add_mem _ iha ihb
    | smul c a _ ih =>
      have hsmul : Ideal.Quotient.mk (Ideal.span s ^ n) (c • a)
          = c • Ideal.Quotient.mk (Ideal.span s ^ n) a :=
        (Ideal.Quotient.mkₐ A (Ideal.span s ^ n)).toLinearMap.map_smul c a
      rw [hsmul]
      exact Submodule.smul_mem _ c ih
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact key y
theorem finite_quotient_span_pow_of_adjoin_eq_top {s : Set R} (hs : s.Finite)
    (htop : Algebra.adjoin A s = ⊤) (n : ℕ) :
    Module.Finite A (R ⧸ Ideal.span s ^ n) := by
  have : Finite s := hs.to_subtype
  exact Module.finite_def.mpr (Submodule.fg_def.mpr
    ⟨_, Set.finite_range _, span_range_prod_quotient_span_pow_eq_top htop n⟩)
end Commutative
section Noncommutative
variable {A R B : Type*} [CommSemiring A] [CommRing R] [Ring B] [Algebra A R] [Algebra A B]
  [Algebra R B] [IsScalarTower A R B]
theorem finite_quotient_of_map_algebraMap_le {I : Ideal R} {J : Ideal B}
    [J.IsTwoSided] [Module.Finite R (B ⧸ J)]
    (hIJ : I.map (algebraMap R B) ≤ J) (h : Module.Finite A (R ⧸ I)) :
    Module.Finite A (B ⧸ J) := by
  let _ : Algebra (R ⧸ I) (B ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp hIJ)
  have : IsScalarTower R (R ⧸ I) (B ⧸ J) := .of_algebraMap_eq' rfl
  have : Module.Finite (R ⧸ I) (B ⧸ J) := Module.Finite.of_restrictScalars_finite R _ _
  have : IsScalarTower A (R ⧸ I) (B ⧸ J) := .of_algebraMap_eq fun a ↦ by
    exact congrArg (Ideal.Quotient.mk J) (IsScalarTower.algebraMap_apply A R B a)
  exact Module.Finite.trans (R ⧸ I) (B ⧸ J)
theorem finite_quotient_pow_of_algebraMap_mem [Module.Finite R B] {s : Set R} (hs : s.Finite)
    (htop : Algebra.adjoin A s = ⊤) {J : Ideal B} [J.IsTwoSided]
    (hsJ : ∀ x ∈ s, algebraMap R B x ∈ J) (n : ℕ) :
    Module.Finite A (B ⧸ J ^ n) := by
  have hspan : (Ideal.span s).map (algebraMap R B) ≤ J := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro - ⟨x, hx, rfl⟩
    exact hsJ x hx
  refine finite_quotient_of_map_algebraMap_le ?_
    (finite_quotient_span_pow_of_adjoin_eq_top hs htop n)
  rw [Ideal.map_algebraMap_pow]
  exact Ideal.pow_right_mono hspan n
end Noncommutative
end TauCeti
open scoped TensorProduct
namespace Ideal
theorem finite_quotient_mul {A R : Type*} [CommSemiring A] [CommRing R] [Algebra A R]
    (I J : Ideal R) [Module.Finite R I] [Module.Finite A (R ⧸ I)]
    [Module.Finite A (R ⧸ J)] : Module.Finite A (R ⧸ I * J) := by
  let g : I →ₗ[R] R ⧸ I * J := (I * J).mkQ.comp I.subtype
  let N := LinearMap.range g
  have hN : N = Submodule.map (I * J).mkQ I := by
    dsimp only [N, g]
    rw [LinearMap.range_comp, Submodule.range_subtype]
  let eN : (R ⧸ J) ⊗[R] I ≃ₗ[R] N :=
    (TensorProduct.quotTensorEquivQuotSMul I J).trans
      ((Submodule.quotEquivOfEq _ _ (I.smul_top_eq_comap_mul J)).trans
        ((Submodule.quotEquivOfEq _ _ (by
          simp only [g, LinearMap.ker_comp, Submodule.ker_mkQ])).trans g.quotKerEquivRange))
  have : Module.Finite (R ⧸ J) ((R ⧸ J) ⊗[R] I) :=
    Module.Finite.base_change R (R ⧸ J) I
  have : Module.Finite A ((R ⧸ J) ⊗[R] I) :=
    Module.Finite.trans (R ⧸ J) ((R ⧸ J) ⊗[R] I)
  have : Module.Finite A N := Module.Finite.equiv (eN.restrictScalars A)
  have eQ : ((R ⧸ I * J) ⧸ N) ≃ₗ[R] R ⧸ I := by
    rw [hN]
    exact Submodule.quotientQuotientEquivQuotient (I * J) I Ideal.mul_le_left
  have : Module.Finite A ((R ⧸ I * J) ⧸ N) :=
    Module.Finite.equiv (eQ.restrictScalars A).symm
  exact Module.Finite.of_restrictScalars_submodule_quotient N
theorem fg_of_le_of_finite_quotient {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [IsNoetherianRing A] {I J : Ideal R} (hJ : J.FG) (hJI : J ≤ I) [Module.Finite A (R ⧸ J)] :
    I.FG := by
  have : IsNoetherian R (R ⧸ J) :=
    isNoetherian_of_tower A (isNoetherian_of_isNoetherianRing_of_finite A (R ⧸ J))
  refine Submodule.fg_of_fg_map_of_fg_inf_ker J.mkQ (IsNoetherian.noetherian _) ?_
  rwa [Submodule.ker_mkQ, inf_eq_right.mpr hJI]
end Ideal
end
end

-- TauCeti.RingTheory.Ideal.Quotient.Invertible
section
section
namespace Ideal
variable {R : Type*} [CommRing R]
theorem nonempty_quotient_comap_mul_linearEquiv_quotient (I J : Ideal R)
    [Module.Invertible R I]
    [Finite (MaximalSpectrum (R ⧸ J))] :
    Nonempty ((I ⧸ Submodule.comap I.subtype (I * J)) ≃ₗ[R] R ⧸ J) := by
  obtain ⟨e⟩ := Module.Invertible.nonempty_quotientEquiv I J
  exact ⟨(Submodule.quotEquivOfEq _ _ (I.smul_top_eq_comap_mul J).symm).trans e⟩
theorem finrank_quotient_mul (K : Type*) [Field K] [Algebra K R] (I J : Ideal R)
    [Module.Invertible R I] [Module.Finite K (R ⧸ I)] [Module.Finite K (R ⧸ J)] :
    Module.finrank K (R ⧸ I * J) =
      Module.finrank K (R ⧸ I) + Module.finrank K (R ⧸ J) := by
  let : IsArtinianRing (R ⧸ J) := IsArtinianRing.of_finite K (R ⧸ J)
  have : Module.Finite K (R ⧸ I * J) := I.finite_quotient_mul J
  obtain ⟨eI⟩ := nonempty_quotient_comap_mul_linearEquiv_quotient I J
  let p := (I * J).restrictScalars K
  let q := I.restrictScalars K
  let eTop (L : Submodule K R) :
      ((⊤ : Submodule K R) ⧸ L.submoduleOf ⊤) ≃ₗ[K] R ⧸ L :=
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofTop ⊤ rfl) (by
      rw [LinearEquiv.toLinearMap_ofTop, Submodule.submoduleOf,
        Submodule.map_comap_subtype, top_inf_eq])
  let eIJ := (eTop p).trans (Submodule.Quotient.restrictScalarsEquiv K (I * J))
  let eQ := (eTop q).trans (Submodule.Quotient.restrictScalarsEquiv K I)
  let eRestrict : q ≃ₗ[K] I := (I.restrictScalarsEquiv K).restrictScalars K
  have hsub : (p.submoduleOf q).map eRestrict.toLinearMap =
      (Submodule.comap I.subtype (I * J)).restrictScalars K := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext x
    rfl
  let eIK : (q ⧸ p.submoduleOf q) ≃ₗ[K] R ⧸ J :=
    (Submodule.Quotient.equiv _ _ eRestrict hsub).trans
      ((Submodule.Quotient.restrictScalarsEquiv K
        (Submodule.comap I.subtype (I * J))).trans (eI.restrictScalars K))
  have h := TauCeti.rank_quotient_submoduleOf_tower
    (p := p) (q := q) (r := ⊤) (by exact Ideal.mul_le_left) le_top
  rw [eIJ.rank_eq, eIK.rank_eq, eQ.rank_eq, add_comm] at h
  simpa only [← Module.finrank_eq_rank, ← Nat.cast_add, Nat.cast_inj] using h
end Ideal
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.ToClass
section
section
open Polynomial Module WeierstrassCurve.Affine
open scoped nonZeroDivisors Polynomial.Bivariate Pointwise
namespace WeierstrassCurve.Affine.Point
variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
private theorem finiteDimensional_quotient_of_ne_bot
    (I : Ideal W.CoordinateRing) (hI : I ≠ ⊥) :
    FiniteDimensional F (W.CoordinateRing ⧸ I) := by
  classical
  let hFin : ∀ i, Module.Finite F
      (F[X] ⧸ Ideal.span ({Ideal.smithCoeffs (CoordinateRing.basis W) I hI i} : Set F[X])) :=
    fun i => inferInstance
  exact Module.Finite.equiv
    (Ideal.quotientEquivDirectSum F (CoordinateRing.basis W) hI).symm
private noncomputable def coordinateRingDerivation {x y : F}
    (heval : W.polynomial.evalEval x y = 0) (d : F[X][Y] →ₗ[F] F)
    (hmul : ∀ p q : F[X][Y], d (p * q) = p.evalEval x y * d q + q.evalEval x y * d p)
    (hd : d W.polynomial = 0) :
    W.CoordinateRing →ₗ[F] F :=
  (Submodule.liftQ ((Ideal.span {W.polynomial} : Ideal F[X][Y]).restrictScalars F) d
    (by
      intro z hz
      obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      rw [LinearMap.mem_ker, hmul, hd, heval, mul_zero, zero_mul, add_zero])).comp
    (Submodule.Quotient.restrictScalarsEquiv F
      (Ideal.span {W.polynomial} : Ideal F[X][Y])).symm.toLinearMap
@[simp] private theorem coordinateRingDerivation_mk {x y : F}
    (heval : W.polynomial.evalEval x y = 0) (d : F[X][Y] →ₗ[F] F)
    (hmul : ∀ p q : F[X][Y], d (p * q) = p.evalEval x y * d q + q.evalEval x y * d p)
    (hd : d W.polynomial = 0) (p : F[X][Y]) :
    coordinateRingDerivation heval d hmul hd (CoordinateRing.mk W p) = d p :=
  (rfl)
private theorem coordinateRingDerivation_mul_mem_eq_zero {x y : F}
    (heval : W.polynomial.evalEval x y = 0) (d : F[X][Y] →ₗ[F] F)
    (hmul : ∀ p q : F[X][Y], d (p * q) = p.evalEval x y * d q + q.evalEval x y * d p)
    (hd : d W.polynomial = 0) (a b : CoordinateRing.XYIdeal W x (C y)) :
    coordinateRingDerivation heval d hmul hd (a * b : W.CoordinateRing) = 0 := by
  have heq : W.Equation x y := by simpa only [Equation] using heval
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (a : W.CoordinateRing)
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (b : W.CoordinateRing)
  have hpa : p.evalEval x y = 0 := by
    exact (CoordinateRing.mk_mem_XYIdeal_iff heq p).mp (hp.symm ▸ a.2)
  have hqb : q.evalEval x y = 0 := by
    exact (CoordinateRing.mk_mem_XYIdeal_iff heq q).mp (hq.symm ▸ b.2)
  rw [← hp, ← hq, ← map_mul, coordinateRingDerivation_mk, hmul, hpa, hqb,
    zero_mul, zero_mul, add_zero]
private noncomputable def cotangentFunctional {x y : F}
    (heval : W.polynomial.evalEval x y = 0) (d : F[X][Y] →ₗ[F] F)
    (hmul : ∀ p q : F[X][Y], d (p * q) = p.evalEval x y * d q + q.evalEval x y * d p)
    (hd : d W.polynomial = 0) :
    (CoordinateRing.XYIdeal W x (C y)).Cotangent →ₗ[F] F :=
  Ideal.Cotangent.lift
    ((coordinateRingDerivation heval d hmul hd).comp
      ((CoordinateRing.XYIdeal W x (C y)).subtype.restrictScalars F))
    (coordinateRingDerivation_mul_mem_eq_zero heval d hmul hd)
private theorem cotangentFunctional_toCotangent {x y : F}
    (heval : W.polynomial.evalEval x y = 0) (d : F[X][Y] →ₗ[F] F)
    (hmul : ∀ p q : F[X][Y], d (p * q) = p.evalEval x y * d q + q.evalEval x y * d p)
    (hd : d W.polynomial = 0) (p : F[X][Y])
    (hp : CoordinateRing.mk W p ∈ CoordinateRing.XYIdeal W x (C y)) :
    cotangentFunctional heval d hmul hd
      ((CoordinateRing.XYIdeal W x (C y)).toCotangent ⟨CoordinateRing.mk W p, hp⟩) = d p :=
  (Ideal.Cotangent.lift_toCotangent _ _ _).trans
    (coordinateRingDerivation_mk heval d hmul hd p)
private noncomputable def cotangentXYIdealEquiv {x y : F} (heq : W.Equation x y)
    (hunit : IsUnit (CoordinateRing.XYIdeal W x (C y) :
      FractionalIdeal W.CoordinateRing⁰ W.FunctionField)) :
    (CoordinateRing.XYIdeal W x (C y)).Cotangent ≃ₗ[F] F := by
  have hfd : FiniteDimensional F (W.CoordinateRing ⧸ CoordinateRing.XYIdeal W x (C y)) :=
    (CoordinateRing.quotientXYIdealEquiv heq).toLinearEquiv.symm.finiteDimensional
  let : Module.Invertible W.CoordinateRing (CoordinateRing.XYIdeal W x (C y)) :=
    Ideal.moduleInvertible_of_isUnit_fractionalIdeal _ hunit
  let : IsArtinianRing (W.CoordinateRing ⧸ CoordinateRing.XYIdeal W x (C y)) :=
    IsArtinianRing.of_finite F _
  let e := (Ideal.nonempty_quotient_comap_mul_linearEquiv_quotient
    (CoordinateRing.XYIdeal W x (C y)) (CoordinateRing.XYIdeal W x (C y))).some
  exact (((Submodule.quotEquivOfEq _ _ (Ideal.smul_top_eq_comap_mul
      (CoordinateRing.XYIdeal W x (C y)) (CoordinateRing.XYIdeal W x (C y)))).trans
      e).restrictScalars F).trans
    (CoordinateRing.quotientXYIdealEquiv heq).toLinearEquiv
private theorem exists_surjective_cotangentProd_of_singular {x y : F}
    (heval : W.polynomial.evalEval x y = 0)
    (hsX : W.polynomialX.evalEval x y = 0) (hsY : W.polynomialY.evalEval x y = 0) :
    ∃ δ : (CoordinateRing.XYIdeal W x (C y)).Cotangent →ₗ[F] F × F, Function.Surjective δ := by
  let evalY : F[X][Y] →ₗ[F] F[X] := (Polynomial.leval (C y)).restrictScalars F
  let evalX : F[X] →ₗ[F] F := Polynomial.leval x
  let dX : F[X][Y] →ₗ[F] F := evalX.comp (Polynomial.derivative.comp evalY)
  let dY : F[X][Y] →ₗ[F] F :=
    evalX.comp (evalY.comp (Polynomial.derivative.restrictScalars F))
  have hdX_apply (p : F[X][Y]) : dX p = (p.eval (C y)).derivative.eval x := rfl
  have hdY_apply (p : F[X][Y]) : dY p = (p.derivative.eval (C y)).eval x := rfl
  have hWX : dX W.polynomial = 0 := by
    rw [hdX_apply, W.derivative_eval_polynomial]
    simpa using hsX
  have hWY : dY W.polynomial = 0 := by
    rw [hdY_apply, W.derivative_polynomial]
    simpa only [evalEval] using hsY
  have hdX_mul (p q : F[X][Y]) :
      dX (p * q) = p.evalEval x y * dX q + q.evalEval x y * dX p := by
    simp only [hdX_apply, evalEval, Polynomial.eval_mul, Polynomial.derivative_mul,
      Polynomial.eval_add]
    ring
  have hdY_mul (p q : F[X][Y]) :
      dY (p * q) = p.evalEval x y * dY q + q.evalEval x y * dY p := by
    simp only [hdY_apply, evalEval, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul]
    ring
  have hdX_X : dX (C (X - C x)) = 1 := by rw [hdX_apply]; simp
  have hdX_Y : dX (Y - C (C y)) = 0 := by rw [hdX_apply]; simp
  have hdY_X : dY (C (X - C x)) = 0 := by rw [hdY_apply]; simp
  have hdY_Y : dY (Y - C (C y)) = 1 := by rw [hdY_apply]; simp
  have hXmem : CoordinateRing.mk W (C (X - C x)) ∈ CoordinateRing.XYIdeal W x (C y) := by
    rw [← CoordinateRing.XClass]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hYmem : CoordinateRing.mk W (Y - C (C y)) ∈ CoordinateRing.XYIdeal W x (C y) := by
    rw [← CoordinateRing.YClass]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  refine ⟨(cotangentFunctional heval dX hdX_mul hWX).prod
    (cotangentFunctional heval dY hdY_mul hWY), ?_⟩
  have hXX := (cotangentFunctional_toCotangent heval dX hdX_mul hWX _ hXmem).trans hdX_X
  have hXY := (cotangentFunctional_toCotangent heval dY hdY_mul hWY _ hXmem).trans hdY_X
  have hYX := (cotangentFunctional_toCotangent heval dX hdX_mul hWX _ hYmem).trans hdX_Y
  have hYY := (cotangentFunctional_toCotangent heval dY hdY_mul hWY _ hYmem).trans hdY_Y
  rintro ⟨a, b⟩
  refine ⟨a • (CoordinateRing.XYIdeal W x (C y)).toCotangent ⟨_, hXmem⟩ +
    b • (CoordinateRing.XYIdeal W x (C y)).toCotangent ⟨_, hYmem⟩, ?_⟩
  simp only [LinearMap.prod_apply, Function.prod_apply, map_add, map_smul, hXX, hXY, hYX, hYY]
  simp
private theorem nonsingular_of_isUnit_XYIdeal {x y : F} (heq : W.Equation x y)
    (hunit : IsUnit (CoordinateRing.XYIdeal W x (C y) :
      FractionalIdeal W.CoordinateRing⁰ W.FunctionField)) :
    W.Nonsingular x y := by
  rw [Nonsingular, and_iff_right heq]
  have heval : W.polynomial.evalEval x y = 0 := by simpa only [Equation] using heq
  by_contra hs
  push Not at hs
  obtain ⟨δ, hδsurj⟩ := exists_surjective_cotangentProd_of_singular heval hs.1 hs.2
  have hcot : Module.Finite F (CoordinateRing.XYIdeal W x (C y)).Cotangent :=
    (cotangentXYIdealEquiv heq hunit).symm.finiteDimensional
  have hfin : Module.finrank F (CoordinateRing.XYIdeal W x (C y)).Cotangent = 1 :=
    (cotangentXYIdealEquiv heq hunit).finrank_eq.trans (Module.finrank_self F)
  have hprod : Module.finrank F (F × F) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hle := LinearMap.finrank_le_finrank_of_surjective hδsurj
  rw [hprod, hfin] at hle
  omega
private noncomputable def basisCombMap (W : WeierstrassCurve.Affine F) (a b : ℕ) :
    (Polynomial.degreeLT F a × Polynomial.degreeLT F b) →ₗ[F] W.CoordinateRing :=
  LinearMap.coprod
    (((LinearMap.toSpanSingleton F[X] W.CoordinateRing 1).restrictScalars F).comp
      (Polynomial.degreeLT F a).subtype)
    (((LinearMap.toSpanSingleton F[X] W.CoordinateRing (CoordinateRing.basis W 1)).restrictScalars
      F).comp (Polynomial.degreeLT F b).subtype)
private theorem natDegree_norm_basisComb_le {p q : F[X]} {da db : ℕ}
    (hp : p.degree < (da : ℕ)) (hq : q.degree < (db : ℕ)) :
    (Algebra.norm F[X]
      (p • (1 : W.CoordinateRing) + q • CoordinateRing.basis W 1)).natDegree ≤
        max (2 * (da - 1)) (2 * db + 1) := by
  rw [CoordinateRing.basis_one, Polynomial.natDegree_le_iff_degree_le,
    CoordinateRing.degree_norm_smul_basis]
  have hmax : ((max (2 * (da - 1)) (2 * db + 1) : ℕ) : WithBot ℕ) =
      max ((2 * (da - 1) : ℕ) : WithBot ℕ) ((2 * db + 1 : ℕ) : WithBot ℕ) := rfl
  rw [hmax]
  have hbound {r : F[X]} {n c d : ℕ} (hr : r.degree < (n : ℕ))
      (hle : ∀ k < n, 2 * k + c ≤ d) : 2 • r.degree + c ≤ (d : ℕ) := by
    by_cases h0 : r = 0
    · simp [h0]
    · have hdeg := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hr
      rw [Polynomial.degree_eq_natDegree h0, nsmul_eq_mul]
      norm_cast
      exact hle _ hdeg
  apply max_le_max
  · simpa only [Nat.cast_zero, add_zero] using hbound (c := 0) hp (by omega)
  · exact hbound (c := 3) hq (by omega)
private theorem basisCombMap_ne_zero {a b : ℕ}
    (pq : Polynomial.degreeLT F a × Polynomial.degreeLT F b) (h : pq ≠ 0) :
    basisCombMap W a b pq ≠ 0 := by
  intro hz
  apply h
  rw [basisCombMap] at hz
  rw [CoordinateRing.basis_one] at hz
  obtain ⟨hp, hq⟩ := CoordinateRing.smul_basis_eq_zero hz
  exact Prod.ext (Subtype.ext hp) (Subtype.ext hq)
private theorem exists_mem_norm_natDegree_le
    (I : Ideal W.CoordinateRing) (hI : I ≠ ⊥) :
    ∃ a ∈ I, a ≠ 0 ∧
      (Algebra.norm F[X] a).natDegree ≤ Module.finrank F (W.CoordinateRing ⧸ I) + 1 := by
  classical
  set R := W.CoordinateRing
  set ℓ := Module.finrank F (R ⧸ I) with hℓ
  have : FiniteDimensional F (R ⧸ I) := finiteDimensional_quotient_of_ne_bot _ hI
  let da := (ℓ + 1) / 2 + 1
  let db := ℓ / 2
  set ψ : (Polynomial.degreeLT F da × Polynomial.degreeLT F db) →ₗ[F] (R ⧸ I) :=
    ((Submodule.mkQ I).restrictScalars F).comp (basisCombMap W da db) with hψ
  have hdimdom :
      Module.finrank F (Polynomial.degreeLT F da × Polynomial.degreeLT F db) = da + db := by
    rw [Module.finrank_prod, (Polynomial.degreeLTEquiv F da).finrank_eq,
      (Polynomial.degreeLTEquiv F db).finrank_eq, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
  have hdomℓ :
      Module.finrank F (Polynomial.degreeLT F da × Polynomial.degreeLT F db) = ℓ + 1 := by
    rw [hdimdom]
    dsimp [da, db]
    omega
  have hrn : Module.finrank F (LinearMap.range ψ) + Module.finrank F (LinearMap.ker ψ) =
      Module.finrank F (Polynomial.degreeLT F da × Polynomial.degreeLT F db) :=
    ψ.finrank_range_add_finrank_ker
  have hrange_le : Module.finrank F (LinearMap.range ψ) ≤ ℓ :=
    le_trans (Submodule.finrank_le _) (le_of_eq hℓ.symm)
  have hker_pos : 0 < Module.finrank F (LinearMap.ker ψ) := by omega
  have : Nontrivial (LinearMap.ker ψ) := Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨z, hz⟩ := exists_ne (0 : LinearMap.ker ψ)
  set pq := (z : Polynomial.degreeLT F da × Polynomial.degreeLT F db) with hpq
  have hpq_ne : pq ≠ 0 := fun h => hz (Subtype.ext h)
  refine ⟨basisCombMap W da db pq, ?_, basisCombMap_ne_zero pq hpq_ne, ?_⟩
  · have hz0 : ψ pq = 0 := z.2
    rw [hψ, LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hz0
    exact hz0
  · obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := pq
    rw [Polynomial.mem_degreeLT] at hp hq
    have hbound := natDegree_norm_basisComb_le (W := W) hp hq
    rw [basisCombMap]
    refine le_trans hbound ?_
    dsimp [da, db]
    omega
private theorem exists_codimLEOne_inv_integral
    (I : Ideal W.CoordinateRing)
    (hIunit : IsUnit (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)) :
    ∃ (J : Ideal W.CoordinateRing)
      (hJunit : IsUnit (J : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)),
      Module.finrank F (W.CoordinateRing ⧸ J) ≤ 1 ∧
        ClassGroup.mk W.FunctionField hJunit.unit =
          (ClassGroup.mk W.FunctionField hIunit.unit)⁻¹ := by
  have hIne : I ≠ ⊥ := by
    intro h
    apply hIunit.ne_zero
    simp [h]
  obtain ⟨a, ha_mem, ha, hbound⟩ := exists_mem_norm_natDegree_le (F := F) I hIne
  obtain ⟨J, hJunit, hJne, hJ⟩ :=
    Ideal.exists_isUnit_span_singleton_eq_mul I hIunit (mem_nonZeroDivisors_of_ne_zero ha) ha_mem
  have haK : algebraMap W.CoordinateRing W.FunctionField a ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective W.CoordinateRing W.FunctionField).ne ha
  refine ⟨J, hJunit, ?_, ?_⟩
  ·
    have hdim : Module.finrank F (W.CoordinateRing ⧸ Ideal.span {a}) =
        Module.finrank F (W.CoordinateRing ⧸ I) +
          Module.finrank F (W.CoordinateRing ⧸ J) := by
      rw [hJ]
      have : Module.Finite F (W.CoordinateRing ⧸ I) :=
        finiteDimensional_quotient_of_ne_bot _ hIne
      have : Module.Finite F (W.CoordinateRing ⧸ J) :=
        finiteDimensional_quotient_of_ne_bot _ hJne
      let : Module.Invertible W.CoordinateRing I :=
        I.moduleInvertible_of_isUnit_fractionalIdeal hIunit
      exact Ideal.finrank_quotient_mul F I J
    have hnorm : Module.finrank F (W.CoordinateRing ⧸ Ideal.span {a}) =
        (Algebra.norm F[X] a).natDegree :=
      finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) ha
    omega
  · rw [eq_inv_iff_mul_eq_one, ← map_mul, ClassGroup.mk_eq_one_iff]
    refine ⟨Units.mk0 _ haK, ?_⟩
    rw [Units.val_mul, hJunit.unit_spec, hIunit.unit_spec,
      ← FractionalIdeal.coeIdeal_mul, mul_comm J I, ← hJ,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeToSubmodule_spanSingleton]
    simp
private theorem exists_codimLEOne_inv
    (U : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ) :
    ∃ (J : Ideal W.CoordinateRing)
      (hJunit : IsUnit (J : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)),
      Module.finrank F (W.CoordinateRing ⧸ J) ≤ 1 ∧
        ClassGroup.mk W.FunctionField hJunit.unit =
          (ClassGroup.mk W.FunctionField U)⁻¹ := by
  let hIunit : IsUnit (U.1.num :
      FractionalIdeal W.CoordinateRing⁰ W.FunctionField) :=
    FractionalIdeal.isUnit_num_iff.mpr U.isUnit
  obtain ⟨J, hJunit, hfin, hclass⟩ :=
    exists_codimLEOne_inv_integral (F := F) U.1.num hIunit
  refine ⟨J, hJunit, hfin, ?_⟩
  rwa [ClassGroup.mk_num U] at hclass
private theorem mk_eq_one_of_finrank_quotient_eq_zero
    (I : Ideal W.CoordinateRing)
    (hIunit : IsUnit (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField))
    (hfin : Module.finrank F (W.CoordinateRing ⧸ I) = 0) :
    ClassGroup.mk W.FunctionField hIunit.unit = 1 := by
  have : FiniteDimensional F (W.CoordinateRing ⧸ I) :=
    finiteDimensional_quotient_of_ne_bot _ (by
      intro h
      apply hIunit.ne_zero
      simp [h])
  have hsub : Subsingleton (W.CoordinateRing ⧸ I) := Module.finrank_zero_iff.mp hfin
  have htop : I = ⊤ := by
    rw [Ideal.Quotient.subsingleton_iff] at hsub
    exact hsub
  rw [ClassGroup.mk_eq_one_iff]
  refine ⟨1, ?_⟩
  rw [hIunit.unit_spec, htop, FractionalIdeal.coeIdeal_top, FractionalIdeal.coeToSubmodule_one,
    Submodule.one_eq_span]
private theorem mk_eq_mk_XYIdeal'_of_finrank_quotient_eq_one
    (I : Ideal W.CoordinateRing)
    (hIunit : IsUnit (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField))
    (hfin : Module.finrank F (W.CoordinateRing ⧸ I) = 1) :
    ∃ (x y : F) (h : W.Nonsingular x y),
      ClassGroup.mk W.FunctionField hIunit.unit =
        ClassGroup.mk W.FunctionField (CoordinateRing.XYIdeal' h) := by
  obtain ⟨x, y, heq, hxy⟩ :=
    WeierstrassCurve.Affine.CoordinateRing.finrank_quotient_eq_one_iff.mp hfin
  have hXYunit : IsUnit (CoordinateRing.XYIdeal W x (C y) :
      FractionalIdeal W.CoordinateRing⁰ W.FunctionField) := hxy ▸ hIunit
  have hns : W.Nonsingular x y := nonsingular_of_isUnit_XYIdeal heq hXYunit
  refine ⟨x, y, hns, ?_⟩
  congr 1
  apply Units.ext
  rw [hIunit.unit_spec, CoordinateRing.XYIdeal'_eq hns, hxy]
section DecidableEq
variable [DecidableEq F]
theorem toClass_surjective_iff :
    Function.Surjective (toClass (W := W)) ↔ ∀ g : ClassGroup W.CoordinateRing,
      g = 1 ∨ ∃ (x y : F) (h : W.Nonsingular x y),
        g = ClassGroup.mk W.FunctionField (CoordinateRing.XYIdeal' (W := W) h) := by
  constructor
  · intro hsurj g
    obtain ⟨P, hP⟩ := hsurj (Additive.ofMul g)
    cases P with
    | zero =>
        left
        rw [← zero_def, toClass_zero] at hP
        exact (Additive.ofMul.injective hP).symm
    | some x y h =>
        right
        refine ⟨x, y, h, ?_⟩
        rw [toClass_some] at hP
        exact (Additive.ofMul.injective hP).symm
  · intro hrep c
    obtain hg | ⟨x, y, h, hg⟩ := hrep (Additive.toMul c)
    ·
      exact ⟨0, by rw [toClass_zero, ← ofMul_toMul c, hg, ofMul_one]⟩
    · refine ⟨some x y h, ?_⟩
      rw [toClass_some, ← ofMul_toMul c, hg]
      rfl
theorem toClass_surjective : Function.Surjective (toClass (W := W)) := by
  rw [toClass_surjective_iff]
  intro g
  refine ClassGroup.induction W.FunctionField (x := g) ?_
  intro U
  obtain ⟨J, hJunit, hfin, hclass⟩ := exists_codimLEOne_inv (F := F) U⁻¹
  rw [map_inv, inv_inv] at hclass
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfin with hzero | hone
  · left
    have htrivial := mk_eq_one_of_finrank_quotient_eq_zero J hJunit hzero
    exact hclass.symm.trans htrivial
  · right
    obtain ⟨x, y, hns, hpoint⟩ :=
      mk_eq_mk_XYIdeal'_of_finrank_quotient_eq_one J hJunit hone
    exact ⟨x, y, hns, hclass.symm.trans hpoint⟩
noncomputable def toClassEquiv :
    W.Point ≃+ Additive (ClassGroup W.CoordinateRing) :=
  AddEquiv.ofBijective toClass ⟨toClass_injective, toClass_surjective⟩
@[simp]
theorem toClassEquiv_apply (P : W.Point) : toClassEquiv P = toClass P :=
  by
    unfold toClassEquiv
    exact AddEquiv.ofBijective_apply toClass _ P
theorem toClass_some_eq_ofMul_mk0 [IsDedekindDomain W.CoordinateRing] {x y : F}
    (h : W.Nonsingular x y) :
    toClass (some x y h) = Additive.ofMul (ClassGroup.mk0
      ⟨_, mem_nonZeroDivisors_of_ne_zero (CoordinateRing.XYIdeal_ne_bot x (C y))⟩) := by
  have hI : CoordinateRing.XYIdeal W x (C y) ∈ (Ideal W.CoordinateRing)⁰ :=
    mem_nonZeroDivisors_of_ne_zero (CoordinateRing.XYIdeal_ne_bot x (C y))
  have hmk :
      ClassGroup.mk W.FunctionField (CoordinateRing.XYIdeal' h) = ClassGroup.mk0 ⟨_, hI⟩ := by
    rw [← ClassGroup.mk_mk0 W.FunctionField]
    congr 1
    exact Units.ext ((CoordinateRing.XYIdeal'_eq h).trans
      (FractionalIdeal.coe_mk0 W.FunctionField ⟨_, hI⟩).symm)
  rw [toClass_some, hmk]
  rfl
end DecidableEq
end WeierstrassCurve.Affine.Point
end
end
