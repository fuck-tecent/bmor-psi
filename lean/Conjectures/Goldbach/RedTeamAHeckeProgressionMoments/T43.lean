import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.FractionalIdeal.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.GroupTheory.Complement
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T42

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Ordinary
section
section
open TauCeti.Isogeny
namespace WeierstrassCurve
variable {F : Type*} [Field F] {W : WeierstrassCurve F} [W.IsElliptic]
variable [Finite F] {p : ℕ} [ExpChar F p]
theorem exists_zsmul_mem_adjoin_ofIsogeny_frobeniusIsogeny_of_isOrdinary (hW : W.IsOrdinary p) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ f : Hom W.toAffine W.toAffine,
      N • f ∈ Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)} := by
  set π := Hom.ofIsogeny (frobeniusIsogeny W.toAffine)
  set a := QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) π 1
  set v : Hom W.toAffine W.toAffine := 2 • π - a • 1 with hv_def
  have hv : v.dual = -v := Hom.dual_two_nsmul_sub_polar_smul_one π
  have hv₀ : v ≠ 0 := by
    intro h
    have hli := (linearIndependent_one_ofIsogeny_frobeniusIsogeny_iff W.toAffine).2 fun h' ↦
      not_isSupersingular.2 hW <|
        isSupersingular_of_ofIsogeny_frobeniusIsogeny_mem_range_intCast p W h'
    have := LinearIndependent.pair_iff.1 hli (-a) 2 (by
      rw [← h, hv_def, two_zsmul, two_nsmul, neg_smul]; abel)
    omega
  refine ⟨4 * v.degree,
    mul_ne_zero four_ne_zero (Nat.cast_ne_zero.2 ((v.degree_eq_zero_iff).not.2 hv₀)), fun f ↦ ?_⟩
  set t := QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f 1
  set u : Hom W.toAffine W.toAffine := 2 • f - t • 1 with hu_def
  have hu : u.dual = -u := Hom.dual_two_nsmul_sub_polar_smul_one f
  have huv : u * v = v * u := mul_comm_of_isOrdinary hW u v
  have h2 := Hom.mul_self_eq_neg_degree_of_dual_eq_neg (x := u + v)
    (by rw [Hom.dual_add, hu, hv, neg_add])
  rw [add_mul, mul_add, mul_add, ← huv, Hom.mul_self_eq_neg_degree_of_dual_eq_neg hu,
    Hom.mul_self_eq_neg_degree_of_dual_eq_neg hv] at h2
  set e : ℤ := u.degree + v.degree - (u + v).degree
  have he : 2 • (u * v) = e • 1 := by
    rw [two_nsmul, sub_smul, add_smul]
    linear_combination (norm := abel_nf) h2
  have key : (2 * (v.degree : ℤ)) • u = -(e • v) := by
    have h3 := congrArg (· * v) he
    simp only [smul_mul_assoc, mul_assoc, Hom.mul_self_eq_neg_degree_of_dual_eq_neg hv, mul_neg,
      mul_smul_comm, mul_one, one_mul] at h3
    rw [← h3, smul_neg, neg_neg, mul_smul, two_zsmul, two_nsmul]
  have hf : (4 * (v.degree : ℤ)) • f = (2 * v.degree * t) • 1 - e • v := by
    rw [sub_eq_add_neg, ← key, hu_def]
    module
  rw [hf]
  have hπ : π ∈ Algebra.adjoin ℤ {π} := Algebra.subset_adjoin rfl
  exact sub_mem (zsmul_mem (one_mem _) _) (zsmul_mem (sub_mem (nsmul_mem hπ 2)
    (zsmul_mem (one_mem _) _)) _)
private theorem exists_injective_linearMap_toSubmodule_adjoin (hW : W.IsOrdinary p) :
    ∃ g : Hom W.toAffine W.toAffine →ₗ[ℤ]
      Subalgebra.toSubmodule (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)}),
      Function.Injective g := by
  obtain ⟨N, hN, h⟩ := exists_zsmul_mem_adjoin_ofIsogeny_frobeniusIsogeny_of_isOrdinary hW
  exact ⟨(N • LinearMap.id).codRestrict _ h, fun f f' hff' ↦
    smul_right_injective _ hN (congrArg Subtype.val hff')⟩
theorem module_finite_hom_of_isOrdinary (hW : W.IsOrdinary p) :
    Module.Finite ℤ (Hom W.toAffine W.toAffine) := by
  obtain ⟨g, hg⟩ := exists_injective_linearMap_toSubmodule_adjoin hW
  have : Module.Finite ℤ (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)})) := by
    rw [toSubmodule_adjoin_ofIsogeny_frobeniusIsogeny]
    exact Module.Finite.span_of_finite ℤ (Set.toFinite _)
  exact Module.Finite.of_injective g hg
theorem finiteIndex_adjoin_ofIsogeny_frobeniusIsogeny_of_isOrdinary (hW : W.IsOrdinary p) :
    (Subalgebra.toSubmodule (Algebra.adjoin ℤ
      {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)})).toAddSubgroup.FiniteIndex := by
  have := module_finite_hom_of_isOrdinary hW
  obtain ⟨N, hN, h⟩ := exists_zsmul_mem_adjoin_ofIsogeny_frobeniusIsogeny_of_isOrdinary hW
  have := Module.finite_of_fg_torsion _ fun x : _ ⧸ Subalgebra.toSubmodule
      (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)}) ↦
    Submodule.Quotient.induction_on _ x fun f ↦
      ⟨⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩, (Submodule.Quotient.mk_eq_zero _).2 (h f)⟩
  exact @AddSubgroup.finiteIndex_of_finite_quotient _ _ _ this
theorem finrank_hom_of_isOrdinary (hW : W.IsOrdinary p) :
    Module.finrank ℤ (Hom W.toAffine W.toAffine) = 2 := by
  have := module_finite_hom_of_isOrdinary hW
  have h2 := finrank_adjoin_ofIsogeny_frobeniusIsogeny_of_isOrdinary p W hW
  rw [← Subalgebra.finrank_toSubmodule] at h2
  obtain ⟨g, hg⟩ := exists_injective_linearMap_toSubmodule_adjoin hW
  exact le_antisymm (h2 ▸ LinearMap.finrank_le_finrank_of_injective hg)
    (h2 ▸ Submodule.finrank_le _)
end WeierstrassCurve
end
end

-- TauCeti.NumberTheory.NumberField.Global.Orders.Basic
section
section
noncomputable section
open NumberField
open scoped nonZeroDivisors
section
namespace TauCeti.GlobalNumberFields
end TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields
universe u
structure TauCeti.GlobalNumberFields.NumberFieldOrder (K : Type u) [Field K] [NumberField K] where
  toSubalgebra : Subalgebra ℤ K
  finite : Module.Finite ℤ toSubalgebra
  spans : Submodule.span ℚ (toSubalgebra : Set K) = ⊤
section
namespace TauCeti.GlobalNumberFields.NumberFieldOrder
end TauCeti.GlobalNumberFields.NumberFieldOrder
open TauCeti.GlobalNumberFields.NumberFieldOrder
section FractionRing
variable (R : Type*) (K : Type u) [CommRing R] [IsDomain R] [Field K] [NumberField K]
variable [Module.Finite ℤ R] [Algebra R K] [IsFractionRing R K]
def TauCeti.GlobalNumberFields.NumberFieldOrder.ofIsFractionRing : NumberFieldOrder K where
  toSubalgebra := (IsScalarTower.toAlgHom ℤ R K).range
  finite := Module.Finite.of_surjective
    (IsScalarTower.toAlgHom ℤ R K).rangeRestrict.toLinearMap
    (AlgHom.rangeRestrict_surjective _)
  spans := by
    have : CharZero R := (algebraMap R K).charZero
    have hspan := span_eq_top_localization_localization ℚ ℤ⁰ K
      (Submodule.span_univ : Submodule.span ℤ (Set.univ : Set R) = ⊤)
    simpa only [Set.image_univ, AlgHom.coe_range, IsScalarTower.coe_toAlgHom'] using hspan
theorem TauCeti.GlobalNumberFields.NumberFieldOrder.mem_ofIsFractionRing {x : K} :
    x ∈ (ofIsFractionRing R K).toSubalgebra ↔ ∃ r : R, algebraMap R K r = x :=
  (Iff.rfl)
def TauCeti.GlobalNumberFields.NumberFieldOrder.ofIsFractionRingEquiv : R ≃+* (ofIsFractionRing R K).toSubalgebra :=
  (AlgEquiv.ofInjective (IsScalarTower.toAlgHom ℤ R K) (IsFractionRing.injective R K)).toRingEquiv
@[simp]
theorem TauCeti.GlobalNumberFields.NumberFieldOrder.coe_ofIsFractionRingEquiv (r : R) :
    (ofIsFractionRingEquiv R K r : K) = algebraMap R K r :=
  (rfl)
end FractionRing
variable {K : Type u} [Field K] [NumberField K]
instance TauCeti.GlobalNumberFields.NumberFieldOrder.orderFinite (O0 : NumberFieldOrder K) : Module.Finite ℤ O0.toSubalgebra := O0.finite
theorem TauCeti.GlobalNumberFields.NumberFieldOrder.ext {O O' : NumberFieldOrder K} (h : O.toSubalgebra = O'.toSubalgebra) : O = O' := by
  cases O
  cases O'
  cases h
  rfl
theorem TauCeti.GlobalNumberFields.NumberFieldOrder.isIntegral (O : NumberFieldOrder K) (x : O.toSubalgebra) :
    IsIntegral ℤ (x : K) :=
  (IsIntegral.of_finite ℤ x).map O.toSubalgebra.val
theorem TauCeti.GlobalNumberFields.NumberFieldOrder.le_ringOfIntegers (O : NumberFieldOrder K) :
    O.toSubalgebra ≤ integralClosure ℤ K := fun x hx => by
  exact (O.isIntegral ⟨x, hx⟩)
def TauCeti.GlobalNumberFields.NumberFieldOrder.toRingOfIntegers (O : NumberFieldOrder K) : Subalgebra ℤ (𝓞 K) :=
  O.toSubalgebra.comap (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
@[simp]
theorem TauCeti.GlobalNumberFields.NumberFieldOrder.mem_toRingOfIntegers (O : NumberFieldOrder K) {x : 𝓞 K} :
    x ∈ O.toRingOfIntegers ↔ (x : K) ∈ O.toSubalgebra :=
  Iff.rfl
def TauCeti.GlobalNumberFields.NumberFieldOrder.toRingOfIntegersEquiv (O : NumberFieldOrder K) : O.toRingOfIntegers ≃+* O.toSubalgebra where
  toFun x := ⟨((x : 𝓞 K) : K), x.2⟩
  invFun y := ⟨⟨y, O.le_ringOfIntegers y.2⟩, O.mem_toRingOfIntegers.mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
@[simp]
theorem TauCeti.GlobalNumberFields.NumberFieldOrder.coe_toRingOfIntegersEquiv (O : NumberFieldOrder K) (x : O.toRingOfIntegers) :
    (O.toRingOfIntegersEquiv x : K) = ((x : 𝓞 K) : K) :=
  (rfl)
@[simp]
theorem TauCeti.GlobalNumberFields.NumberFieldOrder.coe_toRingOfIntegersEquiv_symm (O : NumberFieldOrder K) (y : O.toSubalgebra) :
    (((O.toRingOfIntegersEquiv.symm y : O.toRingOfIntegers) : 𝓞 K) : K) = y :=
  (rfl)
@[simp]
theorem TauCeti.GlobalNumberFields.NumberFieldOrder.toRingOfIntegers_le_toRingOfIntegers_iff {O O' : NumberFieldOrder K} :
    O.toRingOfIntegers ≤ O'.toRingOfIntegers ↔ O.toSubalgebra ≤ O'.toSubalgebra :=
  ⟨fun h x hx ↦ O'.mem_toRingOfIntegers (x := ⟨x, O.le_ringOfIntegers hx⟩) |>.mp
    (h (O.mem_toRingOfIntegers.mpr hx)), fun h _ hx ↦ h hx⟩
theorem TauCeti.GlobalNumberFields.NumberFieldOrder.toRingOfIntegers_injective :
    Function.Injective (toRingOfIntegers : NumberFieldOrder K → Subalgebra ℤ (𝓞 K)) :=
  fun _ _ h ↦ ext (le_antisymm (toRingOfIntegers_le_toRingOfIntegers_iff.mp h.le)
    (toRingOfIntegers_le_toRingOfIntegers_iff.mp h.ge))
theorem TauCeti.GlobalNumberFields.NumberFieldOrder.toSubalgebra_ne_top (O : NumberFieldOrder K) : O.toSubalgebra ≠ ⊤ := by
  intro h
  have : Algebra.IsIntegral ℤ K := ⟨fun x => O.isIntegral ⟨x, by rw [h]; exact Algebra.mem_top⟩⟩
  exact Int.not_isField
    ((Algebra.IsIntegral.isField_iff_isField (algebraMap ℤ K).injective_int).mpr
      (Field.toIsField K))
private theorem TauCeti.GlobalNumberFields.NumberFieldOrder.exists_order_div (O : NumberFieldOrder K) (z : K) :
    ∃ a b : O.toSubalgebra, (b : K) ≠ 0 ∧ z = (a : K) / (b : K) := by
  have hz : z ∈ Submodule.span ℚ (O.toSubalgebra : Set K) := by
    rw [O.spans]
    exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem x hx =>
      exact ⟨⟨x, hx⟩, 1, one_ne_zero, by simp⟩
  | zero =>
      exact ⟨0, 1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨a, b, hb, hxab⟩ := hx
      obtain ⟨c, d, hd, hycd⟩ := hy
      refine ⟨a * d + c * b, b * d, mul_ne_zero hb hd, ?_⟩
      push_cast
      rw [hxab, hycd]
      field_simp
  | smul q x _ hx =>
      obtain ⟨a, b, hb, hxab⟩ := hx
      obtain ⟨m, n, hn, hq⟩ := IsFractionRing.div_surjective ℤ q
      have hnK : algebraMap ℤ K n ≠ 0 := by
        simpa using (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hn) : (n : K) ≠ 0)
      refine ⟨algebraMap ℤ O.toSubalgebra m * a,
        algebraMap ℤ O.toSubalgebra n * b, mul_ne_zero hnK hb, ?_⟩
      push_cast
      rw [Algebra.smul_def, hxab, ← hq]
      rw [map_div₀ (algebraMap ℚ K), ← IsScalarTower.algebraMap_apply ℤ ℚ K m,
        ← IsScalarTower.algebraMap_apply ℤ ℚ K n]
      field_simp
instance TauCeti.GlobalNumberFields.NumberFieldOrder.isFractionRing (O : NumberFieldOrder K) : IsFractionRing O.toSubalgebra K :=
  IsFractionRing.of_field O.toSubalgebra K fun z => by
    obtain ⟨a, b, _, hz⟩ := O.exists_order_div z
    exact ⟨a, b, hz⟩
section
variable {O : NumberFieldOrder K}
theorem TauCeti.GlobalNumberFields.NumberFieldOrder.mem_coeIdeal_map_toRingOfIntegersEquiv {I : Ideal O.toRingOfIntegers} {y : K} :
    y ∈ ((I.map O.toRingOfIntegersEquiv : Ideal O.toSubalgebra) :
        FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) ↔
      ∃ x ∈ I, ((x : 𝓞 K) : K) = y := by
  rw [FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_of_equiv _ a).mp ha
    exact ⟨x, hx, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, Ideal.mem_map_of_mem _ hx, by simp⟩
theorem Ideal.restrictScalars_coeIdeal_map_toRingOfIntegersEquiv_mul_one
    (I : Ideal O.toRingOfIntegers) :
    (((I.map O.toRingOfIntegersEquiv : Ideal O.toSubalgebra) :
        FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) :
          Submodule O.toSubalgebra K).restrictScalars ℤ *
        (1 : Submodule (𝓞 K) K).restrictScalars ℤ =
      (((I.map (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).restrictScalars ℤ := by
  set i := (((I.map O.toRingOfIntegersEquiv : Ideal O.toSubalgebra) :
    FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) :
      Submodule O.toSubalgebra K).restrictScalars ℤ
  have hspan : (((I.map (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) : Ideal (𝓞 K)) :
      FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) = Submodule.span (𝓞 K) (i : Set K) := by
    rw [FractionalIdeal.coeToSubmodule_coeIdeal, Ideal.map, IsLocalization.coeSubmodule_span,
      Set.image_image]
    congr 1
    ext y
    exact mem_coeIdeal_map_toRingOfIntegersEquiv.symm
  rw [hspan, ← Submodule.span_smul_of_span_eq_top (R := ℤ) Submodule.span_univ]
  conv_lhs => rw [← Submodule.span_eq i,
    ← Submodule.span_eq ((1 : Submodule (𝓞 K) K).restrictScalars ℤ), Submodule.span_mul_span]
  congr 1
  ext y
  simp only [Set.mem_mul, Set.mem_smul, Set.mem_univ, true_and, SetLike.mem_coe,
    Submodule.restrictScalars_mem, Submodule.mem_one]
  constructor
  · rintro ⟨x, hx, _, ⟨r, rfl⟩, rfl⟩
    exact ⟨r, x, hx, by rw [Algebra.smul_def, mul_comm]⟩
  · rintro ⟨r, x, hx, rfl⟩
    exact ⟨x, hx, _, ⟨r, rfl⟩, by rw [Algebra.smul_def, mul_comm]⟩
end
end
def TauCeti.GlobalNumberFields.maximalNumberFieldOrder (K : Type u) [Field K] [NumberField K] : NumberFieldOrder K where
  toSubalgebra := integralClosure ℤ K
  finite := inferInstanceAs (Module.Finite ℤ (𝓞 K))
  spans := by
    apply top_unique
    rw [← (integralBasis K).span_eq]
    exact Submodule.span_mono fun x hx => by
      obtain ⟨i, rfl⟩ := hx
      rw [integralBasis_apply]
      exact (RingOfIntegers.basis K i).property
@[simp]
theorem TauCeti.GlobalNumberFields.maximalNumberFieldOrder_toSubalgebra
    (K : Type u) [Field K] [NumberField K] :
    (maximalNumberFieldOrder K).toSubalgebra = integralClosure ℤ K := (rfl)
end
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.EndomorphismField
section
section
noncomputable section
open TauCeti.Isogeny
open scoped nonZeroDivisors
namespace TauCeti
variable {F : Type*} [Field F] {p : ℕ} [ExpChar F p]
variable {W : WeierstrassCurve F} [W.IsElliptic]
namespace OrdinaryEnd
variable (hW : W.IsOrdinary p)
variable [Finite F]
instance : Module.Finite ℤ (OrdinaryEnd hW) := by
  have := WeierstrassCurve.module_finite_hom_of_isOrdinary hW
  exact Module.Finite.equiv (ringEquiv hW).symm.toAddEquiv.toIntLinearEquiv
@[simp]
theorem finrank_eq_two : Module.finrank ℤ (OrdinaryEnd hW) = 2 :=
  ((ringEquiv hW).toAddEquiv.toIntLinearEquiv.finrank_eq).trans
    (WeierstrassCurve.finrank_hom_of_isOrdinary hW)
def FractionField : Type _ := FractionRing (OrdinaryEnd hW)
instance : Field (FractionField hW) :=
  inferInstanceAs (Field (FractionRing (OrdinaryEnd hW)))
instance : CharZero (FractionField hW) :=
  inferInstanceAs (CharZero (FractionRing (OrdinaryEnd hW)))
instance : Algebra (OrdinaryEnd hW) (FractionField hW) :=
  inferInstanceAs (Algebra (OrdinaryEnd hW) (FractionRing (OrdinaryEnd hW)))
instance : IsFractionRing (OrdinaryEnd hW) (FractionField hW) :=
  inferInstanceAs (IsFractionRing (OrdinaryEnd hW) (FractionRing (OrdinaryEnd hW)))
@[simp]
theorem finrank_fractionField_eq_two : Module.finrank ℚ (FractionField hW) = 2 := by
  rw [IsFractionRing.finrank_eq ℤ ℚ (OrdinaryEnd hW) (FractionField hW), finrank_eq_two]
instance : NumberField (FractionField hW) where
  to_charZero := inferInstance
  to_finiteDimensional :=
    Module.finite_of_finrank_pos (by rw [finrank_fractionField_eq_two]; norm_num)
instance : Algebra.IsQuadraticExtension ℚ (FractionField hW) := ⟨finrank_fractionField_eq_two hW⟩
def order : GlobalNumberFields.NumberFieldOrder (FractionField hW) :=
  GlobalNumberFields.NumberFieldOrder.ofIsFractionRing (OrdinaryEnd hW) (FractionField hW)
theorem mem_order {x : FractionField hW} :
    x ∈ (order hW).toSubalgebra ↔ ∃ f : OrdinaryEnd hW, algebraMap _ _ f = x :=
  GlobalNumberFields.NumberFieldOrder.mem_ofIsFractionRing _ _
@[simp]
theorem algebraMap_mem_order (f : OrdinaryEnd hW) :
    algebraMap (OrdinaryEnd hW) (FractionField hW) f ∈ (order hW).toSubalgebra :=
  (mem_order hW).mpr ⟨f, rfl⟩
def orderEquiv : OrdinaryEnd hW ≃+* (order hW).toSubalgebra :=
  GlobalNumberFields.NumberFieldOrder.ofIsFractionRingEquiv _ _
@[simp]
theorem coe_orderEquiv (f : OrdinaryEnd hW) :
    (orderEquiv hW f : FractionField hW) = algebraMap (OrdinaryEnd hW) (FractionField hW) f :=
  GlobalNumberFields.NumberFieldOrder.coe_ofIsFractionRingEquiv _ _ f
def toFractionField : Hom W.toAffine W.toAffine →+* FractionField hW :=
  (algebraMap (OrdinaryEnd hW) (FractionField hW)).comp (ringEquiv hW).symm.toRingHom
omit [Finite F] in
@[simp]
theorem toFractionField_apply (f : Hom W.toAffine W.toAffine) :
    toFractionField hW f =
      algebraMap (OrdinaryEnd hW) (FractionField hW) ((ringEquiv hW).symm f) :=
  (rfl)
def frobenius : FractionField hW :=
  toFractionField hW (Hom.ofIsogeny (frobeniusIsogeny W.toAffine))
theorem frobenius_def : frobenius hW =
    toFractionField hW (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)) :=
  (rfl)
@[simp]
theorem frobenius_mem_order : frobenius hW ∈ (order hW).toSubalgebra :=
  (mem_order hW).mpr ⟨_, by rw [frobenius_def, toFractionField_apply]⟩
theorem adjoin_frobenius_le_order :
    Algebra.adjoin ℤ {frobenius hW} ≤ (order hW).toSubalgebra :=
  Algebra.adjoin_le (Set.singleton_subset_iff.mpr (frobenius_mem_order hW))
private theorem algebraMap_mem_adjoin_frobenius (f : OrdinaryEnd hW) :
    algebraMap (OrdinaryEnd hW) (FractionField hW) f ∈
      IntermediateField.adjoin ℚ {frobenius hW} := by
  obtain ⟨N, hN, h⟩ :=
    WeierstrassCurve.exists_zsmul_mem_adjoin_ofIsogeny_frobeniusIsogeny_of_isOrdinary hW
  have hf := h (ringEquiv hW f)
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_adjoin_ofIsogeny_frobeniusIsogeny,
    Submodule.mem_span_pair] at hf
  obtain ⟨a, b, hab⟩ := hf
  have key := congrArg (toFractionField hW) hab
  simp only [map_add, map_zsmul, map_one, ← frobenius_def] at key
  have key' : (N : FractionField hW) * algebraMap (OrdinaryEnd hW) (FractionField hW) f =
      a + b * frobenius hW := by
    simpa only [toFractionField_apply, RingEquiv.symm_apply_apply, zsmul_eq_mul, mul_one]
      using key.symm
  let L := IntermediateField.adjoin ℚ {frobenius hW}
  have hπ : frobenius hW ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hN' : (N : FractionField hW) ≠ 0 := Int.cast_ne_zero.mpr hN
  have hf' : algebraMap (OrdinaryEnd hW) (FractionField hW) f =
      ((N : FractionField hW)⁻¹) * (a + b * frobenius hW) := by
    rw [← key', inv_mul_cancel_left₀ hN']
  rw [hf']
  exact L.mul_mem (L.inv_mem (L.intCast_mem N))
    (L.add_mem (L.intCast_mem a) (L.mul_mem (L.intCast_mem b) hπ))
@[simp]
theorem adjoin_frobenius_eq_top :
    IntermediateField.adjoin ℚ {frobenius hW} = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (OrdinaryEnd hW) x
  exact (IntermediateField.adjoin ℚ {frobenius hW}).div_mem
    (algebraMap_mem_adjoin_frobenius hW a) (algebraMap_mem_adjoin_frobenius hW b)
@[simp]
theorem natDegree_minpoly_frobenius : (minpoly ℚ (frobenius hW)).natDegree = 2 := by
  have h := IntermediateField.adjoin.finrank
    (Algebra.IsIntegral.isIntegral (R := ℚ) (frobenius hW))
  rw [adjoin_frobenius_eq_top, IntermediateField.finrank_top', finrank_fractionField_eq_two] at h
  exact h.symm
theorem frobenius_sq_sub_frobeniusTrace_mul_add_card_eq_zero :
    frobenius hW ^ 2 - W.frobeniusTrace * frobenius hW + Nat.card F = 0 := by
  have h := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W.toAffine
  rw [← Hom.mul_def, ← Hom.one_def] at h
  have key := congrArg (toFractionField hW) h
  simp only [map_mul, map_sub, map_zsmul, map_nsmul, map_one, ← frobenius_def] at key
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, ← pow_two] at key
  linear_combination key
theorem minpoly_frobenius :
    minpoly ℚ (frobenius hW) =
      Polynomial.X ^ 2 - Polynomial.C (W.frobeniusTrace : ℚ) * Polynomial.X +
        Polynomial.C (Nat.card F : ℚ) := by
  let P : Polynomial ℚ := Polynomial.X ^ 2 -
    Polynomial.C (W.frobeniusTrace : ℚ) * Polynomial.X + Polynomial.C (Nat.card F : ℚ)
  have hmonic : P.Monic := by
    dsimp only [P]
    monicity <;> norm_num
  have hdeg : P.natDegree = 2 := by
    dsimp only [P]
    compute_degree!
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) (frobenius hW))) hmonic
  · apply minpoly.dvd
    simpa [P] using frobenius_sq_sub_frobeniusTrace_mul_add_card_eq_zero hW
  · rw [hdeg, natDegree_minpoly_frobenius]
instance : NumberField.IsTotallyComplex (FractionField hW) where
  isComplex v := by
    apply NumberField.InfinitePlace.not_isReal_iff_isComplex.mp
    intro hv
    let φ := NumberField.InfinitePlace.embedding_of_isReal hv
    have hφ := congrArg φ (frobenius_sq_sub_frobeniusTrace_mul_add_card_eq_zero hW)
    simp only [map_add, map_sub, map_pow, map_mul, map_intCast, map_natCast, map_zero] at hφ
    have hH : (W.frobeniusTrace : ℝ) ^ 2 ≤ 4 * (Nat.card F : ℝ) := by
      exact_mod_cast W.frobeniusTrace_sq_le_four_mul_card
    have he : φ (frobenius hW) = (W.frobeniusTrace : ℝ) / 2 := by
      nlinarith [sq_nonneg (2 * φ (frobenius hW) - (W.frobeniusTrace : ℝ))]
    have hrat : frobenius hW =
        algebraMap ℚ (FractionField hW) ((W.frobeniusTrace : ℚ) / 2) := by
      apply φ.injective
      rw [RingHom.map_rat_algebraMap]
      simpa only [map_div₀, map_intCast, map_ofNat] using he
    have hdeg := natDegree_minpoly_frobenius hW
    rw [hrat, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C] at hdeg
    omega
end OrdinaryEnd
end TauCeti
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Coordinates
section
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate WithZero
section
namespace TauCeti
end TauCeti
open TauCeti
variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F) [W.IsElliptic]
  (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]
noncomputable local instance TauCeti.instOffiniteAt1039L6 (X0 : Type*) [Finite X0] : Fintype X0 := Fintype.ofFinite X0
noncomputable def WeierstrassCurve.Affine.veluX : W.FunctionField :=
  ∑ Q : Φ, (translation W Q (genericX W) -
    algebraMap F W.FunctionField (Point.xCoord (Q : (W⁄F).toAffine.Point)))
noncomputable def WeierstrassCurve.Affine.veluY : W.FunctionField :=
  ∑ Q : Φ, (translation W Q (genericY W) -
    algebraMap F W.FunctionField (Point.yCoord (Q : (W⁄F).toAffine.Point)))
theorem WeierstrassCurve.Affine.veluX_def :
    veluX W Φ = (∑ Q : Φ, translation W Q (genericX W)) -
      algebraMap F W.FunctionField (∑ Q : Φ, Point.xCoord (Q : (W⁄F).toAffine.Point)) := by
  simp only [veluX, Finset.sum_sub_distrib, map_sum]
theorem WeierstrassCurve.Affine.veluY_def :
    veluY W Φ = (∑ Q : Φ, translation W Q (genericY W)) -
      algebraMap F W.FunctionField (∑ Q : Φ, Point.yCoord (Q : (W⁄F).toAffine.Point)) := by
  simp only [veluY, Finset.sum_sub_distrib, map_sum]
@[simp]
theorem WeierstrassCurve.Affine.translation_veluX (P : Φ) :
    translation W P (veluX W Φ) = veluX W Φ := by
  rw [veluX_def, map_sub, translation_sum, AlgEquiv.commutes]
@[simp]
theorem WeierstrassCurve.Affine.translation_veluY (P : Φ) :
    translation W P (veluY W Φ) = veluY W Φ := by
  rw [veluY_def, map_sub, translation_sum, AlgEquiv.commutes]
@[simp]
theorem WeierstrassCurve.Affine.veluX_mem_translationFixedField :
    veluX W Φ ∈ translationFixedField W Φ := by
  rw [mem_translationFixedField_iff]
  exact fun P hP ↦ translation_veluX W Φ ⟨P, hP⟩
@[simp]
theorem WeierstrassCurve.Affine.veluY_mem_translationFixedField :
    veluY W Φ ∈ translationFixedField W Φ := by
  rw [mem_translationFixedField_iff]
  exact fun P hP ↦ translation_veluY W Φ ⟨P, hP⟩
private theorem TauCeti.valuation_normalized_sum (r : W.CoordinateRing) (c : F)
    (hr : 1 < W.infinityPlace (algebraMap W.CoordinateRing W.FunctionField r)) :
    W.infinityPlace ((∑ Q : Φ,
      translation W Q (algebraMap W.CoordinateRing W.FunctionField r)) -
        algebraMap F W.FunctionField c) =
      W.infinityPlace (algebraMap W.CoordinateRing W.FunctionField r) := by
  classical
  have hsum : W.infinityPlace (∑ Q : Φ,
      translation W Q (algebraMap W.CoordinateRing W.FunctionField r)) =
      W.infinityPlace (algebraMap W.CoordinateRing W.FunctionField r) := by
    have hzero : translation W (0 : Φ) (algebraMap W.CoordinateRing W.FunctionField r) =
        algebraMap W.CoordinateRing W.FunctionField r := by simp
    have h := W.infinityPlace.map_sum_eq_of_lt (f := fun Q : Φ ↦
      translation W Q (algebraMap W.CoordinateRing W.FunctionField r))
      (Finset.mem_univ (0 : Φ)) (fun Q hQ ↦ ?_)
    · simpa only [hzero] using h
    · rw [hzero]
      have hQ0 : Q ≠ 0 := by simpa using (Finset.mem_sdiff.mp hQ).2
      exact (valuation_translation_le_one W (by
        intro h; exact hQ0 (Subtype.ext h)) r).trans_lt hr
  rw [Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one W.infinityPlace c) (hsum ▸ hr)), hsum]
@[simp]
theorem WeierstrassCurve.Affine.infinityPlace_veluX :
    W.infinityPlace (veluX W Φ) = WithZero.exp (2 : ℤ) := by
  rw [veluX_def, genericX_def, valuation_normalized_sum]
  · exact infinityPlace.X W
  · simpa only [← genericX_def, genericX_eq_algebraMap] using W.one_lt_infinityPlace_X
@[simp]
theorem WeierstrassCurve.Affine.infinityPlace_veluY :
    W.infinityPlace (veluY W Φ) = WithZero.exp (3 : ℤ) := by
  rw [veluY_def, genericY_def, valuation_normalized_sum]
  · exact infinityPlace.mk_Y W
  · rw [infinityPlace.mk_Y W, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
@[simp]
theorem WeierstrassCurve.Affine.veluX_ne_zero : veluX W Φ ≠ 0 := by
  intro h
  have hv := infinityPlace_veluX W Φ
  rw [h, map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm
@[simp]
theorem WeierstrassCurve.Affine.veluY_ne_zero : veluY W Φ ≠ 0 := by
  intro h
  have hv := infinityPlace_veluY W Φ
  rw [h, map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm
@[simp]
theorem WeierstrassCurve.Affine.ord_infinity_veluX :
    (Place.infinity W).ord (veluX W Φ) = -2 := by
  rw [(Place.infinity W).ord_eq_iff_valuation_eq_exp_neg (veluX_ne_zero W Φ)]
  simp
@[simp]
theorem WeierstrassCurve.Affine.ord_infinity_veluY :
    (Place.infinity W).ord (veluY W Φ) = -3 := by
  rw [(Place.infinity W).ord_eq_iff_valuation_eq_exp_neg (veluY_ne_zero W Φ)]
  simp
theorem WeierstrassCurve.Affine.transcendental_veluX :
    Transcendental F (veluX W Φ) :=
  (Place.infinity W).transcendental_of_ord_ne_zero (by simp)
theorem WeierstrassCurve.Affine.transcendental_veluY :
    Transcendental F (veluY W Φ) :=
  (Place.infinity W).transcendental_of_ord_ne_zero (by simp)
theorem WeierstrassCurve.Affine.ord_translation_infinity_veluX (Q : Φ) :
    (translation W Q • Place.infinity W).ord (veluX W Φ) = -2 := by
  rw [Place.ord_smul, ← AlgEquiv.aut_inv, ← translation_neg]
  simpa only [AddSubgroup.coe_neg] using
    congrArg (Place.infinity W).ord (translation_veluX W Φ (-Q)) |>.trans
      (ord_infinity_veluX W Φ)
theorem WeierstrassCurve.Affine.ord_translation_infinity_veluY (Q : Φ) :
    (translation W Q • Place.infinity W).ord (veluY W Φ) = -3 := by
  rw [Place.ord_smul, ← AlgEquiv.aut_inv, ← translation_neg]
  simpa only [AddSubgroup.coe_neg] using
    congrArg (Place.infinity W).ord (translation_veluY W Φ (-Q)) |>.trans
      (ord_infinity_veluY W Φ)
private theorem TauCeti.valuation_normalized_sum_le_one (r : W.CoordinateRing) (c : F)
    (P : Place F W.FunctionField)
    (hP : ∀ Q : Φ, P ≠ translation W Q • Place.infinity W) :
    P.valuation ((∑ Q : Φ,
      translation W Q (algebraMap W.CoordinateRing W.FunctionField r)) -
        algebraMap F W.FunctionField c) ≤ 1 := by
  apply P.valuation.map_sub_le _ (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)
  apply P.valuation.map_sum_le
  intro Q _
  have hQ : (translation W Q)⁻¹ • P ≠ Place.infinity W :=
    fun h ↦ hP Q (inv_smul_eq_iff.mp h)
  simpa only [Place.valuation_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm] using
    Place.valuation_algebraMap_le_one_of_ne_infinity hQ r
theorem WeierstrassCurve.Affine.valuation_veluX_le_one
    (P : Place F W.FunctionField)
    (hP : ∀ Q : Φ, P ≠ translation W Q • Place.infinity W) :
    P.valuation (veluX W Φ) ≤ 1 := by
  rw [veluX_def, genericX_def]
  exact valuation_normalized_sum_le_one W Φ _ _ P hP
theorem WeierstrassCurve.Affine.valuation_veluY_le_one
    (P : Place F W.FunctionField)
    (hP : ∀ Q : Φ, P ≠ translation W Q • Place.infinity W) :
    P.valuation (veluY W Φ) ≤ 1 := by
  rw [veluY_def, genericY_def]
  exact valuation_normalized_sum_le_one W Φ _ _ P hP
@[simp]
theorem WeierstrassCurve.Affine.one_lt_valuation_veluX_iff
    (P : Place F W.FunctionField) :
    1 < P.valuation (veluX W Φ) ↔ ∃ Q : Φ, P = translation W Q • Place.infinity W := by
  classical
  refine ⟨fun h ↦ by
    by_contra hn
    exact h.not_ge (valuation_veluX_le_one W Φ P (by simpa using hn)), ?_⟩
  rintro ⟨Q, rfl⟩
  rw [Place.valuation_eq_exp_neg_ord _ (veluX_ne_zero W Φ),
    ord_translation_infinity_veluX, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num
@[simp]
theorem WeierstrassCurve.Affine.one_lt_valuation_veluY_iff
    (P : Place F W.FunctionField) :
    1 < P.valuation (veluY W Φ) ↔ ∃ Q : Φ, P = translation W Q • Place.infinity W := by
  classical
  refine ⟨fun h ↦ by
    by_contra hn
    exact h.not_ge (valuation_veluY_le_one W Φ P (by simpa using hn)), ?_⟩
  rintro ⟨Q, rfl⟩
  rw [Place.valuation_eq_exp_neg_ord _ (veluY_ne_zero W Φ),
    ord_translation_infinity_veluY, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Automorphism
section
section
open TauCeti TauCeti.Isogeny WeierstrassCurve
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F]
section Automorphism
open MulAction
variable (W : Affine F)
variable [W.IsElliptic]
variable [DecidableEq F]
@[simp]
theorem translation_smul_infinity (P : W.Point) :
    translation W (Point.equivBaseChangeSelf W P) • Place.infinity W =
      (pointEquivDegreeOnePlace W (-P)).1 := by
  rw [← coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def,
    translation_smul_pointEquivDegreeOnePlace, zero_sub]
theorem translation_smul_infinity_injective :
    Function.Injective fun P : (W⁄F).toAffine.Point ↦ translation W P • Place.infinity W := by
  intro P Q h
  obtain ⟨P, rfl⟩ := (Point.equivBaseChangeSelf W).surjective P
  obtain ⟨Q, rfl⟩ := (Point.equivBaseChangeSelf W).surjective Q
  simp only [translation_smul_infinity] at h
  exact congrArg (Point.equivBaseChangeSelf W)
    (neg_injective ((pointEquivDegreeOnePlace W).injective (Subtype.ext h)))
end Automorphism
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.FixedField
section
section
open scoped IntermediateField
section
namespace TauCeti
end TauCeti
open TauCeti
open WeierstrassCurve WeierstrassCurve.Affine AlgebraicGeometry
variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F) [W.IsElliptic]
  (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]
noncomputable local instance TauCeti.instOffiniteAt1042L6 (X0 : Type*) [Finite X0] : Fintype X0 := Fintype.ofFinite X0
private theorem TauCeti.poles_eq_sum {z : W.FunctionField} (hz : z ≠ 0) (n : ℕ)
    (hord : ∀ Q : Φ, (translation W Q • Place.infinity W).ord z = -(n : ℤ))
    (hreg : ∀ P : Place F W.FunctionField,
      (∀ Q : Φ, P ≠ translation W Q • Place.infinity W) → P.valuation z ≤ 1) :
    Divisor.poles W.isFunctionField (Units.mk0 z hz) =
      (n : ℤ) • ∑ Q : Φ, WeilDivisor.ofPoint (translation W Q • Place.infinity W) := by
  classical
  rw [← Finset.sum_image fun _ _ _ _ h ↦
    Subtype.ext (translation_smul_infinity_injective W h)]
  apply WeilDivisor.ext
  intro P
  rw [Divisor.coeff_poles, Units.val_mk0, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_sum_ofPoint]
  split_ifs with hP
  · obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hP
    rw [hord]
    omega
  · have hp : ∀ Q : Φ, P ≠ translation W Q • Place.infinity W := by
      simpa only [Finset.mem_image, Finset.mem_univ, true_and, not_exists,
        eq_comm] using hP
    have := P.mem_integers_iff_ord_nonneg.mp (P.mem_integers_iff.mpr (hreg P hp))
    omega
@[simp]
theorem WeierstrassCurve.Affine.poles_veluX :
    Divisor.poles W.isFunctionField (Units.mk0 (veluX W Φ) (veluX_ne_zero W Φ)) =
      (2 : ℤ) • ∑ Q : Φ, WeilDivisor.ofPoint (translation W Q • Place.infinity W) :=
  poles_eq_sum W Φ (veluX_ne_zero W Φ) 2
    (ord_translation_infinity_veluX W Φ) (valuation_veluX_le_one W Φ)
@[simp]
theorem WeierstrassCurve.Affine.poles_veluY :
    Divisor.poles W.isFunctionField (Units.mk0 (veluY W Φ) (veluY_ne_zero W Φ)) =
      (3 : ℤ) • ∑ Q : Φ, WeilDivisor.ofPoint (translation W Q • Place.infinity W) :=
  poles_eq_sum W Φ (veluY_ne_zero W Φ) 3
    (ord_translation_infinity_veluY W Φ) (valuation_veluY_le_one W Φ)
private theorem TauCeti.finrank_eq_mul_card {z : W.FunctionField} (hz : Transcendental F z) (n : ℕ)
    (hpoles : Divisor.poles W.isFunctionField (Units.mk0 z hz.ne_zero) =
      (n : ℤ) • ∑ Q : Φ, WeilDivisor.ofPoint (translation W Q • Place.infinity W)) :
    Module.finrank F⟮z⟯ W.FunctionField = n * Nat.card Φ := by
  have h := Divisor.degree_poles W.isFunctionField (Units.mk0 z hz.ne_zero) hz
  rw [hpoles, Divisor.degree_zsmul, map_sum] at h
  simp only [Divisor.degree_ofPoint, Place.degree_smul, Place.degree_infinity,
    Nat.cast_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Units.val_mk0, ← Nat.card_eq_fintype_card] at h
  exact_mod_cast h.symm
@[simp]
theorem WeierstrassCurve.Affine.finrank_adjoin_veluX :
    Module.finrank F⟮veluX W Φ⟯ W.FunctionField = 2 * Nat.card Φ :=
  finrank_eq_mul_card W Φ (transcendental_veluX W Φ) 2 (poles_veluX W Φ)
@[simp]
theorem WeierstrassCurve.Affine.finrank_adjoin_veluY :
    Module.finrank F⟮veluY W Φ⟯ W.FunctionField = 3 * Nat.card Φ :=
  finrank_eq_mul_card W Φ (transcendental_veluY W Φ) 3 (poles_veluY W Φ)
@[simp]
theorem WeierstrassCurve.Affine.adjoin_veluX_veluY_eq_translationFixedField :
    F⟮veluX W Φ, veluY W Φ⟯ = translationFixedField W Φ := by
  let L := F⟮veluX W Φ, veluY W Φ⟯
  have hx : F⟮veluX W Φ⟯ ≤ L := IntermediateField.adjoin_simple_le_iff.mpr
    (IntermediateField.mem_adjoin_pair_left F _ _)
  have hy : F⟮veluY W Φ⟯ ≤ L := IntermediateField.adjoin_simple_le_iff.mpr
    (IntermediateField.mem_adjoin_pair_right F _ _)
  have hL : L ≤ translationFixedField W Φ := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact veluX_mem_translationFixedField W Φ
    · exact veluY_mem_translationFixedField W Φ
  have hdvd_x := IntermediateField.finrank_dvd_of_le_left hx
  have hdvd_y := IntermediateField.finrank_dvd_of_le_left hy
  rw [finrank_adjoin_veluX] at hdvd_x
  rw [finrank_adjoin_veluY] at hdvd_y
  have hdvd : Module.finrank L W.FunctionField ∣ Nat.card Φ := by
    convert Nat.dvd_sub hdvd_y hdvd_x using 1; omega
  have := Module.finite_of_finrank_pos
    (Nat.pos_of_dvd_of_pos hdvd (Nat.card_pos (α := Φ)))
  have hge : Nat.card Φ ≤ Module.finrank L W.FunctionField := by
    rw [← finrank_translationFixedField W Φ]
    exact IntermediateField.finrank_le_of_le_left hL
  apply IntermediateField.eq_of_le_of_finrank_eq' hL
  rw [finrank_translationFixedField W Φ]
  exact le_antisymm (Nat.le_of_dvd Nat.card_pos hdvd) hge
@[simp]
theorem WeierstrassCurve.Affine.relfinrank_adjoin_veluX_translationFixedField :
    (F⟮veluX W Φ⟯).relfinrank (translationFixedField W Φ) = 2 := by
  have hle := IntermediateField.adjoin_simple_le_iff.mpr
    (veluX_mem_translationFixedField W Φ)
  have h := IntermediateField.relfinrank_mul_finrank_top hle
  rw [finrank_translationFixedField, finrank_adjoin_veluX] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h
@[simp]
theorem WeierstrassCurve.Affine.relfinrank_adjoin_veluY_translationFixedField :
    (F⟮veluY W Φ⟯).relfinrank (translationFixedField W Φ) = 3 := by
  have hle := IntermediateField.adjoin_simple_le_iff.mpr
    (veluY_mem_translationFixedField W Φ)
  have h := IntermediateField.relfinrank_mul_finrank_top hle
  rw [finrank_translationFixedField, finrank_adjoin_veluY] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Equation
section
section
open scoped IntermediateField Polynomial WithZero
section
namespace TauCeti
end TauCeti
open TauCeti
open WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F) [W.IsElliptic]
  (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]
noncomputable local instance TauCeti.instOffiniteAt1043L6 (X0 : Type*) [Finite X0] : Fintype X0 := Fintype.ofFinite X0
private theorem TauCeti.isIntegral_veluY :
    IsIntegral (Algebra.adjoin F {veluX W Φ}) (veluY W Φ) := by
  rw [← mem_integralClosure_iff, mem_integralClosure_adjoin_iff W.isFunctionField]
  intro P hP
  rw [Place.mem_integers_iff] at hP ⊢
  refine valuation_veluY_le_one W Φ P fun Q hQ ↦ ?_
  have := (one_lt_valuation_veluX_iff W Φ P).mpr ⟨Q, hQ⟩
  exact (hP.trans_lt this).false
private theorem TauCeti.exists_sq_add_mul_add_eq_zero :
    ∃ p q : F[X], veluY W Φ ^ 2 + Polynomial.aeval (veluX W Φ) p * veluY W Φ +
      Polynomial.aeval (veluX W Φ) q = 0 := by
  open IntermediateField.algebraAdjoinAdjoin in
  set X := veluX W Φ
  set Y := veluY W Φ
  let R := Algebra.adjoin F {X}
  have hX := transcendental_veluX W Φ
  have : IsIntegrallyClosed R :=
    IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental F X hX).toRingEquiv
  have hint := isIntegral_veluY W Φ
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' F⟮X⟯ hint
  have hdeg : (minpoly F⟮X⟯ Y).natDegree = 2 := by
    have hle : F⟮X⟯ ≤ F⟮X, Y⟯ := IntermediateField.adjoin.mono _ _ _
      (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    have h2 := relfinrank_adjoin_veluX_translationFixedField W Φ
    rw [← adjoin_veluX_veluY_eq_translationFixedField W Φ,
      IntermediateField.relfinrank_eq_finrank_of_le hle,
      IntermediateField.extendScalars_adjoin hle] at h2
    have hXY : (F⟮X⟯)⟮X, Y⟯ = (F⟮X⟯)⟮Y⟯ := by
      refine le_antisymm ?_ (IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _))
      rw [IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl)
      · simpa using IntermediateField.algebraMap_mem (F⟮X⟯)⟮Y⟯
          (IntermediateField.AdjoinSimple.gen F X)
      · exact IntermediateField.mem_adjoin_simple_self _ _
    rw [← IntermediateField.adjoin.finrank (hint.tower_top), ← h2, hXY]
  have hmonic := minpoly.monic hint
  have hdegR : (minpoly R Y).natDegree = 2 := by
    rw [← hdeg, hmap, Polynomial.natDegree_map_eq_of_injective
      (FaithfulSMul.algebraMap_injective R F⟮X⟯)]
  obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval F X ((minpoly R Y).coeff 1).2
  obtain ⟨q, hq⟩ := Algebra.adjoin_mem_exists_aeval F X ((minpoly R Y).coeff 0).2
  refine ⟨p, q, ?_⟩
  have h := minpoly.aeval R Y
  rw [Polynomial.aeval_eq_sum_range, hdegR] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  rw [← hdegR, hmonic.coeff_natDegree, hdegR] at h
  rw [hp, hq]
  simpa [Algebra.smul_def, add_comm, add_left_comm, add_assoc] using h
private theorem TauCeti.infinityPlace_aeval_veluX {p : F[X]} (hp : p ≠ 0) :
    W.infinityPlace (Polynomial.aeval (veluX W Φ) p) = WithZero.exp (2 * p.natDegree : ℤ) := by
  rw [Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
      (v := W.infinityPlace) _ ?_ hp, infinityPlace_veluX, ← WithZero.exp_nsmul, nsmul_eq_mul,
    mul_comm]
  rw [infinityPlace_veluX, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num
private theorem TauCeti.infinityPlace_aeval_mul_add {p q : F[X]} (hq : q ≠ 0) :
    W.infinityPlace (Polynomial.aeval (veluX W Φ) p * veluY W Φ +
        Polynomial.aeval (veluX W Φ) q) =
      max (W.infinityPlace (Polynomial.aeval (veluX W Φ) p * veluY W Φ))
        (WithZero.exp (2 * q.natDegree : ℤ)) := by
  rw [← infinityPlace_aeval_veluX W Φ hq]
  refine Valuation.map_add_of_distinct_val _ ?_
  rw [infinityPlace_aeval_veluX W Φ hq]
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using WithZero.exp_ne_zero.symm
  · rw [map_mul, infinityPlace_aeval_veluX W Φ hp, infinityPlace_veluY, ← WithZero.exp_add,
      Ne, WithZero.exp_inj]
    omega
private theorem TauCeti.infinityPlace_normalized_sum_sub_le_one (r : W.CoordinateRing) (c : F) :
    W.infinityPlace ((∑ Q : Φ, translation W Q (algebraMap W.CoordinateRing W.FunctionField r)) -
      algebraMap F W.FunctionField c - algebraMap W.CoordinateRing W.FunctionField r) ≤ 1 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), AddSubgroup.coe_zero, translation_zero,
    AlgEquiv.one_apply, show ∀ a b s : W.FunctionField, a + s - b - a = s - b from
      fun _ _ _ ↦ by ring]
  refine W.infinityPlace.map_sub_le (W.infinityPlace.map_sum_le fun Q hQ ↦ ?_)
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)
  exact valuation_translation_le_one W (fun h ↦ (Finset.mem_erase.mp hQ).1 (Subtype.ext h)) r
private theorem TauCeti.infinityPlace_veluY_sq_sub_veluX_pow_three_le :
    W.infinityPlace (veluY W Φ ^ 2 - veluX W Φ ^ 3) ≤ WithZero.exp 5 := by
  classical
  have hx : W.infinityPlace (genericX W) = WithZero.exp 2 := by
    rw [genericX_def]; exact infinityPlace.X W
  have hy : W.infinityPlace (genericY W) = WithZero.exp 3 := by
    rw [genericY_def]; exact infinityPlace.mk_Y W
  have hXx : W.infinityPlace (veluX W Φ - genericX W) ≤ 1 := by
    rw [veluX_def, genericX_def]
    exact infinityPlace_normalized_sum_sub_le_one W Φ _ _
  have hYy : W.infinityPlace (veluY W Φ - genericY W) ≤ 1 := by
    rw [veluY_def, genericY_def]
    exact infinityPlace_normalized_sum_sub_le_one W Φ _ _
  set v := W.infinityPlace
  set x := genericX W
  set y := genericY W
  have hX := infinityPlace_veluX W Φ
  have hY := infinityPlace_veluY W Φ
  have hc : ∀ a : F, v (algebraMap F W.FunctionField a) ≤ 1 :=
    Valuation.IsTrivialOn.valuation_algebraMap_le_one _
  have heq := (equation_baseChange_iff _ _ _).mp (equation_genericX_genericY W)
  have hexp : ∀ m n : ℤ, m ≤ n → WithZero.exp m ≤ WithZero.exp n := fun _ _ h ↦
    WithZero.exp_le_exp.mpr h
  have h1 : (1 : ℤᵐ⁰) ≤ WithZero.exp 5 := by
    rw [← WithZero.exp_zero]; exact hexp _ _ (by norm_num)
  have hdecomp : veluY W Φ ^ 2 - veluX W Φ ^ 3 =
      (veluY W Φ - y) * (veluY W Φ + y) -
        (veluX W Φ - x) * (veluX W Φ ^ 2 + veluX W Φ * x + x ^ 2) +
        (algebraMap F _ W.a₂ * x ^ 2 + algebraMap F _ W.a₄ * x + algebraMap F _ W.a₆ -
          algebraMap F _ W.a₁ * x * y - algebraMap F _ W.a₃ * y) := by
    linear_combination heq
  rw [hdecomp]
  refine (v.map_add_le (v.map_sub_le ?_ ?_) ?_)
  · rw [map_mul]
    refine (mul_le_of_le_one_left' hYy).trans ((v.map_add_le ?_ ?_))
    · rw [hY]; exact hexp _ _ (by norm_num)
    · rw [hy]; exact hexp _ _ (by norm_num)
  · rw [map_mul]
    refine (mul_le_of_le_one_left' hXx).trans (v.map_add_le (v.map_add_le ?_ ?_) ?_)
    · rw [map_pow, hX, ← WithZero.exp_nsmul]; exact hexp _ _ (by norm_num)
    · rw [map_mul, hX, hx, ← WithZero.exp_add]; exact hexp _ _ (by norm_num)
    · rw [map_pow, hx, ← WithZero.exp_nsmul]; exact hexp _ _ (by norm_num)
  · refine v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, map_pow, hx, ← WithZero.exp_nsmul]
      exact (mul_le_of_le_one_left' (hc _)).trans (hexp _ _ (by norm_num))
    · rw [map_mul, hx]; exact (mul_le_of_le_one_left' (hc _)).trans (hexp _ _ (by norm_num))
    · exact (hc _).trans h1
    · rw [map_mul, map_mul, hx, hy, mul_assoc, ← WithZero.exp_add]
      exact (mul_le_of_le_one_left' (hc _)).trans (hexp _ _ (by norm_num))
    · rw [map_mul, hy]; exact (mul_le_of_le_one_left' (hc _)).trans (hexp _ _ (by norm_num))
section Relation
variable {W Φ} {p q : F[X]}
  (h : veluY W Φ ^ 2 + Polynomial.aeval (veluX W Φ) p * veluY W Φ +
    Polynomial.aeval (veluX W Φ) q = 0)
include h
private theorem TauCeti.ne_zero_of_sq_add_mul_add_eq_zero : q ≠ 0 := by
  set X := veluX W Φ
  set Y := veluY W Φ
  rintro rfl
  have hY0 : Y ≠ 0 := veluY_ne_zero W Φ
  have hYp : Y + Polynomial.aeval X p = 0 := by
    have h' : Y ^ 2 + Polynomial.aeval X p * Y = 0 := by simpa using h
    have : Y * (Y + Polynomial.aeval X p) = 0 := by linear_combination h'
    exact (mul_eq_zero.mp this).resolve_left hY0
  rcases eq_or_ne p 0 with rfl | hp
  · exact hY0 (by simpa using hYp)
  · have hv : W.infinityPlace Y = W.infinityPlace (Polynomial.aeval X p) := by
      rw [eq_neg_of_add_eq_zero_left hYp, Valuation.map_neg]
    rw [infinityPlace_veluY, infinityPlace_aeval_veluX W Φ hp, WithZero.exp_inj] at hv
    omega
private theorem TauCeti.natDegree_eq_three_and_infinityPlace_le_of_sq_add_mul_add_eq_zero :
    q.natDegree = 3 ∧
      W.infinityPlace (Polynomial.aeval (veluX W Φ) p * veluY W Φ) ≤ WithZero.exp 5 := by
  set X := veluX W Φ
  set Y := veluY W Φ
  set v := W.infinityPlace
  have hq := ne_zero_of_sq_add_mul_add_eq_zero h
  have hrel : v (Polynomial.aeval X p * Y + Polynomial.aeval X q) = WithZero.exp 6 := by
    rw [show Polynomial.aeval X p * Y + Polynomial.aeval X q = -(Y ^ 2) by linear_combination h,
      Valuation.map_neg, map_pow, infinityPlace_veluY, ← WithZero.exp_nsmul]
    norm_num
  rw [infinityPlace_aeval_mul_add W Φ hq] at hrel
  rcases max_choice (v (Polynomial.aeval X p * Y)) (WithZero.exp (2 * q.natDegree : ℤ))
    with hm | hm
  ·
    rw [hm] at hrel
    rcases eq_or_ne p 0 with rfl | hp
    · simp only [map_zero, zero_mul] at hrel
      exact (WithZero.exp_ne_zero hrel.symm).elim
    · rw [map_mul, infinityPlace_aeval_veluX W Φ hp, infinityPlace_veluY, ← WithZero.exp_add,
        WithZero.exp_inj] at hrel
      omega
  · have hle := hm ▸ le_max_left (v (Polynomial.aeval X p * Y))
      (WithZero.exp (2 * q.natDegree : ℤ))
    rw [hm, WithZero.exp_inj] at hrel
    refine ⟨by omega, ?_⟩
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · rw [map_mul, infinityPlace_aeval_veluX W Φ hp, infinityPlace_veluY,
        ← WithZero.exp_add, WithZero.exp_le_exp] at hle ⊢
      omega
private theorem TauCeti.natDegree_le_one_of_sq_add_mul_add_eq_zero : p.natDegree ≤ 1 := by
  have hle := (natDegree_eq_three_and_infinityPlace_le_of_sq_add_mul_add_eq_zero h).2
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [map_mul, infinityPlace_aeval_veluX W Φ hp, infinityPlace_veluY, ← WithZero.exp_add,
      WithZero.exp_le_exp] at hle
    omega
private theorem TauCeti.coeff_three_eq_neg_one_of_sq_add_mul_add_eq_zero : q.coeff 3 = -1 := by
  set X := veluX W Φ
  set Y := veluY W Φ
  obtain ⟨hqdeg, hpY⟩ := natDegree_eq_three_and_infinityPlace_le_of_sq_add_mul_add_eq_zero h
  by_contra hne
  set q' := q + Polynomial.X ^ 3
  have hq'3 : q'.coeff 3 ≠ 0 := by
    simp only [q', Polynomial.coeff_add, Polynomial.coeff_X_pow_self]
    exact fun h0 ↦ hne (eq_neg_of_add_eq_zero_left h0)
  have hq'0 : q' ≠ 0 := fun h0 ↦ hq'3 (by rw [h0, Polynomial.coeff_zero])
  have hq'deg : q'.natDegree = 3 :=
    le_antisymm ((Polynomial.natDegree_add_le _ _).trans (by simp [hqdeg]))
      (Polynomial.le_natDegree_of_ne_zero hq'3)
  have hv := infinityPlace_aeval_mul_add W Φ (p := p) hq'0
  rw [hq'deg, max_eq_right (hpY.trans (WithZero.exp_le_exp.mpr (by norm_num)))] at hv
  have hsub : Polynomial.aeval X p * Y + Polynomial.aeval X q' = -(Y ^ 2 - X ^ 3) := by
    simp only [q', map_add, map_pow, Polynomial.aeval_X]
    linear_combination h
  rw [hsub, Valuation.map_neg] at hv
  have := infinityPlace_veluY_sq_sub_veluX_pow_three_le W Φ
  rw [hv, WithZero.exp_le_exp] at this
  norm_num at this
end Relation
private theorem TauCeti.exists_equation_veluX_veluY :
    ∃ W' : WeierstrassCurve F,
      (W'.baseChange W.FunctionField).toAffine.Equation (veluX W Φ) (veluY W Φ) := by
  obtain ⟨p, q, h⟩ := exists_sq_add_mul_add_eq_zero W Φ
  refine ⟨⟨p.coeff 1, -q.coeff 2, p.coeff 0, -q.coeff 1, -q.coeff 0⟩, ?_⟩
  rw [equation_baseChange_iff]
  have hp := Polynomial.aeval_eq_sum_range' (n := 2)
    (Nat.lt_succ_of_le (natDegree_le_one_of_sq_add_mul_add_eq_zero h)) (veluX W Φ)
  have hq := Polynomial.aeval_eq_sum_range' (n := 4)
    (by rw [(natDegree_eq_three_and_infinityPlace_le_of_sq_add_mul_add_eq_zero h).1]; norm_num)
    (veluX W Φ)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Algebra.smul_def, coeff_three_eq_neg_one_of_sq_add_mul_add_eq_zero h, map_neg,
    map_one] at hp hq
  simp only [map_neg]
  rw [hp, hq] at h
  linear_combination h
noncomputable def WeierstrassCurve.Affine.veluCurve : WeierstrassCurve F :=
  (exists_equation_veluX_veluY W Φ).choose
theorem WeierstrassCurve.Affine.equation_veluX_veluY :
    ((veluCurve W Φ).baseChange W.FunctionField).toAffine.Equation (veluX W Φ) (veluY W Φ) :=
  (exists_equation_veluX_veluY W Φ).choose_spec
theorem WeierstrassCurve.Affine.eq_veluCurve_of_equation {W' : WeierstrassCurve F}
    (h : (W'.baseChange W.FunctionField).toAffine.Equation (veluX W Φ) (veluY W Φ)) :
    W' = veluCurve W Φ := by
  have h₁ := (equation_baseChange_iff _ _ _).mp h
  have h₂ := (equation_baseChange_iff _ _ _).mp (equation_veluX_veluY W Φ)
  have hXo := ord_infinity_veluX W Φ
  have hYo := ord_infinity_veluY W Φ
  set V := veluCurve W Φ
  set X := veluX W Φ
  set Y := veluY W Φ
  set P := Place.infinity W
  have hX0 : X ≠ 0 := veluX_ne_zero W Φ
  have hY0 : Y ≠ 0 := veluY_ne_zero W Φ
  set b : Fin 5 → W.FunctionField := ![1, X, Y, X ^ 2, X * Y] with hb
  have hord : (fun i ↦ P.ord (b i)) = ![0, -2, -3, -4, -5] := by
    funext i
    fin_cases i <;> simp [hb, P, P.ord_mul hX0 hY0, P.ord_pow, P.ord_one, hXo, hYo]
  have hli : LinearIndependent F b :=
    P.linearIndependent_of_injective_ord (fun i ↦ by fin_cases i <;> simp [hb, hX0, hY0])
      (by rw [hord]; decide)
  have hc := Fintype.linearIndependent_iff.mp hli
    ![V.a₆ - W'.a₆, V.a₄ - W'.a₄, W'.a₃ - V.a₃, V.a₂ - W'.a₂, W'.a₁ - V.a₁] (by
      simp only [Fin.sum_univ_five, hb, Matrix.cons_val, Algebra.smul_def, map_sub]
      linear_combination h₁ - h₂)
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  simp only [Matrix.cons_val, sub_eq_zero] at h0 h1 h2 h3 h4
  exact WeierstrassCurve.ext h4 h3.symm h2 h1.symm h0.symm
@[simp]
theorem WeierstrassCurve.Affine.equation_veluX_veluY_iff {W' : WeierstrassCurve F} :
    (W'.baseChange W.FunctionField).toAffine.Equation (veluX W Φ) (veluY W Φ) ↔
      W' = veluCurve W Φ :=
  ⟨eq_veluCurve_of_equation W Φ, fun h ↦ h ▸ equation_veluX_veluY W Φ⟩
theorem WeierstrassCurve.Affine.fieldRange_functionFieldLift_veluCurve :
    (functionFieldLift (equation_veluX_veluY W Φ) (transcendental_veluX W Φ)).fieldRange =
      translationFixedField W Φ := by
  rw [fieldRange_functionFieldLift, adjoin_veluX_veluY_eq_translationFixedField]
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
section
section
open Polynomial TauCeti
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F) [W.IsElliptic]
  (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]
noncomputable def veluIsogeny : Isogeny W (veluCurve W Φ).toAffine where
  pullback := (functionFieldLift (equation_veluX_veluY W Φ) (transcendental_veluX W Φ)).comp
    (IsScalarTower.toAlgHom F _ _)
  mapsInfinity := by
    refine CoordinatePullback.mapsInfinity_of_one_lt_infinityPlace _
      (algebraMap F[X] (veluCurve W Φ).toAffine.CoordinateRing Polynomial.X) ?_
    rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, ← IsScalarTower.algebraMap_apply,
      ← genericX_eq_algebraMap, functionFieldLift_genericX, infinityPlace_veluX,
      ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
theorem fieldPullback_veluIsogeny :
    (veluIsogeny W Φ).fieldPullback =
      functionFieldLift (equation_veluX_veluY W Φ) (transcendental_veluX W Φ) :=
  ((veluIsogeny W Φ).fieldPullback_unique _ fun _ ↦ rfl).symm
@[simp]
theorem fieldPullback_veluIsogeny_genericX :
    (veluIsogeny W Φ).fieldPullback (veluCurve W Φ).toAffine.genericX = veluX W Φ := by
  rw [fieldPullback_veluIsogeny, functionFieldLift_genericX]
@[simp]
theorem fieldPullback_veluIsogeny_genericY :
    (veluIsogeny W Φ).fieldPullback (veluCurve W Φ).toAffine.genericY = veluY W Φ := by
  rw [fieldPullback_veluIsogeny, functionFieldLift_genericY]
@[simp]
theorem fieldRange_fieldPullback_veluIsogeny :
    (veluIsogeny W Φ).fieldPullback.fieldRange = translationFixedField W Φ := by
  rw [fieldPullback_veluIsogeny, fieldRange_functionFieldLift_veluCurve]
@[simp]
theorem degree_veluIsogeny : (veluIsogeny W Φ).degree = Nat.card Φ := by
  rw [Isogeny.degree_def, fieldRange_fieldPullback_veluIsogeny, finrank_translationFixedField]
instance isSeparable_veluIsogeny :
    Algebra.IsSeparable (veluIsogeny W Φ).fieldPullback.fieldRange W.FunctionField := by
  rw [fieldRange_fieldPullback_veluIsogeny]
  infer_instance
@[simp]
theorem ker_veluIsogeny : (veluIsogeny W Φ).ker = Φ := by
  rw [Isogeny.ker_def, fieldRange_fieldPullback_veluIsogeny,
    translationFixingSubgroup_translationFixedField]
theorem existsUnique_comp_veluIsogeny_eq_iff_le_ker {W' : Affine F} (ψ : Isogeny W W') :
    (∃! χ : Isogeny (veluCurve W Φ).toAffine W', χ.comp (veluIsogeny W Φ) = ψ) ↔ Φ ≤ ψ.ker := by
  rw [Isogeny.existsUnique_comp_eq_iff_ker_le (by simp), ker_veluIsogeny]
instance isElliptic_veluCurve : (veluCurve W Φ).IsElliptic := by
  have hn : ((Nat.card Φ : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hle : Φ ≤ (Isogeny.mulByIntIsogenyOfNeZero W hn).ker := fun P hP ↦ by
    rw [Isogeny.mem_ker_mulByIntIsogenyOfNeZero_iff, natCast_zsmul]
    exact congrArg Subtype.val (card_nsmul_eq_zero' (G := Φ) (x := ⟨P, hP⟩))
  obtain ⟨χ, -, -⟩ := (existsUnique_comp_veluIsogeny_eq_iff_le_ker W Φ _).mpr hle
  exact χ.isElliptic
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Iteration
section
section
open WeierstrassCurve WeierstrassCurve.Affine
namespace TauCeti.Isogeny.Hom
variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  (W : WeierstrassCurve.Affine F) [W.IsElliptic]
@[simp]
theorem pullbackDifferential_pow_ofIsogeny_baseChangeFrobenius (n : ℕ) (hn : 0 < n) :
    ((ofIsogeny (baseChangeFrobenius K W)) ^ n).pullbackDifferential
      (invariantDifferential (W⁄K).toAffine) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pullbackDifferential_pow, pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply,
    pullbackDifferential_ofIsogeny, pullbackDifferential_baseChangeFrobenius_invariantDifferential,
    map_zero]
theorem one_sub_pow_ofIsogeny_baseChangeFrobenius_ne_zero (n : ℕ) (hn : 0 < n) :
    1 - (ofIsogeny (baseChangeFrobenius K W)) ^ n ≠ 0 := by
  intro h
  have hω : (1 - (ofIsogeny (baseChangeFrobenius K W)) ^ n).pullbackDifferential
      (invariantDifferential (W⁄K).toAffine) = invariantDifferential (W⁄K).toAffine := by
    rw [pullbackDifferential_sub_invariantDifferential, pullbackDifferential_pow_ofIsogeny_baseChangeFrobenius W n hn]; simp
  rw [h, pullbackDifferential_zero, LinearMap.zero_apply] at hω
  exact invariantDifferential_ne_zero _ hω.symm
theorem isSeparable_toIsogeny_one_sub_pow_ofIsogeny_baseChangeFrobenius (n : ℕ) (hn : 0 < n) :
    Algebra.IsSeparable
      (toIsogeny <|
        one_sub_pow_ofIsogeny_baseChangeFrobenius_ne_zero (K := K) W n hn).fieldPullback.fieldRange
      (W⁄K).toAffine.FunctionField := by
  rw [isSeparable_iff_pullbackDifferential_ne_zero, ← pullbackDifferential_ofIsogeny,
    ofIsogeny_toIsogeny]
  rw [pullbackDifferential_sub_invariantDifferential, pullbackDifferential_pow_ofIsogeny_baseChangeFrobenius W n hn]; simp
section Points
variable [DecidableEq K]
theorem pow_ofIsogeny_baseChangeFrobenius_pointMap [Fintype F] (n : ℕ)
    (P : (W⁄K).toAffine.Point) :
    ((ofIsogeny (baseChangeFrobenius K W)) ^ n).pointMap P =
      Point.map ((FiniteField.frobeniusAlgHom F K) ^ n) P := by
  rw [pow_pointMap]
  have hmap := funext (pointMap_ofIsogeny_baseChangeFrobenius (K := K) W)
  rw [hmap]
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero]
    cases P <;> rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      Point.map_map, pow_succ', AlgHom.End_toMul_mul]
@[simp]
theorem xCoord_pow_ofIsogeny_baseChangeFrobenius_pointMap (n : ℕ)
    (P : (W⁄K).toAffine.Point) :
    Point.xCoord (((ofIsogeny (baseChangeFrobenius K W)) ^ n).pointMap P) =
      Point.xCoord P ^ (Nat.card F) ^ n := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rw [pow_ofIsogeny_baseChangeFrobenius_pointMap, Point.xCoord_map,
    TauCeti.FiniteField.frobeniusAlgHom_pow_apply]
@[simp]
theorem yCoord_pow_ofIsogeny_baseChangeFrobenius_pointMap (n : ℕ)
    (P : (W⁄K).toAffine.Point) :
    Point.yCoord (((ofIsogeny (baseChangeFrobenius K W)) ^ n).pointMap P) =
      Point.yCoord P ^ (Nat.card F) ^ n := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rw [pow_ofIsogeny_baseChangeFrobenius_pointMap, Point.yCoord_map,
    TauCeti.FiniteField.frobeniusAlgHom_pow_apply]
@[simp]
theorem pow_ofIsogeny_baseChangeFrobenius_pointMap_eq_self_iff (n : ℕ)
    (P : (W⁄K).toAffine.Point) :
    ((ofIsogeny (baseChangeFrobenius K W)) ^ n).pointMap P = P ↔
      Point.xCoord P ^ (Nat.card F) ^ n = Point.xCoord P ∧
      Point.yCoord P ^ (Nat.card F) ^ n = Point.yCoord P := by
  constructor
  · intro h
    exact ⟨(xCoord_pow_ofIsogeny_baseChangeFrobenius_pointMap W n P).symm.trans
        (congrArg Point.xCoord h),
      (yCoord_pow_ofIsogeny_baseChangeFrobenius_pointMap W n P).symm.trans
        (congrArg Point.yCoord h)⟩
  · rintro ⟨hx, hy⟩
    by_cases hP : P = 0
    · simp [hP]
    classical
    have : Fintype F := Fintype.ofFinite F
    have hne : ((ofIsogeny (baseChangeFrobenius K W)) ^ n).pointMap P ≠ 0 := by
      rw [pow_ofIsogeny_baseChangeFrobenius_pointMap, ← Point.map_zero (W' := W)
        ((FiniteField.frobeniusAlgHom F K) ^ n)]
      exact fun h ↦ hP (Point.map_injective _ h)
    exact Point.eq_of_coords hne hP
      ((xCoord_pow_ofIsogeny_baseChangeFrobenius_pointMap W n P).trans hx)
      ((yCoord_pow_ofIsogeny_baseChangeFrobenius_pointMap W n P).trans hy)
theorem finite_fixedPoints_pow_ofIsogeny_baseChangeFrobenius (n : ℕ) (hn : 0 < n) :
    {P : (W⁄K).toAffine.Point |
      ((ofIsogeny (baseChangeFrobenius K W)) ^ n).pointMap P = P}.Finite := by
  have hset : {P : (W⁄K).toAffine.Point |
      ((ofIsogeny (baseChangeFrobenius K W)) ^ n).pointMap P = P} =
      {P | (1 - (ofIsogeny (baseChangeFrobenius K W)) ^ n).pointMap P = 0} := by
    ext P
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, sub_pointMap, one_def, id_pointMap, sub_eq_zero,
      eq_comm]
  rw [hset]
  exact finite_setOf_pointMap_eq (one_sub_pow_ofIsogeny_baseChangeFrobenius_ne_zero W n hn) 0
theorem ncard_fixedPoints_pow_ofIsogeny_baseChangeFrobenius [IsSepClosed K] (n : ℕ) (hn : 0 < n) :
    {P : (W⁄K).toAffine.Point |
      ((ofIsogeny (baseChangeFrobenius K W)) ^ n).pointMap P = P}.ncard =
      (1 - (ofIsogeny (baseChangeFrobenius K W)) ^ n).degree := by
  have h := one_sub_pow_ofIsogeny_baseChangeFrobenius_ne_zero (K := K) W n hn
  have := isSeparable_toIsogeny_one_sub_pow_ofIsogeny_baseChangeFrobenius (K := K) W n hn
  rw [← ofIsogeny_toIsogeny h, degree_ofIsogeny, ← ncard_fiber_toPointHom_eq_degree _ 0]
  congr 1
  ext P
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← pointMap_ofIsogeny_eq_toPointHom,
    ofIsogeny_toIsogeny, sub_pointMap, one_def, id_pointMap, sub_eq_zero, eq_comm]
end Points
end TauCeti.Isogeny.Hom
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.FiniteExtension
section
section
open WeierstrassCurve WeierstrassCurve.Affine
namespace TauCeti.Isogeny.Hom
variable {F E K : Type*} [Field F] [Finite F] [Field E] [Finite E] [Field K]
  [Algebra F E] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
  [DecidableEq E] [DecidableEq K]
  (W : WeierstrassCurve.Affine F) [W.IsElliptic]
theorem pow_ofIsogeny_baseChangeFrobenius_pointMap_eq_self_iff_mem_range_map
    (P : (W⁄K).toAffine.Point) :
    ((ofIsogeny (baseChangeFrobenius K W)) ^ Module.finrank F E).pointMap P = P ↔
      P ∈ Set.range (Point.map (W' := W) (IsScalarTower.toAlgHom F E K)) := by
  rw [pow_ofIsogeny_baseChangeFrobenius_pointMap_eq_self_iff,
    ← Module.natCard_eq_pow_finrank (K := F) (V := E), Set.mem_range, Point.exists_map_eq_iff,
    IsScalarTower.coe_toAlgHom']
  exact and_congr
    (FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (Point.xCoord P))
    (FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (Point.yCoord P))
omit [DecidableEq E] in
theorem ncard_fixedPoints_pow_ofIsogeny_baseChangeFrobenius_eq_pointCount :
    {P : (W⁄K).toAffine.Point |
      ((ofIsogeny (baseChangeFrobenius K W)) ^ Module.finrank F E).pointMap P = P}.ncard =
        (W⁄E).pointCount := by
  classical
  have hset : {P : (W⁄K).toAffine.Point |
      ((ofIsogeny (baseChangeFrobenius K W)) ^ Module.finrank F E).pointMap P = P} =
      Set.range (Point.map (W' := W) (IsScalarTower.toAlgHom F E K)) :=
    Set.ext (pow_ofIsogeny_baseChangeFrobenius_pointMap_eq_self_iff_mem_range_map W)
  rw [hset, Set.ncard_range_of_injective (Point.map_injective _),
    WeierstrassCurve.pointCount_eq_card_point]
omit [DecidableEq E] [DecidableEq K] in
theorem degree_one_sub_pow_ofIsogeny_baseChangeFrobenius_eq_pointCount [IsSepClosed K] :
    (1 - (ofIsogeny (baseChangeFrobenius K W)) ^ Module.finrank F E).degree =
      (W⁄E).pointCount := by
  classical
  rw [← ncard_fixedPoints_pow_ofIsogeny_baseChangeFrobenius W _
      (Module.finrank_pos (R := F) (M := E)),
    ncard_fixedPoints_pow_ofIsogeny_baseChangeFrobenius_eq_pointCount (E := E)]
end TauCeti.Isogeny.Hom
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
section
section
namespace WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] [Finite R] (W : Affine R)
instance finite_point : Finite W.Point :=
  have : Finite (WithZero {xy : R × R // W.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Finite (Option _))
  .of_equiv _ W.nonsingularPointEquiv.symm
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Basic
section
section
namespace TauCeti.Isogeny
variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F)
@[simp]
theorem id_ne_ofIsogeny_frobeniusIsogeny : Hom.id W ≠ Hom.ofIsogeny (frobeniusIsogeny W) :=
  fun h ↦ frobeniusIsogeny_ne_id W
    (Hom.ofIsogeny_injective (by rw [← Hom.id_def]; exact h.symm))
variable [W.IsElliptic]
noncomputable def oneSubFrobeniusIsogeny : Isogeny W W :=
  have hne : (1 : Hom W W) ≠ Hom.ofIsogeny (frobeniusIsogeny W) := by
    rw [Hom.one_def]
    exact id_ne_ofIsogeny_frobeniusIsogeny W
  Hom.toIsogeny (sub_ne_zero.2 hne)
@[simp]
theorem ofIsogeny_oneSubFrobeniusIsogeny :
    Hom.ofIsogeny (oneSubFrobeniusIsogeny W) = 1 - Hom.ofIsogeny (frobeniusIsogeny W) :=
  by unfold oneSubFrobeniusIsogeny; exact Hom.ofIsogeny_toIsogeny _
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Translation
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [Finite F] [DecidableEq F] (W : WeierstrassCurve.Affine F)
  [W.IsElliptic]
theorem map_translation_tautologicalPoint_frobeniusIsogeny (P : (W⁄F).toAffine.Point) :
    Point.map (translation W P).toAlgHom (frobeniusIsogeny W).pullback.tautologicalPoint =
      (frobeniusIsogeny W).pullback.tautologicalPoint +
        Point.baseChange (W' := W) F W.FunctionField P := by
  rw [tautologicalPoint_eq_map_genericPoint, Point.map_map,
    comp_fieldPullback_frobeniusIsogeny, ← Point.map_map]
  simp [map_translation_genericPoint, translatedGenericPoint_def, Point.map_baseChange]
end TauCeti.Isogeny
end
end
