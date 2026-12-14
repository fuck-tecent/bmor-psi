import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Etale.Field
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.ExtendRight
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T29

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Authors include Chris Birkbeck, The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.RingTheory.MvPolynomial.Ideal
section
section
namespace MvPolynomial
open Finsupp
variable {R σ : Type*} [CommSemiring R]
variable (σ R) in
theorem ker_constantCoeff : RingHom.ker (constantCoeff (σ := σ) (R := R)) = idealOfVars σ R := by
  ext p
  rw [RingHom.mem_ker, ← pow_one (idealOfVars σ R), mem_pow_idealOfVars_iff', constantCoeff_eq]
  simp [degree_eq_zero_iff]
theorem map_aeval_idealOfVars {A : Type*} [CommSemiring A] [Algebra R A] (g : σ → A) :
    (idealOfVars σ R).map (aeval g) = Ideal.span (Set.range g) := by
  rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
  simp only [Function.comp_def, aeval_X]
instance isMaximal_idealOfVars (σ K : Type*) [Field K] : (idealOfVars σ K).IsMaximal := by
  rw [← ker_constantCoeff]
  exact RingHom.ker_isMaximal_of_surjective (constantCoeff : MvPolynomial σ K →+* K)
    (fun scalar ↦ ⟨C scalar, by simp⟩)
end MvPolynomial
end
end

-- TauCeti.RingTheory.Kaehler.FormallyEtale
section
section
noncomputable section
open Module TensorProduct KaehlerDifferential
namespace TauCeti
variable (R S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T]
section Basis
variable [Algebra.FormallyEtale S T]
def kaehlerBasisOfFormallyEtale {ι : Type*} (b : Basis ι S Ω[S⁄R]) : Basis ι T Ω[T⁄R] :=
  (b.baseChange T).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T)
@[simp]
theorem kaehlerBasisOfFormallyEtale_apply {ι : Type*} (b : Basis ι S Ω[S⁄R]) (i : ι) :
    kaehlerBasisOfFormallyEtale R S T b i = KaehlerDifferential.map R R S T (b i) := by
  simp [kaehlerBasisOfFormallyEtale, KaehlerDifferential.mapBaseChange_tmul]
@[simp]
theorem kaehlerBasisOfFormallyEtale_repr_map {ι : Type*} (b : Basis ι S Ω[S⁄R]) (ω : Ω[S⁄R])
    (i : ι) :
    (kaehlerBasisOfFormallyEtale R S T b).repr (map R R S T ω) i = algebraMap S T (b.repr ω i) := by
  have : map R R S T ω = tensorKaehlerEquivOfFormallyEtale R S T (1 ⊗ₜ ω) := by
    simp [mapBaseChange_tmul]
  simp [kaehlerBasisOfFormallyEtale, -tensorKaehlerEquivOfFormallyEtale_apply, this,
    Algebra.smul_def]
theorem kaehlerBasisOfFormallyEtale_det_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι S Ω[S⁄R]) (v : ι → Ω[S⁄R]) :
    (kaehlerBasisOfFormallyEtale R S T b).det (fun i ↦ map R R S T (v i)) =
      algebraMap S T (b.det v) := by
  simp only [Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply]
end Basis
variable {R S T}
theorem formallyEtale_of_bijective_mapBaseChange [Algebra.FormallySmooth R T]
    (h : Function.Bijective (mapBaseChange R S T)) : Algebra.FormallyEtale S T := by
  refine ⟨subsingleton_of_forall_eq 0 fun x ↦ ?_, subsingleton_of_forall_eq 0 fun x ↦ ?_⟩
  ·
    obtain ⟨y, rfl⟩ := map_surjective R S T x
    exact (exact_mapBaseChange_map R S T y).mpr (h.2 y)
  ·
    have hδ : Algebra.H1Cotangent.δ R S T x = 0 := (map_eq_zero_iff _ h.1).mp <|
      (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T _).mpr ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ R S T x).mp hδ
    rw [Subsingleton.elim y 0, map_zero]
theorem formallyEtale_iff_bijective_mapBaseChange [Algebra.FormallySmooth R T] :
    Algebra.FormallyEtale S T ↔ Function.Bijective (mapBaseChange R S T) :=
  ⟨fun _ ↦ (tensorKaehlerEquivOfFormallyEtale R S T).bijective,
    formallyEtale_of_bijective_mapBaseChange⟩
theorem bijective_mapBaseChange_of_basis {ι : Type*} (bS : Basis ι S Ω[S⁄R])
    (bT : Basis ι T Ω[T⁄R]) (h : ∀ i, map R R S T (bS i) = bT i) :
    Function.Bijective (mapBaseChange R S T) := by
  have : mapBaseChange R S T = ((bS.baseChange T).equiv bT (Equiv.refl ι)).toLinearMap :=
    (bS.baseChange T).ext fun i ↦ by
      simp only [LinearEquiv.coe_coe, Basis.equiv_apply, Equiv.refl_apply]
      simpa using h i
  rw [this]
  exact LinearEquiv.bijective _
theorem etale_aeval_of_basis [Algebra.Smooth R T] {ι : Type*} [Finite ι] (a : ι → T)
    (b : Basis ι T Ω[T⁄R]) (hb : ∀ i, b i = D R T (a i)) :
    (MvPolynomial.aeval (R := R) a).toRingHom.Etale := by
  let := (MvPolynomial.aeval (R := R) a).toAlgebra
  have : IsScalarTower R (MvPolynomial ι R) T := .of_algebraMap_eq fun r ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : Algebra.FormallyEtale (MvPolynomial ι R) T :=
    formallyEtale_of_bijective_mapBaseChange <|
      bijective_mapBaseChange_of_basis (mvPolynomialBasis R ι) b fun i ↦ by
        rw [mvPolynomialBasis_apply, map_D, hb, RingHom.algebraMap_toAlgebra]
        simp
  have : Algebra.FinitePresentation (MvPolynomial ι R) T :=
    .of_restrict_scalars_finitePresentation R _ _
  exact RingHom.etale_algebraMap.mpr ⟨inferInstance, inferInstance⟩
end TauCeti
namespace Module.Basis
open KaehlerDifferential MvPolynomial
theorem etale_quotient_span_range {A W : Type*} [CommRing A] [CommRing W] [Algebra A W]
    [Algebra.Smooth A W] {ι : Type*} [Finite ι] {x : ι → W}
    (b : Basis ι W Ω[W⁄A]) (hb : ∀ i, b i = D A W (x i)) :
    Algebra.Etale A (W ⧸ Ideal.span (Set.range x)) := by
  let R := MvPolynomial ι A
  let _ : Algebra R W := (aeval x).toRingHom.toAlgebra
  have : Algebra.Etale R W := RingHom.etale_algebraMap.mp (TauCeti.etale_aeval_of_basis x b hb)
  have : IsScalarTower A R W := .of_algebraMap_eq fun a ↦ (aeval_C x a).symm
  let J := idealOfVars ι A
  let c : R →ₐ[A] A := { constantCoeff with commutes' := constantCoeff_C ι }
  have hc : J = RingHom.ker c := (ker_constantCoeff A ι).symm
  have : Algebra.Etale A (R ⧸ J) := .of_equiv ((Ideal.quotientEquivAlgOfEq A hc).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (f := c) (g := C) (constantCoeff_C ι))).symm
  have hbase (R : Type _) [CommRing R] [Algebra R W] [Algebra.Etale R W] (J : Ideal R) :
      Algebra.Etale (R ⧸ J) (W ⧸ J.map (algebraMap R W)) :=
    .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor W J).symm
  have := hbase R J
  have : IsScalarTower A (R ⧸ J) (W ⧸ J.map (algebraMap R W)) :=
    .of_algebraMap_eq (R := A) (S := R ⧸ J) fun a ↦ by
      rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap,
        IsScalarTower.algebraMap_apply A R W, Ideal.Quotient.algebraMap_quotient_map_quotient]
  have : Algebra.Etale A (W ⧸ J.map (algebraMap R W)) := .comp A (R ⧸ J) _
  refine .of_equiv (Ideal.quotientEquivAlgOfEq A (I := J.map (algebraMap R W)) ?_)
  rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, Ideal.map_coe,
    map_aeval_idealOfVars]
end Module.Basis
end
end
end

-- TauCeti.RingTheory.Kaehler.Separable
section
section
noncomputable section
open Module Polynomial KaehlerDifferential
namespace TauCeti
variable {k F : Type*} [Field k] [Field F] [Algebra k F] {x : F}
theorem D_eq_zero_of_isSeparable (hx : IsSeparable k x) : D k F x = 0 := by
  have hcoeff : aeval x (minpoly k x).derivative ≠ 0 :=
    Separable.aeval_derivative_ne_zero hx (minpoly.aeval k x)
  have hder := (D k F).map_aeval (minpoly k x) x
  rw [minpoly.aeval, map_zero] at hder
  exact (smul_eq_zero.mp hder.symm).resolve_left hcoeff
theorem isSeparable_of_finrank_kaehlerDifferential_eq_one {E : Type*} [Field E]
    [Algebra k E] [Algebra E F] [IsScalarTower k E F] [Algebra.EssFiniteType E F]
    (h : finrank F Ω[F⁄k] = 1) {y : E} (hy : D k F (algebraMap E F y) ≠ 0) :
    Algebra.IsSeparable E F := by
  have hrange : (mapBaseChange k E F).range = ⊤ := by
    rw [eq_top_iff, ← (span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one h _).mpr hy,
      Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨1 ⊗ₜ D k E y, by simp⟩
  have : Algebra.FormallyUnramified E F :=
    ⟨(subsingleton_kaehlerDifferential_iff_range_mapBaseChange_eq_top k E F).mpr hrange⟩
  exact Algebra.FormallyUnramified.isSeparable E F
theorem isSeparable_left_or_right_of_adjoin_eq_top {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    [Algebra k E₁] [Algebra k E₂] [Algebra E₁ F] [Algebra E₂ F]
    [IsScalarTower k E₁ F] [IsScalarTower k E₂ F]
    [Algebra.EssFiniteType E₁ F] [Algebra.EssFiniteType E₂ F]
    (h : finrank F Ω[F⁄k] = 1)
    (htop : IntermediateField.adjoin E₁ (Set.range (algebraMap E₂ F)) = ⊤) :
    Algebra.IsSeparable E₁ F ∨ Algebra.IsSeparable E₂ F := by
  by_contra! hsep
  have h₁ (y : E₁) : D k F (algebraMap E₁ F y) = 0 := by
    by_contra hy
    exact hsep.1 (isSeparable_of_finrank_kaehlerDifferential_eq_one h hy)
  have h₂ (y : E₂) : D k F (algebraMap E₂ F y) = 0 := by
    by_contra hy
    exact hsep.2 (isSeparable_of_finrank_kaehlerDifferential_eq_one h hy)
  have hD (y : F) : D k F y = 0 := by
    have hy : y ∈ IntermediateField.adjoin E₁ (Set.range (algebraMap E₂ F)) :=
      htop.symm ▸ IntermediateField.mem_top
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz => obtain ⟨a, rfl⟩ := hz; exact h₂ a
    | algebraMap a => exact h₁ a
    | add a b _ _ ha hb => simp [map_add, ha, hb]
    | mul a b _ _ ha hb => simp [Derivation.leibniz, ha, hb]
    | inv a _ ha => simp [Derivation.leibniz_inv, ha]
  have hzero : (⊤ : Submodule F Ω[F⁄k]) = ⊥ := by
    rw [← span_range_derivation k F, Submodule.span_eq_bot]
    rintro _ ⟨y, rfl⟩
    exact hD y
  have : finrank F Ω[F⁄k] = 0 := by rw [← finrank_top F Ω[F⁄k], hzero, finrank_bot]
  omega
section Transcendental
variable [Algebra.EssFiniteType k F] [Algebra.Transcendental k F]
theorem nontrivial_kaehlerDifferential : Nontrivial Ω[F⁄k] := by
  refine not_subsingleton_iff_nontrivial.mp fun h ↦ ?_
  have : Algebra.FormallyUnramified k F := ⟨h⟩
  have := Algebra.FormallyUnramified.isSeparable k F
  exact Algebra.transcendental_iff_not_isAlgebraic.mp ‹_› inferInstance
theorem finrank_kaehlerDifferential_pos : 0 < finrank F Ω[F⁄k] := by
  have := nontrivial_kaehlerDifferential (k := k) (F := F)
  exact Module.finrank_pos
end Transcendental
variable [PerfectField k]
theorem transcendental_of_D_ne_zero (hx : D k F x ≠ 0) : Transcendental k x := by
  intro halg
  exact hx (D_eq_zero_of_isSeparable
    (PerfectField.separable_of_irreducible (minpoly.irreducible halg.isIntegral)))
end TauCeti
end
end
end

-- TauCeti.FieldTheory.FunctionField.Differential.Kaehler
section
section
noncomputable section
section
namespace TauCeti
end TauCeti
open TauCeti
open Module Polynomial KaehlerDifferential
open scoped IntermediateField nonZeroDivisors
variable (k : Type*) [Field k]
def TauCeti.kaehlerBasisRatFunc : Basis Unit (RatFunc k) Ω[RatFunc k⁄k] :=
  haveI : Algebra.FormallyEtale k[X] (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (k[X])⁰
  kaehlerBasisOfFormallyEtale k k[X] (RatFunc k)
    ((Basis.singleton Unit k[X]).map (KaehlerDifferential.polynomialEquiv k).symm)
@[simp]
theorem TauCeti.kaehlerBasisRatFunc_apply (i : Unit) :
    kaehlerBasisRatFunc k i = D k (RatFunc k) RatFunc.X := by
  have : Algebra.FormallyEtale k[X] (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (k[X])⁰
  rw [kaehlerBasisRatFunc, kaehlerBasisOfFormallyEtale_apply]
  simp [KaehlerDifferential.map_D, RatFunc.algebraMap_X]
variable {k} {F : Type*} [Field F] [Algebra k F] {x : F}
private theorem TauCeti.exists_basis_unit_D (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] :
    ∃ b : Basis Unit F Ω[F⁄k], b () = D k F x := by
  let _ := ratFuncAlgebraOfTranscendental hx
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := isSeparable_ratFuncAlgebraOfTranscendental hx
  have : Algebra.FormallyEtale (RatFunc k) F := .of_isSeparable _ _
  refine ⟨kaehlerBasisOfFormallyEtale k (RatFunc k) F (kaehlerBasisRatFunc k), ?_⟩
  rw [kaehlerBasisOfFormallyEtale_apply, kaehlerBasisRatFunc_apply, KaehlerDifferential.map_D,
    algebraMap_ratFuncAlgebraOfTranscendental_X]
section Separating
variable [Algebra.IsSeparable k⟮x⟯ F] (hx : Transcendental k x)
include hx
theorem TauCeti.D_ne_zero_of_separating : D k F x ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_basis_unit_D hx
  exact hb ▸ b.ne_zero ()
theorem TauCeti.finrank_kaehlerDifferential_eq_one_of_separating : finrank F Ω[F⁄k] = 1 := by
  obtain ⟨b, -⟩ := exists_basis_unit_D hx
  simpa using finrank_eq_card_basis b
def TauCeti.kaehlerBasisOfSeparating (hx : Transcendental k x) : Basis Unit F Ω[F⁄k] :=
  FiniteDimensional.basisSingleton Unit
    (finrank_kaehlerDifferential_eq_one_of_separating hx) (D k F x) (D_ne_zero_of_separating hx)
@[simp]
theorem TauCeti.kaehlerBasisOfSeparating_apply (i : Unit) : kaehlerBasisOfSeparating hx i = D k F x :=
  FiniteDimensional.basisSingleton_apply _ _ _ _ i
theorem TauCeti.span_D_eq_top_of_separating : Submodule.span F {D k F x} = ⊤ := by
  have h := (kaehlerBasisOfSeparating hx).span_eq
  rwa [Set.range_unique, kaehlerBasisOfSeparating_apply] at h
def TauCeti.derivativeOfSeparating (hx : Transcendental k x) : Derivation k F F :=
  ((kaehlerBasisOfSeparating hx).coord ()).compDer (D k F)
@[simp]
theorem TauCeti.derivativeOfSeparating_smul_D (y : F) :
    derivativeOfSeparating hx y • D k F x = D k F y := by
  simpa [derivativeOfSeparating] using (kaehlerBasisOfSeparating hx).sum_repr (D k F y)
@[simp]
theorem TauCeti.kaehlerBasisOfSeparating_repr_D (y : F) :
    (kaehlerBasisOfSeparating hx).repr (D k F y) () = derivativeOfSeparating hx y := by
  simp [derivativeOfSeparating]
theorem TauCeti.eq_derivativeOfSeparating (y c : F) (hc : c • D k F x = D k F y) :
    c = derivativeOfSeparating hx y :=
  smul_left_injective F (D_ne_zero_of_separating hx)
    (hc.trans (derivativeOfSeparating_smul_D hx y).symm)
@[simp]
theorem TauCeti.derivativeOfSeparating_self : derivativeOfSeparating hx x = 1 :=
  (eq_derivativeOfSeparating hx x 1 (one_smul _ _)).symm
theorem Derivation.apply_eq_derivativeOfSeparating_smul {M : Type*} [AddCommGroup M]
    [Module F M] [Module k M] [IsScalarTower k F M] (D : Derivation k F M) (y : F) :
    D y = derivativeOfSeparating hx y • D x := by
  rw [← D.liftKaehlerDifferential_comp_D, ← derivativeOfSeparating_smul_D hx y,
    LinearMap.map_smul, D.liftKaehlerDifferential_comp_D]
theorem TauCeti.derivativeOfSeparating_sub_algebraMap {a : k}
    (hxa : Transcendental k (x - algebraMap k F a)) [Algebra.IsSeparable k⟮x - algebraMap k F a⟯ F]
    (y : F) : derivativeOfSeparating hxa y = derivativeOfSeparating hx y := by
  have h1 : derivativeOfSeparating hxa x = 1 := by
    have h := derivativeOfSeparating_self hxa
    rwa [map_sub, Derivation.map_algebraMap, sub_zero] at h
  rw [(derivativeOfSeparating hxa).apply_eq_derivativeOfSeparating_smul hx y, h1, smul_eq_mul,
    mul_one]
theorem TauCeti.derivativeOfSeparating_ne_zero {y : F} (hy : Transcendental k y)
    [Algebra.IsSeparable k⟮y⟯ F] : derivativeOfSeparating hx y ≠ 0 := fun h ↦ by
  have hD := derivativeOfSeparating_smul_D hx y
  rw [h, zero_smul] at hD
  exact D_ne_zero_of_separating hy hD.symm
end Separating
section ExtendScalars
variable {k' F' : Type*} [Field k'] [Field F'] [SMul k k'] [Algebra k F'] [Algebra k' F']
variable [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
theorem TauCeti.derivativeOfSeparating_algebraMap {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (hx' : Transcendental k' (algebraMap F F' x))
    [Algebra.IsSeparable k'⟮algebraMap F F' x⟯ F'] (y : F) :
    derivativeOfSeparating hx' (algebraMap F F' y) =
      algebraMap F F' (derivativeOfSeparating hx y) := by
  have h := (((derivativeOfSeparating hx').restrictScalars k).compAlgebraMap F)
    |>.apply_eq_derivativeOfSeparating_smul hx y
  simp only [Derivation.compAlgebraMap_apply, Derivation.restrictScalars_apply,
    derivativeOfSeparating_self] at h
  rw [h, Algebra.smul_def, mul_one]
end ExtendScalars
@[simp]
theorem TauCeti.derivativeOfSeparating_eq_zero_iff [CharZero k] [Algebra.IsSeparable k⟮x⟯ F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hx : Transcendental k x) (y : F) :
    derivativeOfSeparating hx y = 0 ↔ ∃ a : k, algebraMap k F a = y := by
  constructor
  · intro hy
    by_cases halg : IsAlgebraic k y
    · let _ := hex
      exact IsIntegrallyClosedIn.isIntegral_iff.mp halg.isIntegral
    · let _ := hF.finiteDimensional_adjoin halg
      have hDy : D k F y = 0 := by
        rw [← derivativeOfSeparating_smul_D hx y, hy, zero_smul]
      exact False.elim (D_ne_zero_of_separating halg hDy)
  · rintro ⟨a, rfl⟩
    exact (derivativeOfSeparating hx).map_algebraMap a
section TranscendentalDimension
variable [Algebra.EssFiniteType k F] [Algebra.Transcendental k F]
theorem TauCeti.transcendental_and_isSeparable_adjoin_of_D_ne_zero (h : finrank F Ω[F⁄k] = 1) {y : F}
    (hy : D k F y ≠ 0) : Transcendental k y ∧ Algebra.IsSeparable k⟮y⟯ F := by
  have : Algebra.EssFiniteType k⟮y⟯ F := .of_comp k k⟮y⟯ F
  have := isSeparable_of_finrank_kaehlerDifferential_eq_one h
    (y := IntermediateField.AdjoinSimple.gen k y) (by simpa using hy)
  exact ⟨transcendental_of_isAlgebraic_adjoin, this⟩
theorem TauCeti.finrank_kaehlerDifferential_eq_one_iff :
    finrank F Ω[F⁄k] = 1 ↔ ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, _⟩ ↦ finrank_kaehlerDifferential_eq_one_of_separating hx⟩
  obtain ⟨y, hy⟩ : ∃ y : F, D k F y ≠ 0 := by
    by_contra! H
    have := nontrivial_kaehlerDifferential (k := k) (F := F)
    refine (top_ne_bot : (⊤ : Submodule F Ω[F⁄k]) ≠ ⊥) ?_
    rw [← KaehlerDifferential.span_range_derivation k F, Submodule.span_eq_bot]
    rintro _ ⟨z, rfl⟩
    exact H z
  exact ⟨y, transcendental_and_isSeparable_adjoin_of_D_ne_zero h hy⟩
theorem TauCeti.two_le_finrank_kaehlerDifferential_iff :
    2 ≤ finrank F Ω[F⁄k] ↔ ∀ x : F, Transcendental k x → ¬ Algebra.IsSeparable k⟮x⟯ F := by
  have := finrank_kaehlerDifferential_pos (k := k) (F := F)
  have h2 : 2 ≤ finrank F Ω[F⁄k] ↔ ¬ finrank F Ω[F⁄k] = 1 := by omega
  rw [h2, finrank_kaehlerDifferential_eq_one_iff (k := k) (F := F)]
  simp only [not_exists, not_and]
theorem TauCeti.two_le_finrank_kaehlerDifferential_of_pow_mem (q : ℕ) [ExpChar k q] {α : F}
    (hα : α ∉ (algebraMap k F).range) {n : ℕ} (hn : α ^ q ^ n ∈ (algebraMap k F).range) :
    2 ≤ finrank F Ω[F⁄k] :=
  (two_le_finrank_kaehlerDifferential_iff (k := k) (F := F)).mpr fun _ hx ↦
    not_isSeparable_adjoin_of_pow_mem q hα hn hx
end TranscendentalDimension
variable [PerfectField k]
namespace TauCeti.IsFunctionField
@[simp]
theorem isSeparable_adjoin_iff_D_ne_zero (hF : IsFunctionField k F) :
    Algebra.IsSeparable k⟮x⟯ F ↔ D k F x ≠ 0 := by
  have : Algebra.EssFiniteType k F := hF.essFiniteType
  have : Algebra.Transcendental k F := trdeg_ne_zero_iff.mp (hF.trdeg_eq_one ▸ one_ne_zero)
  have hdim : finrank F Ω[F⁄k] = 1 := by
    obtain ⟨y, hy, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
    let _ := hsep
    exact finrank_kaehlerDifferential_eq_one_of_separating hy
  refine ⟨fun hsep ↦ ?_, fun hDx ↦
    (transcendental_and_isSeparable_adjoin_of_D_ne_zero hdim hDx).2⟩
  let _ := hsep
  exact D_ne_zero_of_separating transcendental_of_isAlgebraic_adjoin
end TauCeti.IsFunctionField
end
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.InvariantDifferential
section
section
open Polynomial Polynomial.Bivariate
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] (E : WeierstrassCurve.Affine F)
noncomputable def invariantDifferentialDenom : E.FunctionField :=
  2 * genericY E + algebraMap F E.FunctionField E.a₁ * genericX E +
    algebraMap F E.FunctionField E.a₃
theorem invariantDifferentialDenom_def :
    invariantDifferentialDenom E =
      2 * genericY E + algebraMap F E.FunctionField E.a₁ * genericX E +
        algebraMap F E.FunctionField E.a₃ :=
  (rfl)
theorem invariantDifferentialDenom_eq_evalEval_polynomialY :
    invariantDifferentialDenom E =
      (E⁄E.FunctionField).toAffine.polynomialY.evalEval (genericX E) (genericY E) := by
  rw [evalEval_polynomialY]
  simp only [invariantDifferentialDenom_def, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
theorem invariantDifferentialDenom_eq_algebraMap_mk_polynomialY :
    invariantDifferentialDenom E =
      algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.mk E E.polynomialY) := by
  have h := evalEval_genericX_genericY E E.polynomialY
  rw [← WeierstrassCurve.Affine.map_polynomialY] at h
  rw [invariantDifferentialDenom_eq_evalEval_polynomialY, ← h]
  simp only [WeierstrassCurve.baseChange]
@[simp]
theorem invariantDifferentialDenom_ne_zero [E.IsElliptic] :
    invariantDifferentialDenom E ≠ 0 := by
  rw [invariantDifferentialDenom_eq_evalEval_polynomialY]
  exact evalEval_polynomialY_genericX_genericY_ne_zero E
theorem invariantDifferentialDenom_sq :
    invariantDifferentialDenom E ^ 2 = aeval (genericX E) E.Ψ₂Sq := by
  have h := (den_duplication_eq (equation_genericX_genericY E)).symm
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆] at h
  simp only [invariantDifferentialDenom_def, WeierstrassCurve.Ψ₂Sq, map_add, map_mul, map_pow,
    aeval_X, aeval_C, map_ofNat]
  linear_combination h
noncomputable def invariantDifferential :
    KaehlerDifferential F E.FunctionField :=
  (invariantDifferentialDenom E)⁻¹ • KaehlerDifferential.D F E.FunctionField (genericX E)
theorem invariantDifferential_def :
    invariantDifferential E =
      (invariantDifferentialDenom E)⁻¹ •
        KaehlerDifferential.D F E.FunctionField (genericX E) :=
  (rfl)
@[simp]
theorem invariantDifferential_ne_zero [E.IsElliptic] : invariantDifferential E ≠ 0 := by
  rw [invariantDifferential_def]
  exact smul_ne_zero (inv_ne_zero (invariantDifferentialDenom_ne_zero E))
    (TauCeti.D_ne_zero_of_separating (transcendental_genericX E))
theorem span_invariantDifferential_eq_top [E.IsElliptic] :
    Submodule.span E.FunctionField {invariantDifferential E} = ⊤ := by
  rw [invariantDifferential_def,
    Submodule.span_singleton_smul_eq
      (IsUnit.mk0 _ (inv_ne_zero (invariantDifferentialDenom_ne_zero E))),
    TauCeti.span_D_eq_top_of_separating (transcendental_genericX E)]
noncomputable def invariantDifferentialBasis [E.IsElliptic] :
    Module.Basis Unit E.FunctionField (KaehlerDifferential F E.FunctionField) :=
  (TauCeti.kaehlerBasisOfSeparating (transcendental_genericX E)).unitsSMul
    (fun _ => Units.mk0 (invariantDifferentialDenom E)⁻¹
      (inv_ne_zero (invariantDifferentialDenom_ne_zero E)))
@[simp]
theorem invariantDifferentialBasis_apply [E.IsElliptic] (i : Unit) :
    invariantDifferentialBasis E i = invariantDifferential E :=
  by
    rw [invariantDifferentialBasis, Module.Basis.unitsSMul_apply,
      TauCeti.kaehlerBasisOfSeparating_apply, Units.smul_def]
    exact (invariantDifferential_def E).symm
theorem existsUnique_smul_invariantDifferential [E.IsElliptic]
    (η : KaehlerDifferential F E.FunctionField) :
    ∃! c : E.FunctionField, c • invariantDifferential E = η := by
  have hmem : η ∈ Submodule.span E.FunctionField {invariantDifferential E} := by
    rw [span_invariantDifferential_eq_top E]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨c, hc, fun c' hc' => ?_⟩
  have h := hc'.trans hc.symm
  rw [← sub_eq_zero, ← sub_smul] at h
  rcases smul_eq_zero.mp h with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd h' (invariantDifferential_ne_zero E)
@[simp]
theorem zsmul_invariantDifferential_eq_zero_iff [E.IsElliptic] (n : ℤ) :
    n • invariantDifferential E = 0 ↔ (n : F) = 0 := by
  rw [← Int.cast_smul_eq_zsmul E.FunctionField n (invariantDifferential E),
    smul_eq_zero, or_iff_left (invariantDifferential_ne_zero E)]
  rw [← map_intCast (algebraMap F E.FunctionField) n]
  exact map_eq_zero_iff _ (algebraMap F E.FunctionField).injective
end WeierstrassCurve.Affine
end
end

-- TauCeti.RingTheory.Kaehler.MapSemilinear
section
namespace KaehlerDifferential
variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]
section
noncomputable def mapSemilinear (f : A →ₐ[R] B) : Ω[A⁄R] →ₛₗ[f.toRingHom] Ω[B⁄R] :=
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  { toFun := KaehlerDifferential.map R R A B
    map_add' := map_add _
    map_smul' := fun a ω => by
      rw [LinearMap.map_smul]
      exact (IsScalarTower.algebraMap_smul B a (KaehlerDifferential.map R R A B ω)).symm }
@[simp]
theorem mapSemilinear_D (f : A →ₐ[R] B) (x : A) : mapSemilinear f (D R A x) = D R B (f x) :=
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  KaehlerDifferential.map_D R R A B x
@[simp]
theorem mapSemilinear_smul (f : A →ₐ[R] B) (a : A) (ω : Ω[A⁄R]) :
    mapSemilinear f (a • ω) = f a • mapSemilinear f ω :=
  (mapSemilinear f).map_smulₛₗ a ω
theorem mapSemilinear_id :
    (mapSemilinear (AlgHom.id R A) : Ω[A⁄R] →ₗ[A] Ω[A⁄R]) = LinearMap.id :=
  LinearMap.ext_on (span_range_derivation R A) <| by
    rintro _ ⟨x, rfl⟩; exact mapSemilinear_D _ x
@[simp]
theorem mapSemilinear_id_apply (ω : Ω[A⁄R]) : mapSemilinear (AlgHom.id R A) ω = ω :=
  DFunLike.congr_fun mapSemilinear_id ω
theorem mapSemilinear_comp (f : B →ₐ[R] C) (g : A →ₐ[R] B) :
    mapSemilinear (f.comp g) = (mapSemilinear f).comp (mapSemilinear g) :=
  LinearMap.ext_on (span_range_derivation R A) <| by
    rintro _ ⟨x, rfl⟩
    rw [mapSemilinear_D, LinearMap.comp_apply, mapSemilinear_D, mapSemilinear_D, AlgHom.comp_apply]
@[simp]
theorem mapSemilinear_comp_apply (f : B →ₐ[R] C) (g : A →ₐ[R] B) (ω : Ω[A⁄R]) :
    mapSemilinear (f.comp g) ω = mapSemilinear f (mapSemilinear g ω) :=
  DFunLike.congr_fun (mapSemilinear_comp f g) ω
@[simp]
theorem mapSemilinear_apply_symm_apply (e : A ≃ₐ[R] B) (ω : Ω[B⁄R]) :
    mapSemilinear e.toAlgHom (mapSemilinear e.symm.toAlgHom ω) = ω := by
  rw [← mapSemilinear_comp_apply, AlgEquiv.comp_symm, mapSemilinear_id_apply]
@[simp]
theorem mapSemilinear_symm_apply_apply (e : A ≃ₐ[R] B) (ω : Ω[A⁄R]) :
    mapSemilinear e.symm.toAlgHom (mapSemilinear e.toAlgHom ω) = ω :=
  mapSemilinear_apply_symm_apply e.symm ω
private theorem span_singleton_D_apply_eq_top_of_eq_top (e : A ≃ₐ[R] B) {a : A}
    (h : Submodule.span A {D R A a} = ⊤) : Submodule.span B {D R B (e a)} = ⊤ := by
  refine eq_top_iff.mpr fun ξ _ ↦ Submodule.mem_span_singleton.mpr ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (h ▸ Submodule.mem_top : mapSemilinear e.symm.toAlgHom ξ ∈ Submodule.span A {D R A a})
  refine ⟨e c, ?_⟩
  rw [← mapSemilinear_apply_symm_apply e ξ, ← hc, mapSemilinear_smul, mapSemilinear_D,
    AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply]
theorem span_singleton_D_apply_eq_top_iff (e : A ≃ₐ[R] B) (a : A) :
    Submodule.span B {D R B (e a)} = ⊤ ↔ Submodule.span A {D R A a} = ⊤ :=
  ⟨fun h ↦ by simpa using span_singleton_D_apply_eq_top_of_eq_top e.symm h,
    span_singleton_D_apply_eq_top_of_eq_top e⟩
@[simp]
theorem mapSemilinear_toAlgHom_apply [Algebra A B] [IsScalarTower R A B] (ω : Ω[A⁄R]) :
    mapSemilinear (IsScalarTower.toAlgHom R A B) ω = KaehlerDifferential.map R R A B ω := by
  induction (span_range_derivation R A ▸ Submodule.mem_top :
      ω ∈ Submodule.span A (Set.range (D R A))) using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨x, rfl⟩ := hω
    rw [mapSemilinear_D, KaehlerDifferential.map_D, IsScalarTower.toAlgHom_apply]
  | zero => rw [map_zero, map_zero]
  | add ω₁ ω₂ _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | smul a ω _ ih =>
    rw [mapSemilinear_smul, LinearMap.map_smul, ih]
    exact IsScalarTower.algebraMap_smul B a _
end
end KaehlerDifferential
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential
section
section
open WeierstrassCurve.Affine
namespace TauCeti.Isogeny
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
noncomputable def pullbackDifferential (φ : Isogeny W₁ W₂) :
    KaehlerDifferential F W₂.FunctionField →ₗ[F] KaehlerDifferential F W₁.FunctionField where
  toFun := KaehlerDifferential.mapSemilinear φ.fieldPullback
  map_add' := map_add _
  map_smul' c η := by
    rw [RingHom.id_apply, ← algebraMap_smul W₂.FunctionField c η,
      KaehlerDifferential.mapSemilinear_smul, AlgHom.commutes, algebraMap_smul]
theorem pullbackDifferential_apply (φ : Isogeny W₁ W₂)
    (η : KaehlerDifferential F W₂.FunctionField) :
    φ.pullbackDifferential η = KaehlerDifferential.mapSemilinear φ.fieldPullback η :=
  (rfl)
@[simp]
theorem pullbackDifferential_D (φ : Isogeny W₁ W₂) (f : W₂.FunctionField) :
    φ.pullbackDifferential (KaehlerDifferential.D F W₂.FunctionField f) =
      KaehlerDifferential.D F W₁.FunctionField (φ.fieldPullback f) := by
  rw [pullbackDifferential_apply]
  exact KaehlerDifferential.mapSemilinear_D φ.fieldPullback f
@[simp]
theorem pullbackDifferential_smul (φ : Isogeny W₁ W₂) (c : W₂.FunctionField)
    (η : KaehlerDifferential F W₂.FunctionField) :
    φ.pullbackDifferential (c • η) = φ.fieldPullback c • φ.pullbackDifferential η := by
  rw [pullbackDifferential_apply, pullbackDifferential_apply]
  exact KaehlerDifferential.mapSemilinear_smul φ.fieldPullback c η
@[simp]
theorem pullbackDifferential_id (W : WeierstrassCurve.Affine F) :
    (Isogeny.id W).pullbackDifferential = LinearMap.id :=
  LinearMap.ext fun η ↦ by
    rw [pullbackDifferential_apply, id_fieldPullback, KaehlerDifferential.mapSemilinear_id_apply,
      LinearMap.id_apply]
@[simp]
theorem pullbackDifferential_comp {W₃ : WeierstrassCurve.Affine F} (ψ : Isogeny W₂ W₃)
    (φ : Isogeny W₁ W₂) :
    (ψ.comp φ).pullbackDifferential = φ.pullbackDifferential ∘ₗ ψ.pullbackDifferential :=
  LinearMap.ext fun η ↦ by
    rw [LinearMap.comp_apply, pullbackDifferential_apply, pullbackDifferential_apply,
      pullbackDifferential_apply, comp_fieldPullback, KaehlerDifferential.mapSemilinear_comp_apply]
theorem fieldPullback_invariantDifferentialDenom [W₂.IsElliptic] (φ : Isogeny W₁ W₂) :
    φ.fieldPullback (invariantDifferentialDenom W₂) =
      (W₂⁄W₁.FunctionField).toAffine.polynomialY.evalEval
        (Point.xCoord φ.pullback.tautologicalPoint)
        (Point.yCoord φ.pullback.tautologicalPoint) := by
  simp only [invariantDifferentialDenom_def, map_add, map_mul, map_ofNat, AlgHom.commutes,
    evalEval_polynomialY, CoordinatePullback.xCoord_tautologicalPoint,
    CoordinatePullback.yCoord_tautologicalPoint, genericX_def, genericY_def,
    fieldPullback_algebraMap, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rfl
theorem evalEval_polynomialY_tautologicalPoint_ne_zero [W₂.IsElliptic] (φ : Isogeny W₁ W₂) :
    (W₂⁄W₁.FunctionField).toAffine.polynomialY.evalEval (Point.xCoord φ.pullback.tautologicalPoint)
      (Point.yCoord φ.pullback.tautologicalPoint) ≠ 0 := by
  rw [← fieldPullback_invariantDifferentialDenom]
  exact (map_ne_zero φ.fieldPullback).2 (invariantDifferentialDenom_ne_zero W₂)
theorem pullbackDifferential_invariantDifferential [W₂.IsElliptic] (φ : Isogeny W₁ W₂) :
    φ.pullbackDifferential (invariantDifferential W₂) =
      ((W₂⁄W₁.FunctionField).toAffine.polynomialY.evalEval
          (Point.xCoord φ.pullback.tautologicalPoint)
          (Point.yCoord φ.pullback.tautologicalPoint))⁻¹ •
        KaehlerDifferential.D F W₁.FunctionField (Point.xCoord φ.pullback.tautologicalPoint) := by
  simp only [invariantDifferential_def, pullbackDifferential_smul, pullbackDifferential_D, map_inv₀,
    fieldPullback_invariantDifferentialDenom, CoordinatePullback.xCoord_tautologicalPoint,
    genericX_def, fieldPullback_algebraMap, AdjoinRoot.mk_C]
@[simp]
theorem pullbackDifferential_negIsogeny_invariantDifferential (W : WeierstrassCurve.Affine F) :
    (negIsogeny W).pullbackDifferential (invariantDifferential W) = -invariantDifferential W := by
  rw [invariantDifferential_def, pullbackDifferential_smul, pullbackDifferential_D, map_inv₀,
    fieldPullback_negIsogeny_genericX, ← neg_smul, neg_inv]
  congr 2
  simp only [invariantDifferentialDenom_def, map_add, map_mul, map_ofNat, AlgHom.commutes,
    fieldPullback_negIsogeny_genericX, fieldPullback_negIsogeny_genericY, negY,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
  ring
theorem kaehlerDifferentialMap_eq_pullbackDifferential (φ : Isogeny W₁ W₂)
    [Algebra W₂.FunctionField W₁.FunctionField] [IsScalarTower F W₂.FunctionField W₁.FunctionField]
    (h : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z)
    (η : KaehlerDifferential F W₂.FunctionField) :
    KaehlerDifferential.map F F W₂.FunctionField W₁.FunctionField η = φ.pullbackDifferential η := by
  rw [pullbackDifferential_apply, ← KaehlerDifferential.mapSemilinear_toAlgHom_apply]
  exact congrArg (fun f : W₂.FunctionField →ₐ[F] W₁.FunctionField ↦
    KaehlerDifferential.mapSemilinear f η) (AlgHom.ext h)
private theorem separableByOneForm {A B : Type*} [Field A] [Field B]
    [Algebra F A] [Algebra F B] [Algebra A B] [IsScalarTower F A B] [FiniteDimensional A B]
    (f : A →ₐ[F] B) [FiniteDimensional f.fieldRange B] (hf : ∀ z, algebraMap A B z = f z)
    (u : KaehlerDifferential F A) (v : KaehlerDifferential F B)
    (he : KaehlerDifferential.map F F A B u = v)
    (hu : Submodule.span A {u} = ⊤)
    (hd : Module.finrank B (KaehlerDifferential F B) = 1) :
    Algebra.IsSeparable f.fieldRange B ↔ v ≠ 0 := by
  have hsep : Algebra.IsSeparable f.fieldRange B ↔ Algebra.IsSeparable A B := by
    rw [← Field.finSepDegree_eq_finrank_iff, ← Field.finSepDegree_eq_finrank_iff,
      f.finSepDegree_fieldRange hf, f.finrank_fieldRange hf]
  have hunr : Algebra.IsSeparable A B ↔ Subsingleton (KaehlerDifferential A B) := by
    rw [← Algebra.FormallyUnramified.iff_isSeparable, Algebra.formallyUnramified_iff]
  rw [hsep, hunr, TauCeti.subsingleton_kaehlerDifferential_iff_range_mapBaseChange_eq_top F A B,
    TauCeti.range_mapBaseChange_eq_span_singleton F A B u hu, he]
  exact TauCeti.span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one hd v
theorem isSeparable_iff_pullbackDifferential_ne_zero [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁ W₂) :
    Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField ↔
      φ.pullbackDifferential (invariantDifferential W₂) ≠ 0 := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  have halg : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z :=
    RingHom.congr_fun (RingHom.algebraMap_toAlgebra φ.fieldPullback.toRingHom)
  have : IsScalarTower F W₂.FunctionField W₁.FunctionField :=
    φ.isScalarTower_of_algebraMap_eq_fieldPullback halg
  have : FiniteDimensional W₂.FunctionField W₁.FunctionField :=
    φ.finiteDimensional_functionField halg
  exact separableByOneForm φ.fieldPullback halg (invariantDifferential W₂)
    (φ.pullbackDifferential (invariantDifferential W₂))
    (kaehlerDifferentialMap_eq_pullbackDifferential φ halg (invariantDifferential W₂))
    ((Submodule.span_singleton_eq_top_iff W₂.FunctionField _).mpr fun η ↦
      (existsUnique_smul_invariantDifferential W₂ η).exists)
    (TauCeti.finrank_kaehlerDifferential_eq_one_of_separating (transcendental_genericX W₁))
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
section
section
open WeierstrassCurve
namespace WeierstrassCurve.Affine.Point
variable {R K M : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M] [Module R M]
  [Module K M] {W : WeierstrassCurve R} (D : Derivation R K M) [DecidableEq K]
  {P Q : (W⁄K).toAffine.Point}
theorem derivation_xCoord_add (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P + Q ≠ 0)
    (huP : xCoord P ≠ xCoord Q → (W⁄K).toAffine.polynomialY.evalEval (xCoord P) (yCoord P) ≠ 0)
    (huQ : xCoord P ≠ xCoord Q → (W⁄K).toAffine.polynomialY.evalEval (xCoord Q) (yCoord Q) ≠ 0) :
    D (xCoord (P + Q)) =
      (W⁄K).toAffine.polynomialY.evalEval (xCoord (P + Q)) (yCoord (P + Q)) •
        (((W⁄K).toAffine.polynomialY.evalEval (xCoord P) (yCoord P))⁻¹ • D (xCoord P) +
          ((W⁄K).toAffine.polynomialY.evalEval (xCoord Q) (yCoord Q))⁻¹ • D (xCoord Q)) := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ : ∃ x y h, P = some x y h := ⟨_, _, _, (some_coords hP).symm⟩
  obtain ⟨x₂, y₂, h₂, rfl⟩ : ∃ x y h, Q = some x y h := ⟨_, _, _, (some_coords hQ).symm⟩
  have hxy : ¬(x₁ = x₂ ∧ y₁ = (W⁄K).toAffine.negY x₂ y₂) := fun hxy ↦
    h (add_of_Y_eq hxy.1 hxy.2)
  rw [add_some hxy]
  simp only [xCoord_some, yCoord_some] at huP huQ ⊢
  exact derivation_addX_slope D h₁.left h₂.left hxy huP huQ
theorem inv_smul_derivation_xCoord_add (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P + Q ≠ 0)
    (huP : xCoord P ≠ xCoord Q → (W⁄K).toAffine.polynomialY.evalEval (xCoord P) (yCoord P) ≠ 0)
    (huQ : xCoord P ≠ xCoord Q → (W⁄K).toAffine.polynomialY.evalEval (xCoord Q) (yCoord Q) ≠ 0)
    (hu : (W⁄K).toAffine.polynomialY.evalEval (xCoord (P + Q)) (yCoord (P + Q)) ≠ 0) :
    ((W⁄K).toAffine.polynomialY.evalEval (xCoord (P + Q)) (yCoord (P + Q)))⁻¹ •
        D (xCoord (P + Q)) =
      ((W⁄K).toAffine.polynomialY.evalEval (xCoord P) (yCoord P))⁻¹ • D (xCoord P) +
        ((W⁄K).toAffine.polynomialY.evalEval (xCoord Q) (yCoord Q))⁻¹ • D (xCoord Q) := by
  rw [derivation_xCoord_add D hP hQ h huP huQ, smul_smul, inv_mul_cancel₀ hu, one_smul]
end WeierstrassCurve.Affine.Point
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
section
section
open WeierstrassCurve.Affine
namespace TauCeti.Isogeny
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
namespace Hom
open scoped Classical in
noncomputable def pullbackDifferential (f : Hom W₁ W₂) :
    KaehlerDifferential F W₂.FunctionField →ₗ[F] KaehlerDifferential F W₁.FunctionField :=
  if hf : f = 0 then 0 else (toIsogeny hf).pullbackDifferential
@[simp]
theorem pullbackDifferential_zero : (0 : Hom W₁ W₂).pullbackDifferential = 0 :=
  dite_eq_left_of_eq_true (eq_true rfl)
@[simp]
theorem pullbackDifferential_ofIsogeny (φ : Isogeny W₁ W₂) :
    (ofIsogeny φ).pullbackDifferential = φ.pullbackDifferential := by
  rw [pullbackDifferential, dite_eq_right_of_eq_false (eq_false (ofIsogeny_ne_zero φ)),
    toIsogeny_ofIsogeny]
@[simp]
theorem pullbackDifferential_id (W : WeierstrassCurve.Affine F) :
    (Hom.id W).pullbackDifferential = LinearMap.id := by
  rw [id_def, pullbackDifferential_ofIsogeny, Isogeny.pullbackDifferential_id]
@[simp]
theorem pullbackDifferential_comp {W₃ : WeierstrassCurve.Affine F} (g : Hom W₂ W₃) (f : Hom W₁ W₂) :
    (g.comp f).pullbackDifferential = f.pullbackDifferential ∘ₗ g.pullbackDifferential := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp only [Hom.comp_zero, pullbackDifferential_zero, LinearMap.zero_comp]
  rcases eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
  · simp only [Hom.zero_comp, pullbackDifferential_zero, LinearMap.comp_zero]
  rw [ofIsogeny_comp_ofIsogeny, pullbackDifferential_ofIsogeny, pullbackDifferential_ofIsogeny,
    pullbackDifferential_ofIsogeny, Isogeny.pullbackDifferential_comp]
@[simp]
theorem pullbackDifferential_pow (f : Hom W₁ W₁) (n : ℕ) :
    (f ^ n).pullbackDifferential = f.pullbackDifferential ^ n := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [pow_succ', mul_def, pullbackDifferential_comp, ih,
      ← Module.End.mul_eq_comp, ← pow_succ]
@[simp]
theorem pullbackDifferential_neg_invariantDifferential (f : Hom W₁ W₂) :
    (-f).pullbackDifferential (invariantDifferential W₂) =
      -f.pullbackDifferential (invariantDifferential W₂) := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · rw [neg_zero, pullbackDifferential_zero, LinearMap.zero_apply]; simp
  · rw [neg_ofIsogeny, pullbackDifferential_ofIsogeny, pullbackDifferential_ofIsogeny,
      Isogeny.pullbackDifferential_comp, LinearMap.comp_apply,
      pullbackDifferential_negIsogeny_invariantDifferential, map_neg]
variable [W₂.IsElliptic]
@[simp]
theorem pullbackDifferential_add_invariantDifferential (f g : Hom W₁ W₂) :
    (f + g).pullbackDifferential (invariantDifferential W₂) =
      f.pullbackDifferential (invariantDifferential W₂) +
        g.pullbackDifferential (invariantDifferential W₂) := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · rw [zero_add, pullbackDifferential_zero, LinearMap.zero_apply, zero_add]
  rcases eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
  · rw [add_zero, pullbackDifferential_zero, LinearMap.zero_apply, add_zero]
  by_cases h : φ.pullback.tautologicalPoint + ψ.pullback.tautologicalPoint = 0
  ·
    have hψ : ofIsogeny ψ = -ofIsogeny φ := tautologicalPoint_injective (by
      rw [tautologicalPoint_neg, tautologicalPoint_ofIsogeny, tautologicalPoint_ofIsogeny,
        eq_neg_iff_add_eq_zero, add_comm]
      exact h)
    rw [hψ, add_neg_cancel, pullbackDifferential_zero, LinearMap.zero_apply,
      pullbackDifferential_neg_invariantDifferential, add_neg_cancel]
  ·
    set χ : Isogeny W₁ W₂ := ⟨φ.pullback.add ψ.pullback h,
      CoordinatePullback.mapsInfinity_add _ _ φ.mapsInfinity ψ.mapsInfinity h⟩ with hχ
    have hχP : χ.pullback.tautologicalPoint =
        φ.pullback.tautologicalPoint + ψ.pullback.tautologicalPoint :=
      CoordinatePullback.tautologicalPoint_add _ _ h
    have hu := evalEval_polynomialY_tautologicalPoint_ne_zero χ
    rw [hχP] at hu
    simp only [ofIsogeny_add_ofIsogeny φ ψ h, ← hχ, pullbackDifferential_ofIsogeny,
      pullbackDifferential_invariantDifferential, hχP]
    exact Point.inv_smul_derivation_xCoord_add (KaehlerDifferential.D F W₁.FunctionField)
      (CoordinatePullback.tautologicalPoint_ne_zero _)
      (CoordinatePullback.tautologicalPoint_ne_zero _) h
      (fun _ ↦ evalEval_polynomialY_tautologicalPoint_ne_zero φ)
      (fun _ ↦ evalEval_polynomialY_tautologicalPoint_ne_zero ψ) hu
@[simp]
theorem pullbackDifferential_sub_invariantDifferential (f g : Hom W₁ W₂) :
    (f - g).pullbackDifferential (invariantDifferential W₂) =
      f.pullbackDifferential (invariantDifferential W₂) -
        g.pullbackDifferential (invariantDifferential W₂) := by
  rw [sub_eq_add_neg, pullbackDifferential_add_invariantDifferential,
    pullbackDifferential_neg_invariantDifferential, sub_eq_add_neg]
@[simp]
theorem pullbackDifferential_zsmul_invariantDifferential (f : Hom W₁ W₂) (n : ℤ) :
    (n • f).pullbackDifferential (invariantDifferential W₂) =
      n • f.pullbackDifferential (invariantDifferential W₂) := by
  induction n using Int.induction_on with
  | zero => simp [pullbackDifferential_zero]
  | succ k ih =>
    rw [add_smul, one_smul, pullbackDifferential_add_invariantDifferential, ih, add_smul, one_smul]
  | pred k ih =>
    rw [sub_smul, one_smul, pullbackDifferential_sub_invariantDifferential, ih, sub_smul, one_smul]
theorem pullbackDifferential_zsmul_id_invariantDifferential (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (n : ℤ) :
    (n • Hom.id W).pullbackDifferential (invariantDifferential W) =
      n • invariantDifferential W := by
  rw [pullbackDifferential_zsmul_invariantDifferential, pullbackDifferential_id,
    LinearMap.id_apply]
variable {W : WeierstrassCurve.Affine F} [W.IsElliptic]
theorem
  pullbackDifferential_zsmul_sub_zsmul_id_invariantDifferential_of_pullbackDifferential_eq_zero
    {f : Hom W W}
    (hf : f.pullbackDifferential (invariantDifferential W) = 0) (r s : ℤ) :
    (r • f - s • id W).pullbackDifferential (invariantDifferential W) =
      -s • invariantDifferential W := by
  simp only [pullbackDifferential_sub_invariantDifferential,
    pullbackDifferential_zsmul_invariantDifferential, hf,
    pullbackDifferential_id, LinearMap.id_apply, smul_zero, zero_sub, neg_smul]
theorem zsmul_sub_zsmul_id_ne_zero_of_pullbackDifferential_eq_zero {f : Hom W W}
    (hf : f.pullbackDifferential (invariantDifferential W) = 0) (r s : ℤ)
    (hs : (s : F) ≠ 0) : r • f - s • id W ≠ 0 := by
  intro h
  have hω :=
    pullbackDifferential_zsmul_sub_zsmul_id_invariantDifferential_of_pullbackDifferential_eq_zero
      hf r s
  rw [h, pullbackDifferential_zero, LinearMap.zero_apply] at hω
  exact hs ((zsmul_invariantDifferential_eq_zero_iff W s).mp (by
    simpa using hω.symm))
theorem isSeparable_toIsogeny_zsmul_sub_zsmul_id_iff_of_pullbackDifferential_eq_zero {f : Hom W W}
    (hf : f.pullbackDifferential (invariantDifferential W) = 0) (r s : ℤ)
    (h : r • f - s • id W ≠ 0) :
    Algebra.IsSeparable (toIsogeny h).fieldPullback.fieldRange W.FunctionField ↔
      (s : F) ≠ 0 := by
  rw [isSeparable_iff_pullbackDifferential_ne_zero,
    ← pullbackDifferential_ofIsogeny, ofIsogeny_toIsogeny,
    pullbackDifferential_zsmul_sub_zsmul_id_invariantDifferential_of_pullbackDifferential_eq_zero
      hf]
  simp [zsmul_invariantDifferential_eq_zero_iff]
end Hom
end TauCeti.Isogeny
end
end

-- TauCeti.FieldTheory.IntermediateField.ExtendRight
section
section
namespace IntermediateField
variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M]
theorem extendRight_eq_map (F : IntermediateField K L) :
    F.extendRight M = F.map (IsScalarTower.toAlgHom K L M) := rfl
theorem extendRight_le_iff {F : IntermediateField K L} {E : IntermediateField K M} :
    F.extendRight M ≤ E ↔ ∀ x ∈ F, algebraMap L M x ∈ E := by
  rw [extendRight_eq_map]
  exact IntermediateField.map_le_iff_le_comap
theorem extendRight_adjoin_le_iff {s : Set L} {E : IntermediateField K M} :
    (adjoin K s).extendRight M ≤ E ↔ ∀ x ∈ s, algebraMap L M x ∈ E := by
  rw [extendRight_le_iff]
  refine ⟨fun h x hx => h x (subset_adjoin K s hx), fun h x hx => ?_⟩
  have hsub : adjoin K s ≤ E.comap (IsScalarTower.toAlgHom K L M) :=
    adjoin_le_iff.mpr h
  exact hsub hx
@[simp]
theorem extendRight_adjoin_simple_le_iff {g : L} {E : IntermediateField K M} :
    (adjoin K {g}).extendRight M ≤ E ↔ algebraMap L M g ∈ E := by
  rw [extendRight_adjoin_le_iff, Set.forall_mem_singleton]
end IntermediateField
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.AdjoinTower
section
section
open Polynomial IntermediateField
open scoped RatFunc
namespace WeierstrassCurve.Affine
variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
theorem extendRight_le_ratFuncRange (F : IntermediateField K (RatFunc K)) :
    F.extendRight W.FunctionField ≤ ratFuncRange W := by
  rw [ratFuncRange_eq_map, IntermediateField.extendRight_eq_map]
  exact IntermediateField.map_mono _ le_top
@[simp]
theorem relfinrank_extendRight (F : IntermediateField K (RatFunc K)) :
    relfinrank (F.extendRight W.FunctionField) (ratFuncRange W) =
      Module.finrank F (RatFunc K) := by
  rw [ratFuncRange_eq_map, IntermediateField.extendRight_eq_map, relfinrank_map_map,
    relfinrank_top_right]
@[simp]
theorem finrank_extendRight (F : IntermediateField K (RatFunc K)) :
    Module.finrank (F.extendRight W.FunctionField) W.FunctionField =
      2 * Module.finrank F (RatFunc K) := by
  rw [← relfinrank_mul_finrank_top (extendRight_le_ratFuncRange W F),
    relfinrank_extendRight, finrank_ratFuncRange, Nat.mul_comm]
private theorem finrank_of_relfinrank_extendRight {F : IntermediateField K (RatFunc K)}
    {L : IntermediateField K W.FunctionField} (hle : F.extendRight W.FunctionField ≤ L)
    (h : relfinrank (F.extendRight W.FunctionField) L = 2) :
    Module.finrank L W.FunctionField = Module.finrank F (RatFunc K) := by
  have htower := relfinrank_mul_finrank_top hle
  rw [h, finrank_extendRight] at htower
  exact Nat.eq_of_mul_eq_mul_left two_pos htower
theorem extendRight_adjoin_eq_map_ratFuncRange {W' : WeierstrassCurve.Affine K} {g : RatFunc K}
    (f : W'.FunctionField →ₐ[K] W.FunctionField)
    (hf : f (algebraMap K[X] W'.FunctionField X) = algebraMap (RatFunc K) W.FunctionField g) :
    (adjoin K {g}).extendRight W.FunctionField = (ratFuncRange W').map f := by
  rw [IntermediateField.extendRight_eq_map, ratFuncRange_eq_map,
    IntermediateField.map_map, ← RatFunc.adjoin_X]
  simp only [IntermediateField.adjoin_map, Set.image_singleton, AlgHom.coe_comp,
    Function.comp_apply, toAlgHom_ratFuncX, hf]
  rw [IsScalarTower.coe_toAlgHom']
theorem finrank_fieldRange_of_apply_X_eq {W' : WeierstrassCurve.Affine K} {g : RatFunc K}
    (f : W'.FunctionField →ₐ[K] W.FunctionField)
    (hf : f (algebraMap K[X] W'.FunctionField X) = algebraMap (RatFunc K) W.FunctionField g) :
    Module.finrank f.fieldRange W.FunctionField = Module.finrank (adjoin K {g}) (RatFunc K) := by
  have h := extendRight_adjoin_eq_map_ratFuncRange W f hf
  refine finrank_of_relfinrank_extendRight W ?_ ?_
  · rw [h, AlgHom.fieldRange_eq_map]
    exact IntermediateField.map_mono _ le_top
  · rw [h, relfinrank_map_ratFuncRange_fieldRange]
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.RatFuncDegree
section
section
open Polynomial
namespace WeierstrassCurve
variable {F : Type*} [Field F] (W : WeierstrassCurve F)
@[simp]
theorem finrank_adjoin_Φ_div_ΨSq (n : ℤ) (hΔ : n ≠ 0 → W.Δ ≠ 0) :
    Module.finrank
      (IntermediateField.adjoin F
        {algebraMap F[X] (RatFunc F) (W.Φ n) / algebraMap F[X] (RatFunc F) (W.ΨSq n)})
      (RatFunc F) = n.natAbs ^ 2 := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · rw [WeierstrassCurve.ΨSq_zero, map_zero, div_zero, RatFunc.finrank_eq_max_natDegree]
    simp
  have hΨ : W.ΨSq n ≠ 0 := W.ΨSq_ne_zero_of_Δ_ne_zero (hΔ hn) hn
  have hcop : IsCoprime (W.Φ n) (W.ΨSq n) := W.isCoprime_Φ_ΨSq n (hΔ hn)
  have hgu : IsUnit (gcd (W.Φ n) (W.ΨSq n)) := gcd_isUnit_iff_isRelPrime.mpr hcop.isRelPrime
  obtain ⟨c, hc, hgcd⟩ := Polynomial.isUnit_iff.mp hgu
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc.ne_zero
  rw [RatFunc.finrank_eq_max_natDegree, RatFunc.num_div, RatFunc.denom_div _ hΨ]
  set g := gcd (W.Φ n) (W.ΨSq n)
  have hΨdiv : W.ΨSq n / g ≠ 0 := by
    rw [← hgcd, Polynomial.div_C]
    exact mul_ne_zero hΨ (Polynomial.C_ne_zero.mpr hcinv)
  have hlc : (W.ΨSq n / g).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hΨdiv)
  have hΦnd : (C (W.ΨSq n / g).leadingCoeff⁻¹ * (W.Φ n / g)).natDegree = (W.Φ n).natDegree := by
    rw [Polynomial.natDegree_C_mul hlc, ← hgcd, Polynomial.div_C,
      Polynomial.natDegree_mul_C hcinv]
  have hΨnd : (C (W.ΨSq n / g).leadingCoeff⁻¹ * (W.ΨSq n / g)).natDegree =
      (W.ΨSq n).natDegree := by
    rw [Polynomial.natDegree_C_mul hlc, ← hgcd, Polynomial.div_C,
      Polynomial.natDegree_mul_C hcinv]
  rw [hΦnd, hΨnd, W.natDegree_Φ n]
  exact max_eq_left ((W.natDegree_ΨSq_le n).trans (Nat.sub_le _ _))
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.DivisionPolynomialTower
section
section
open Polynomial IntermediateField
open scoped RatFunc
namespace WeierstrassCurve
variable {F : Type*} [Field F] (W : WeierstrassCurve F)
noncomputable def ratFuncAdjoinΦDivΨSqRange (n : ℤ) :
    IntermediateField F W.toAffine.FunctionField :=
  (adjoin F {algebraMap F[X] (RatFunc F) (W.Φ n)
    / algebraMap F[X] (RatFunc F) (W.ΨSq n)}).extendRight W.toAffine.FunctionField
@[simp]
theorem ratFuncAdjoinΦDivΨSqRange_le_iff {n : ℤ}
    {L : IntermediateField F W.toAffine.FunctionField} :
    ratFuncAdjoinΦDivΨSqRange W n ≤ L ↔
      algebraMap (RatFunc F) W.toAffine.FunctionField
        (algebraMap F[X] (RatFunc F) (W.Φ n) / algebraMap F[X] (RatFunc F) (W.ΨSq n)) ∈ L := by
  rw [ratFuncAdjoinΦDivΨSqRange, IntermediateField.extendRight_adjoin_simple_le_iff]
theorem algebraMap_Φ_div_ΨSq_mem_ratFuncAdjoinΦDivΨSqRange (n : ℤ) :
    algebraMap (RatFunc F) W.toAffine.FunctionField
        (algebraMap F[X] (RatFunc F) (W.Φ n) / algebraMap F[X] (RatFunc F) (W.ΨSq n)) ∈
      ratFuncAdjoinΦDivΨSqRange W n :=
  (ratFuncAdjoinΦDivΨSqRange_le_iff W).mp le_rfl
@[simp]
theorem relfinrank_ratFuncAdjoinΦDivΨSqRange (n : ℤ) (hΔ : n ≠ 0 → W.Δ ≠ 0) :
    relfinrank (ratFuncAdjoinΦDivΨSqRange W n) W.toAffine.ratFuncRange = n.natAbs ^ 2 := by
  rw [ratFuncAdjoinΦDivΨSqRange, Affine.relfinrank_extendRight,
    W.finrank_adjoin_Φ_div_ΨSq n hΔ]
@[simp]
theorem finrank_ratFuncAdjoinΦDivΨSqRange (n : ℤ) (hΔ : n ≠ 0 → W.Δ ≠ 0) :
    Module.finrank (ratFuncAdjoinΦDivΨSqRange W n) W.toAffine.FunctionField =
      2 * n.natAbs ^ 2 := by
  rw [ratFuncAdjoinΦDivΨSqRange, Affine.finrank_extendRight,
    W.finrank_adjoin_Φ_div_ΨSq n hΔ]
theorem finrank_fieldRange_of_apply_X_eq_Φ_div_ΨSq {W' : Affine F} {n : ℤ} (hΔ : n ≠ 0 → W.Δ ≠ 0)
    (f : W'.FunctionField →ₐ[F] W.toAffine.FunctionField)
    (hf : f (algebraMap F[X] W'.FunctionField X) =
      algebraMap (RatFunc F) W.toAffine.FunctionField
        (algebraMap F[X] (RatFunc F) (W.Φ n) / algebraMap F[X] (RatFunc F) (W.ΨSq n))) :
    Module.finrank f.fieldRange W.toAffine.FunctionField = n.natAbs ^ 2 := by
  rw [Affine.finrank_fieldRange_of_apply_X_eq W.toAffine f hf,
    W.finrank_adjoin_Φ_div_ΨSq n hΔ]
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
section
section
open Polynomial
open scoped RatFunc
namespace TauCeti.Isogeny
variable {F : Type*} [Field F] (W : WeierstrassCurve F)
@[simp]
theorem fieldPullback_mulByIntIsogeny_X [W.IsElliptic] {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) :
    (mulByIntIsogeny W hn).fieldPullback (algebraMap F[X] W.toAffine.FunctionField X) =
      algebraMap (RatFunc F) W.toAffine.FunctionField
        (algebraMap F[X] (RatFunc F) (W.Φ n) / algebraMap F[X] (RatFunc F) (W.ΨSq n)) := by
  simp only [IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing
      W.toAffine.FunctionField, fieldPullback_algebraMap, mulByIntIsogeny_pullback,
    AdjoinRoot.algebraMap_eq, mulByIntPullback_X, mulByIntX_def,
    phiFunctionField_eq_algebraMap, psiFunctionField_sq,
    WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply, map_div₀]
@[simp]
theorem degree_mulByIntIsogeny [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    (mulByIntIsogeny W hn).degree = n.natAbs ^ 2 := by
  rw [degree_def]
  exact W.finrank_fieldRange_of_apply_X_eq_Φ_div_ΨSq (fun _ => W.isUnit_Δ.ne_zero)
    (mulByIntIsogeny W hn).fieldPullback (fieldPullback_mulByIntIsogeny_X W hn)
theorem degree_mulByIntIsogenyOfNeZero [W.IsElliptic] {n : ℤ} (hn : n ≠ 0) :
    (mulByIntIsogenyOfNeZero W hn).degree = n.natAbs ^ 2 :=
  degree_mulByIntIsogeny W _
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.GenericPoint
section
section
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
theorem zsmul_genericPoint_ne_zero [W.IsElliptic] {n : ℤ} (hn : n ≠ 0) :
    n • W.genericPoint ≠ 0 := by
  rw [← TauCeti.Isogeny.tautologicalPoint_mulByIntPullback W
    (TauCeti.Isogeny.psiFunctionField_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero hn)]
  exact TauCeti.CoordinatePullback.tautologicalPoint_ne_zero _
theorem zsmul_genericPoint_injective [W.IsElliptic] :
    Function.Injective fun n : ℤ => n • W.genericPoint :=
  injective_zsmul_iff_not_isOfFinAddOrder.mpr fun h ↦
    let ⟨_k, hk, hz⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp h
    zsmul_genericPoint_ne_zero W hk hz
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Comp
section
section
namespace TauCeti
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
namespace Isogeny
variable [W.IsElliptic]
@[simp]
theorem mulByIntIsogeny_one (h₁ : psiFunctionField W 1 ≠ 0) :
    mulByIntIsogeny W h₁ = Isogeny.id W :=
  Isogeny.ext (CoordinatePullback.tautologicalPoint_injective (by
    rw [mulByIntIsogeny_pullback, tautologicalPoint_mulByIntPullback, Isogeny.id_pullback,
      CoordinatePullback.tautologicalPoint_id, one_zsmul]))
@[simp]
theorem mulByIntIsogeny_comp_mulByIntIsogeny {m n : ℤ}
    (hm : psiFunctionField W m ≠ 0) (hn : psiFunctionField W n ≠ 0)
    (hmn : psiFunctionField W (m * n) ≠ 0) :
    (mulByIntIsogeny W hm).comp (mulByIntIsogeny W hn) = mulByIntIsogeny W hmn :=
  Isogeny.ext (CoordinatePullback.tautologicalPoint_injective (by
    rw [tautologicalPoint_comp, mulByIntIsogeny_pullback, tautologicalPoint_mulByIntPullback,
      map_zsmul, map_mulByIntIsogeny_genericPoint, mulByIntIsogeny_pullback,
      tautologicalPoint_mulByIntPullback, smul_smul]))
@[simp]
theorem mulByIntIsogenyOfNeZero_comp_mulByIntIsogenyOfNeZero {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (mulByIntIsogenyOfNeZero W hm).comp (mulByIntIsogenyOfNeZero W hn) =
      mulByIntIsogenyOfNeZero W (mul_ne_zero hm hn) :=
  mulByIntIsogeny_comp_mulByIntIsogeny W _ _ _
@[simp]
theorem mulByIntIsogeny_neg_one (h : psiFunctionField W (-1) ≠ 0) :
    mulByIntIsogeny W h = negIsogeny W :=
  Isogeny.ext (CoordinatePullback.tautologicalPoint_injective (by
    rw [mulByIntIsogeny_pullback, tautologicalPoint_mulByIntPullback, negIsogeny_pullback,
      tautologicalPoint_negPullback, neg_one_zsmul]))
@[simp]
theorem negIsogeny_comp_mulByIntIsogeny {n : ℤ} (hn : psiFunctionField W n ≠ 0)
    (hneg : psiFunctionField W (-n) ≠ 0) :
    (negIsogeny W).comp (mulByIntIsogeny W hn) = mulByIntIsogeny W hneg := by
  have hone : psiFunctionField W (-1) ≠ 0 :=
    psiFunctionField_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero (neg_ne_zero.2 one_ne_zero)
  have hmul : psiFunctionField W (-1 * n) ≠ 0 := by rwa [neg_one_mul]
  rw [← mulByIntIsogeny_neg_one W hone, mulByIntIsogeny_comp_mulByIntIsogeny W hone hn hmul]
  simp_rw [← neg_one_mul n]
@[simp]
theorem negIsogeny_comp_mulByIntIsogenyOfNeZero {n : ℤ} (hn : n ≠ 0) :
    (negIsogeny W).comp (mulByIntIsogenyOfNeZero W hn) =
      mulByIntIsogenyOfNeZero W (neg_ne_zero.2 hn) :=
  negIsogeny_comp_mulByIntIsogeny W _ _
@[simp]
theorem mulByIntIsogeny_inj {m n : ℤ} (hm : psiFunctionField W m ≠ 0)
    (hn : psiFunctionField W n ≠ 0) :
    mulByIntIsogeny W hm = mulByIntIsogeny W hn ↔ m = n := by
  refine ⟨fun h => ?_, ?_⟩
  · have hgen : m • W.genericPoint = n • W.genericPoint := by
      rw [← tautologicalPoint_mulByIntPullback W hm, ← tautologicalPoint_mulByIntPullback W hn,
        ← mulByIntIsogeny_pullback, ← mulByIntIsogeny_pullback, h]
    exact WeierstrassCurve.Affine.zsmul_genericPoint_injective W hgen
  · rintro rfl
    rfl
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
@[simp]
theorem ofIsogeny_mulByIntIsogeny [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    Hom.ofIsogeny (mulByIntIsogeny W hn) = n • Hom.id W := by
  refine Hom.ext_tautologicalPoint ?_
  simp [Hom.id_def, mulByIntIsogeny_pullback, tautologicalPoint_mulByIntPullback]
variable {W₁ W₂ : WeierstrassCurve.Affine F}
@[simp]
theorem Hom.degree_zsmul [W₂.IsElliptic] (n : ℤ) (f : Hom W₁ W₂) :
    (n • f).degree = n.natAbs ^ 2 * f.degree := by
  have hcomp : n • f = (n • Hom.id W₂).comp f := by rw [Hom.zsmul_comp, Hom.id_comp]
  have hid : (n • Hom.id W₂).degree = n.natAbs ^ 2 := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [zero_smul, Hom.degree_zero, Int.natAbs_zero, Nat.zero_pow two_pos]
    · rw [← ofIsogeny_mulByIntIsogeny W₂
        (psiFunctionField_ne_zero_of_Δ_ne_zero W₂ W₂.isUnit_Δ.ne_zero hn),
        Hom.degree_ofIsogeny, degree_mulByIntIsogeny]
  rw [hcomp, Hom.degree_comp, hid]
@[simp]
theorem Hom.degree_nsmul [W₂.IsElliptic] (n : ℕ) (f : Hom W₁ W₂) :
    (n • f).degree = n ^ 2 * f.degree := by
  rw [← natCast_zsmul f n, Hom.degree_zsmul, Int.natAbs_natCast]
theorem Hom.zsmul_id_injective [W₁.IsElliptic] :
    Function.Injective (fun n : ℤ ↦ n • Hom.id W₁) := by
  intro m n h
  apply WeierstrassCurve.Affine.zsmul_genericPoint_injective W₁
  have ht := congrArg Hom.tautologicalPoint h
  simpa only [Hom.tautologicalPoint_zsmul, Hom.id_def, Hom.tautologicalPoint_ofIsogeny,
    Isogeny.id_pullback, CoordinatePullback.tautologicalPoint_id] using ht
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
theorem pullbackDifferential_mulByIntIsogeny_invariantDifferential [W.IsElliptic] {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) :
    (mulByIntIsogeny W hn).pullbackDifferential (invariantDifferential W) =
      n • invariantDifferential W := by
  rw [← Hom.pullbackDifferential_ofIsogeny, ofIsogeny_mulByIntIsogeny,
    Hom.pullbackDifferential_zsmul_id_invariantDifferential]
@[simp]
theorem isSeparable_mulByIntIsogeny_iff [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    Algebra.IsSeparable (mulByIntIsogeny W hn).fieldPullback.fieldRange W.FunctionField ↔
      (n : F) ≠ 0 := by
  simp [isSeparable_iff_pullbackDifferential_ne_zero,
    pullbackDifferential_mulByIntIsogeny_invariantDifferential W hn,
    zsmul_invariantDifferential_eq_zero_iff]
theorem separableDegree_mulByIntIsogeny [W.IsElliptic] {n : ℤ}
    {hn : psiFunctionField W n ≠ 0} (hchar : (n : F) ≠ 0) :
    (mulByIntIsogeny W hn).separableDegree = n.natAbs ^ 2 := by
  have := (isSeparable_mulByIntIsogeny_iff W hn).2 hchar
  rw [separableDegree_eq_degree_of_isSeparable, degree_mulByIntIsogeny]
theorem dvd_inseparableDegree_mulByIntIsogeny [W.IsElliptic] (p : ℕ) [ExpChar F p] {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) (hchar : (n : F) = 0) :
    p ∣ (mulByIntIsogeny W hn).inseparableDegree := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (mulByIntIsogeny W hn).inseparableDegree = p ^ r :=
    (mulByIntIsogeny W hn).inseparableDegree_def ▸ finInsepDegree_eq_pow _ _ p
  have hne : (mulByIntIsogeny W hn).inseparableDegree ≠ 1 := fun h ↦
    (isSeparable_mulByIntIsogeny_iff W hn).1
      ((inseparableDegree_eq_one_iff_isSeparable _).1 h) hchar
  rw [hr] at hne ⊢
  exact dvd_pow_self p fun h ↦ hne (by rw [h, pow_zero])
private theorem mulByIntIsogenyOfNeZero_pow_zero [W.IsElliptic] {n : ℤ} (hn : n ≠ 0) :
    mulByIntIsogenyOfNeZero W (pow_ne_zero 0 hn) = Isogeny.id W :=
  have h₁ : psiFunctionField W 1 ≠ 0 :=
    psiFunctionField_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero one_ne_zero
  ((mulByIntIsogeny_inj W _ h₁).2 (pow_zero n)).trans (mulByIntIsogeny_one W h₁)
private theorem mulByIntIsogenyOfNeZero_pow_succ [W.IsElliptic] {n : ℤ} (hn : n ≠ 0) (k : ℕ) :
    mulByIntIsogenyOfNeZero W (pow_ne_zero (k + 1) hn) =
      (mulByIntIsogenyOfNeZero W (pow_ne_zero k hn)).comp (mulByIntIsogenyOfNeZero W hn) := by
  rw [mulByIntIsogenyOfNeZero_comp_mulByIntIsogenyOfNeZero]
  exact (mulByIntIsogeny_inj W _ _).2 (pow_succ n k)
theorem inseparableDegree_mulByIntIsogenyOfNeZero_pow [W.IsElliptic] {n : ℤ} (hn : n ≠ 0)
    (k : ℕ) :
    (mulByIntIsogenyOfNeZero W (pow_ne_zero k hn)).inseparableDegree =
      (mulByIntIsogenyOfNeZero W hn).inseparableDegree ^ k := by
  induction k with
  | zero => rw [mulByIntIsogenyOfNeZero_pow_zero W hn, inseparableDegree_id, pow_zero]
  | succ k ih => rw [mulByIntIsogenyOfNeZero_pow_succ W hn, inseparableDegree_comp, ih, pow_succ]
theorem pow_dvd_inseparableDegree_mulByIntIsogenyOfNeZero_pow [W.IsElliptic] (p : ℕ) [ExpChar F p]
    (k : ℕ) :
    p ^ k ∣ (mulByIntIsogenyOfNeZero W
      (pow_ne_zero k (mod_cast expChar_ne_zero F p : (p : ℤ) ≠ 0))).inseparableDegree := by
  rcases ‹ExpChar F p› with _ | ⟨hp⟩
  ·
    rw [one_pow]
    exact one_dvd _
  · rw [inseparableDegree_mulByIntIsogenyOfNeZero_pow W (mod_cast hp.ne_zero) k]
    exact pow_dvd_pow_of_dvd (dvd_inseparableDegree_mulByIntIsogeny W p _ (by simp)) k
theorem separableDegree_mulByIntIsogenyOfNeZero_pow [W.IsElliptic] {n : ℤ} (hn : n ≠ 0)
    (k : ℕ) :
    (mulByIntIsogenyOfNeZero W (pow_ne_zero k hn)).separableDegree =
      (mulByIntIsogenyOfNeZero W hn).separableDegree ^ k := by
  induction k with
  | zero => rw [mulByIntIsogenyOfNeZero_pow_zero W hn, separableDegree_id, pow_zero]
  | succ k ih => rw [mulByIntIsogenyOfNeZero_pow_succ W hn, separableDegree_comp, ih, pow_succ]
end TauCeti.Isogeny
end
end
