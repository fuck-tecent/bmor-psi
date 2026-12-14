import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Localization.Module
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Algebra.Algebra.Equiv
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T32

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors, Chris Birkbeck
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
section
open IntermediateField
section
namespace TauCeti.IntermediateField
variable {F E : Type*} [Field F] [Field E] [Algebra F E] {s : Set E}
theorem algHom_ext_of_adjoin_eq_top {E₂ : Type*} [Semiring E₂] [Algebra F E₂]
    (htop : IntermediateField.adjoin F s = ⊤)
    {σ τ : E →ₐ[F] E₂} (h : ∀ x ∈ s, σ x = τ x) : σ = τ := by
  let e : IntermediateField.adjoin F s ≃ₐ[F] E :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  have key : σ.comp e.toAlgHom = τ.comp e.toAlgHom :=
    IntermediateField.adjoin_algHom_ext F fun x hx => h x hx
  refine AlgHom.ext fun y => ?_
  obtain ⟨z, rfl⟩ := e.surjective y
  exact AlgHom.congr_fun key z
theorem algEquiv_ext_of_adjoin_eq_top (htop : IntermediateField.adjoin F s = ⊤)
    {σ τ : E ≃ₐ[F] E} (h : ∀ x ∈ s, σ x = τ x) : σ = τ :=
  AlgEquiv.ext (AlgHom.ext_iff.mp
    (algHom_ext_of_adjoin_eq_top (E₂ := E) htop (σ := σ.toAlgHom) (τ := τ.toAlgHom) h))
theorem algEquiv_eq_one_of_adjoin_eq_top (htop : IntermediateField.adjoin F s = ⊤)
    {σ : E ≃ₐ[F] E} (hfix : ∀ x ∈ s, σ x = x) : σ = 1 :=
  algEquiv_ext_of_adjoin_eq_top htop (σ := σ) (τ := 1) (by simpa using hfix)
theorem adjoin_image_eq_top_of_ringEquiv {F' E' : Type*} [Field F'] [Field E'] [Algebra F' E']
    (σ : F →+* F') (f : E ≃+* E') (hf : ∀ c, f (algebraMap F E c) = algebraMap F' E' (σ c))
    (htop : IntermediateField.adjoin F s = ⊤) : IntermediateField.adjoin F' (f '' s) = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  have hy : f.symm y ∈ IntermediateField.adjoin F s := htop ▸ IntermediateField.mem_top
  rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hy ⊢
  have hmap : y ∈ (Subfield.closure (Set.range (algebraMap F E) ∪ s)).map (f : E →+* E') :=
    Subfield.mem_map.mpr ⟨f.symm y, hy, f.apply_symm_apply y⟩
  rw [RingHom.map_field_closure] at hmap
  refine Subfield.closure_mono ?_ hmap
  rintro _ ⟨z, ⟨c, rfl⟩ | hz, rfl⟩
  · exact Or.inl ⟨σ c, (hf c).symm⟩
  · exact Or.inr ⟨z, hz, rfl⟩
theorem adjoin_sup_fieldRange_eq_top (K L M : Type*) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] {t : Set M}
    (hadj : IntermediateField.adjoin L t = ⊤) :
    IntermediateField.adjoin K t ⊔ (IsScalarTower.toAlgHom K L M).fieldRange = ⊤ := by
  refine top_le_iff.mp fun x _ ↦ ?_
  have hx : x ∈ IntermediateField.adjoin L t := hadj ▸ IntermediateField.mem_top
  refine IntermediateField.adjoin_induction L (fun y hy ↦ ?_) (fun r ↦ ?_)
    (fun a b _ _ ha hb ↦ add_mem ha hb) (fun a _ ha ↦ inv_mem ha)
    (fun a b _ _ ha hb ↦ mul_mem ha hb) hx
  · exact le_sup_left (α := IntermediateField K M) (IntermediateField.subset_adjoin K t hy)
  · exact le_sup_right (α := IntermediateField K M) ⟨r, rfl⟩
theorem adjoin_range_eq_adjoin_image {K L F M : Type*} [Field K] [Field L] [Field F] [Field M]
    [Algebra K L] [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    (ι : L →ₐ[K] M) {s : Set L} (hs : IntermediateField.adjoin K s = ⊤) :
    IntermediateField.adjoin F (Set.range ι) = IntermediateField.adjoin F (ι '' s) := by
  rw [← AlgHom.coe_fieldRange, AlgHom.fieldRange_eq_map, ← hs, IntermediateField.adjoin_map,
    IntermediateField.adjoin_adjoin_right]
theorem adjoin_gen_eq_top_of_pow_eq {K L Ω : Type*} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] {α : L}
    (hα : IntermediateField.adjoin K {α} = ⊤) {β : Ω} {n : ℕ}
    (hβ : β ^ n = algebraMap L Ω α) :
    IntermediateField.adjoin K {IntermediateField.AdjoinSimple.gen L β} = ⊤ := by
  let γ := IntermediateField.AdjoinSimple.gen L β
  have hpow : γ ^ n = algebraMap L L⟮β⟯ α :=
    Subtype.ext (by simpa [γ] using hβ)
  have hrange : (IsScalarTower.toAlgHom K L L⟮β⟯).fieldRange ≤
      IntermediateField.adjoin K {γ} := by
    rw [← IntermediateField.adjoin_self K (IsScalarTower.toAlgHom K L L⟮β⟯).fieldRange,
      AlgHom.coe_fieldRange,
      adjoin_range_eq_adjoin_image (IsScalarTower.toAlgHom K L L⟮β⟯) hα,
      Set.image_singleton, IntermediateField.adjoin_simple_le_iff]
    rw [IsScalarTower.toAlgHom_apply, ← hpow]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self K γ) n
  have htop := adjoin_sup_fieldRange_eq_top K L L⟮β⟯
    (adjoin_adjoinSimple_gen_eq_top β)
  rwa [sup_eq_left.mpr hrange] at htop
theorem adjoin_range_eq_top_of_fieldRange_sup_fieldRange_eq_top {K E L M : Type*} [Field K]
    [Field E] [Field L] [Field M] [Algebra K E] [Algebra K L] [Algebra E M] [Algebra K M]
    [IsScalarTower K E M] (ι : L →ₐ[K] M)
    (h : (IsScalarTower.toAlgHom K E M).fieldRange ⊔ ι.fieldRange = ⊤) :
    IntermediateField.adjoin E (Set.range ι) = ⊤ := by
  refine IntermediateField.restrictScalars_eq_top_iff.1 (top_le_iff.1 (h ▸ sup_le ?_ ?_))
  · rintro _ ⟨x, rfl⟩
    exact IntermediateField.algebraMap_mem _ x
  · rintro _ ⟨x, rfl⟩
    exact IntermediateField.subset_adjoin E _ ⟨x, rfl⟩
theorem span_range_eq_top_of_adjoin_range_eq_top {R E M : Type*} [CommSemiring R] [Field E]
    [Field M] [Algebra R M] [Algebra E M] [Algebra.IsAlgebraic E M]
    (h : IntermediateField.adjoin E (Set.range (algebraMap R M)) = ⊤) :
    Submodule.span E (Set.range (algebraMap R M)) = ⊤ := by
  have hadj := congrArg IntermediateField.toSubalgebra h
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x, IntermediateField.top_toSubalgebra] at hadj
  have hclosure : (Submonoid.closure (Set.range (algebraMap R M)) : Set M) =
      Set.range (algebraMap R M) := by
    rw [← MonoidHom.coe_mrange, Submonoid.closure_eq]
  rw [← hclosure, ← Algebra.adjoin_eq_span, hadj, Algebra.top_toSubmodule]
section FractionRing
variable {A K L : Type*} [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [IsFractionRing A K]
theorem isFractionRing_algebra_adjoin_of_adjoin_eq_top {s : Set L}
    (h : IntermediateField.adjoin K s = ⊤) :
    IsFractionRing (Algebra.adjoin A s) L := by
  have hinj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  refine .of_field _ _ fun z ↦ ?_
  have hz : z ∈ IntermediateField.adjoin K s := h ▸ trivial
  obtain ⟨r, hr, u, hu, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  obtain ⟨⟨a, ha⟩, har⟩ := multiple_mem_adjoin_of_mem_localization_adjoin
    (nonZeroDivisors A) K s r hr
  obtain ⟨⟨b, hb⟩, hbu⟩ := multiple_mem_adjoin_of_mem_localization_adjoin
    (nonZeroDivisors A) K s u hu
  have : Nontrivial A := (algebraMap A K).domain_nontrivial
  have ha0 : algebraMap A L a ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero ha)
  have hb0 : algebraMap A L b ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hb)
  refine ⟨algebraMap A _ b * ⟨_, har⟩, algebraMap A _ a * ⟨_, hbu⟩, ?_⟩
  simp only [map_mul, ← IsScalarTower.algebraMap_apply, Subalgebra.algebraMap_apply,
    Submonoid.smul_def, Algebra.smul_def]
  rw [mul_left_comm (algebraMap A L a), mul_div_mul_left _ _ hb0, mul_div_mul_left _ _ ha0]
end FractionRing
variable {R S K L : Type*} [CommSemiring R] [CommRing S] [Field K] [Field L] [Algebra R S]
  [Algebra R K] [Algebra R L] [Algebra S L] [Algebra K L] [IsScalarTower R S L]
  [IsScalarTower R K L] [IsFractionRing S L]
theorem adjoin_eq_top_of_algebra_adjoin_eq_top {β : S} (h : Algebra.adjoin R {β} = ⊤) :
    IntermediateField.adjoin K {algebraMap S L β} = ⊤ := by
  have key : ∀ s : S, algebraMap S L s ∈ IntermediateField.adjoin K {algebraMap S L β} := by
    have hle : Algebra.adjoin R ({β} : Set S) ≤
        ((IntermediateField.adjoin K {algebraMap S L β}).toSubalgebra.restrictScalars R).comap
          (IsScalarTower.toAlgHom R S L) :=
      Algebra.adjoin_le fun _ hx => hx ▸ IntermediateField.subset_adjoin K _ rfl
    exact fun s => hle (h.ge Algebra.mem_top)
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨s, t, -, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  exact div_mem (key s) (key t)
end TauCeti.IntermediateField
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois
section
section
open scoped WeierstrassCurve
namespace WeierstrassCurve
variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
  (W : WeierstrassCurve F) [W.IsElliptic]
noncomputable def pointGaloisAction :
    (K ≃ₐ[F] K) →* Multiplicative (AddAut ((W⁄K).toAffine.Point)) where
  toFun e := Multiplicative.ofAdd (Affine.Point.mapEquiv W e)
  map_one' := congrArg Multiplicative.ofAdd (Affine.Point.mapEquiv_refl W)
  map_mul' e f := congrArg Multiplicative.ofAdd (Affine.Point.mapEquiv_trans W f e)
omit [W.IsElliptic] in
@[simp]
theorem pointGaloisAction_apply (e : K ≃ₐ[F] K)
    (P : (W⁄K).toAffine.Point) :
    Multiplicative.toAdd (W.pointGaloisAction e) P = Affine.Point.map e.toAlgHom P := by
  simp [pointGaloisAction]
noncomputable def torsionGaloisAction (N : ℤ) :
    (K ≃ₐ[F] K) →*
      Multiplicative (AddAut (AddSubgroup.torsionBy ((W⁄K).toAffine.Point) N)) where
  toFun e := Multiplicative.ofAdd ((Affine.Point.mapEquiv W e).torsionByCongr N)
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext P
    rw [toAdd_ofAdd, AddEquiv.torsionByCongr_apply_coe, toAdd_one, AddAut.zero_apply]
    exact DFunLike.congr_fun (Affine.Point.mapEquiv_refl W) P.1
  map_mul' e f := by
    apply Multiplicative.toAdd.injective
    ext P
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, AddAut.add_apply,
      AddEquiv.torsionByCongr_apply_coe, AddEquiv.torsionByCongr_apply_coe,
      AddEquiv.torsionByCongr_apply_coe]
    exact DFunLike.congr_fun (Affine.Point.mapEquiv_trans W f e) P.1
omit [W.IsElliptic] in
@[simp]
theorem torsionGaloisAction_apply_coe (N : ℤ) (e : K ≃ₐ[F] K)
    (P : AddSubgroup.torsionBy (W⁄K).toAffine.Point N) :
    ((Multiplicative.toAdd (W.torsionGaloisAction N e) P :
      AddSubgroup.torsionBy (W⁄K).toAffine.Point N) : (W⁄K).toAffine.Point) =
      Multiplicative.toAdd (W.pointGaloisAction e) P := by
  simp [torsionGaloisAction]
omit [W.IsElliptic] in
variable {W} in
theorem Affine.Point.algEquiv_eq_one_of_adjoin_coords_eq_top {S : Set (W⁄K).toAffine.Point}
    (hS : IntermediateField.adjoin F (Affine.Point.xCoord '' S ∪ Affine.Point.yCoord '' S) = ⊤)
    {σ : K ≃ₐ[F] K} (hσ : ∀ Q ∈ S, Affine.Point.map σ.toAlgHom Q = Q) : σ = 1 := by
  refine TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top hS ?_
  rintro _ (⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩)
  · simpa using congrArg Affine.Point.xCoord (hσ Q hQ)
  · simpa using congrArg Affine.Point.yCoord (hσ Q hQ)
omit [W.IsElliptic] in
variable {W} in
theorem Affine.Point.map_map_val_eq_map_val_map_restrictNormal (σ : K ≃ₐ[F] K)
    (M : IntermediateField F K) [Normal F M] [DecidableEq M] (R : (W⁄M).toAffine.Point) :
    Affine.Point.map σ.toAlgHom (Affine.Point.map M.val R) =
      Affine.Point.map M.val (Affine.Point.map (σ.restrictNormal M).toAlgHom R) := by
  rw [Affine.Point.map_map, Affine.Point.map_map]
  exact congrArg (Affine.Point.map · R)
    (AlgHom.ext fun x ↦ (AlgEquiv.restrictNormal_commutes σ M x).symm)
omit [W.IsElliptic] in
variable {W} in
theorem Affine.Point.exists_finiteDimensional_normal_map_val_eq [Normal F K]
    (P : (W⁄K).toAffine.Point) :
    ∃ M : IntermediateField F K, FiniteDimensional F M ∧ Normal F M ∧
      ∀ [DecidableEq M], ∃ Q : (W⁄M).toAffine.Point, Affine.Point.map M.val Q = P := by
  set E := IntermediateField.adjoin F {Affine.Point.xCoord P, Affine.Point.yCoord P}
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin fun x _ ↦
    Algebra.IsIntegral.isIntegral x
  set M := IntermediateField.normalClosure F E K
  have hEM : E ≤ M := IntermediateField.le_normalClosure E
  refine ⟨M, inferInstance, inferInstance, (Affine.Point.exists_map_eq_iff P M.val).mpr
    ⟨⟨⟨_, hEM (IntermediateField.subset_adjoin F _ (Set.mem_insert _ _))⟩, rfl⟩,
      ⟨⟨_, hEM (IntermediateField.subset_adjoin F _ (Set.mem_insert_of_mem _ rfl))⟩, rfl⟩⟩⟩
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.Basic
section
section
open Polynomial
open scoped Polynomial.Bivariate WeierstrassCurve
namespace WeierstrassCurve
variable {F K : Type*} [Field F] [Field K] [Algebra F K] (W : WeierstrassCurve F)
noncomputable def functionFieldGaloisAction :
    (K ≃ₐ[F] K) →* ((W⁄K).toAffine.FunctionField ≃+* (W⁄K).toAffine.FunctionField) :=
  (IsFractionRing.ringEquivOfRingEquivHom (W⁄K).toAffine.CoordinateRing
    (W⁄K).toAffine.FunctionField).comp (coordinateRingGaloisAction W)
@[simp]
theorem functionFieldGaloisAction_symm (σ : K ≃ₐ[F] K) :
    (functionFieldGaloisAction W σ).symm = functionFieldGaloisAction W σ.symm :=
  (map_inv (functionFieldGaloisAction W) σ).symm
@[simp]
theorem functionFieldGaloisAction_algebraMap_coordinateRing (σ : K ≃ₐ[F] K)
    (z : (W⁄K).toAffine.CoordinateRing) :
    functionFieldGaloisAction W σ
        (algebraMap (W⁄K).toAffine.CoordinateRing (W⁄K).toAffine.FunctionField z) =
      algebraMap (W⁄K).toAffine.CoordinateRing (W⁄K).toAffine.FunctionField
        (coordinateRingGaloisAction W σ z) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ z
theorem functionFieldGaloisAction_algebraMap_mk (σ : K ≃ₐ[F] K) (p : K[X][Y]) :
    functionFieldGaloisAction W σ
        (algebraMap (W⁄K).toAffine.CoordinateRing (W⁄K).toAffine.FunctionField
          (Affine.CoordinateRing.mk _ p)) =
      algebraMap (W⁄K).toAffine.CoordinateRing (W⁄K).toAffine.FunctionField
        (Affine.CoordinateRing.mk _ (p.map (mapRingHom σ))) := by
  rw [functionFieldGaloisAction_algebraMap_coordinateRing, coordinateRingGaloisAction_mk]
@[simp]
theorem functionFieldGaloisAction_algebraMap (σ : K ≃ₐ[F] K) (a : K) :
    functionFieldGaloisAction W σ
        (algebraMap K (W⁄K).toAffine.FunctionField a) =
      algebraMap K (W⁄K).toAffine.FunctionField (σ a) := by
  rw [IsScalarTower.algebraMap_apply K (W⁄K).toAffine.CoordinateRing
    (W⁄K).toAffine.FunctionField, functionFieldGaloisAction_algebraMap_coordinateRing,
    coordinateRingGaloisAction_algebraMap, ← IsScalarTower.algebraMap_apply]
@[simp]
theorem functionFieldGaloisAction_genericX (σ : K ≃ₐ[F] K) :
    functionFieldGaloisAction W σ (W⁄K).toAffine.genericX = (W⁄K).toAffine.genericX := by
  rw [Affine.genericX_def, functionFieldGaloisAction_algebraMap_mk, Polynomial.map_C,
    coe_mapRingHom, Polynomial.map_X]
@[simp]
theorem functionFieldGaloisAction_genericY (σ : K ≃ₐ[F] K) :
    functionFieldGaloisAction W σ (W⁄K).toAffine.genericY = (W⁄K).toAffine.genericY := by
  rw [Affine.genericY_def, functionFieldGaloisAction_algebraMap_mk, Polynomial.map_X]
@[simp]
theorem functionFieldGaloisAction_map_algebraMap (σ : K ≃ₐ[F] K)
    (z : W.toAffine.FunctionField) :
    functionFieldGaloisAction W σ
        (Affine.FunctionField.map W.toAffine (algebraMap F K) z) =
      Affine.FunctionField.map W.toAffine (algebraMap F K) z := by
  have hmap_const (a : F) :
      Affine.FunctionField.map W.toAffine (algebraMap F K)
          (algebraMap F W.toAffine.FunctionField a) =
        algebraMap K (W⁄K).toAffine.FunctionField (algebraMap F K a) :=
    Affine.FunctionField.map_algebraMap W.toAffine (algebraMap F K) a
  have hmap_x :
      Affine.FunctionField.map W.toAffine (algebraMap F K) W.toAffine.genericX =
        (W⁄K).toAffine.genericX :=
    Affine.FunctionField.map_genericX W.toAffine (algebraMap F K)
  have hmap_y :
      Affine.FunctionField.map W.toAffine (algebraMap F K) W.toAffine.genericY =
        (W⁄K).toAffine.genericY :=
    Affine.FunctionField.map_genericY W.toAffine (algebraMap F K)
  let m : W.toAffine.FunctionField →+* (W⁄K).toAffine.FunctionField :=
    Affine.FunctionField.map W.toAffine (algebraMap F K)
  have h : (functionFieldGaloisAction W σ).toRingHom.comp m = m := by
    apply Affine.FunctionField.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply]
      change functionFieldGaloisAction W σ
          (Affine.FunctionField.map W.toAffine (algebraMap F K)
            (algebraMap F W.toAffine.FunctionField a)) =
        Affine.FunctionField.map W.toAffine (algebraMap F K)
          (algebraMap F W.toAffine.FunctionField a)
      rw [hmap_const, functionFieldGaloisAction_algebraMap]
      exact congrArg (algebraMap K (W⁄K).toAffine.FunctionField) (σ.commutes a)
    · simp only [RingHom.comp_apply]
      change functionFieldGaloisAction W σ
          (Affine.FunctionField.map W.toAffine (algebraMap F K) W.toAffine.genericX) =
        Affine.FunctionField.map W.toAffine (algebraMap F K) W.toAffine.genericX
      rw [hmap_x, functionFieldGaloisAction_genericX]
    · simp only [RingHom.comp_apply]
      change functionFieldGaloisAction W σ
          (Affine.FunctionField.map W.toAffine (algebraMap F K) W.toAffine.genericY) =
        Affine.FunctionField.map W.toAffine (algebraMap F K) W.toAffine.genericY
      rw [hmap_y, functionFieldGaloisAction_genericY]
  exact RingHom.congr_fun h z
variable [DecidableEq K] [W.IsElliptic]
private theorem functionFieldGaloisAction_translation_genericX (σ : K ≃ₐ[F] K) {x y : K}
    (h : (W⁄K).toAffine.Nonsingular x y) :
    functionFieldGaloisAction W σ
        (Affine.translation (W⁄K).toAffine (Affine.Point.equivBaseChangeSelf _ (.some x y h))
          (W⁄K).toAffine.genericX) =
      Affine.translation (W⁄K).toAffine
        (Affine.Point.equivBaseChangeSelf _
          (Multiplicative.toAdd (W.pointGaloisAction σ) (.some x y h)))
        (W⁄K).toAffine.genericX := by
  rw [Affine.Point.equivBaseChangeSelf_some, pointGaloisAction_apply, Affine.Point.map_some,
    Affine.Point.equivBaseChangeSelf_some, Affine.translation_apply_genericX_some,
    Affine.translation_apply_genericX_some,
    Affine.slope_of_X_ne (Affine.genericX_ne_algebraMap _ x),
    Affine.slope_of_X_ne (Affine.genericX_ne_algebraMap _ _)]
  simp [Affine.addX]
private theorem functionFieldGaloisAction_translation_genericY (σ : K ≃ₐ[F] K) {x y : K}
    (h : (W⁄K).toAffine.Nonsingular x y) :
    functionFieldGaloisAction W σ
        (Affine.translation (W⁄K).toAffine (Affine.Point.equivBaseChangeSelf _ (.some x y h))
          (W⁄K).toAffine.genericY) =
      Affine.translation (W⁄K).toAffine
        (Affine.Point.equivBaseChangeSelf _
          (Multiplicative.toAdd (W.pointGaloisAction σ) (.some x y h)))
        (W⁄K).toAffine.genericY := by
  rw [Affine.Point.equivBaseChangeSelf_some, pointGaloisAction_apply, Affine.Point.map_some,
    Affine.Point.equivBaseChangeSelf_some, Affine.translation_apply_genericY_some,
    Affine.translation_apply_genericY_some,
    Affine.slope_of_X_ne (Affine.genericX_ne_algebraMap _ x),
    Affine.slope_of_X_ne (Affine.genericX_ne_algebraMap _ _)]
  simp [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX]
@[simp]
theorem functionFieldGaloisAction_translation (σ : K ≃ₐ[F] K)
    (P : (W⁄K).toAffine.Point) (z : (W⁄K).toAffine.FunctionField) :
    functionFieldGaloisAction W σ
        (Affine.translation (W⁄K).toAffine (Affine.Point.equivBaseChangeSelf _ P) z) =
      Affine.translation (W⁄K).toAffine
        (Affine.Point.equivBaseChangeSelf _ (Multiplicative.toAdd (W.pointGaloisAction σ) P))
        (functionFieldGaloisAction W σ z) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  have key :
      RingHom.comp (functionFieldGaloisAction W σ).toRingHom (Affine.translation (W⁄K).toAffine
          (Affine.Point.equivBaseChangeSelf _ (.some x y h))).toRingEquiv.toRingHom =
        RingHom.comp (Affine.translation (W⁄K).toAffine (Affine.Point.equivBaseChangeSelf _
            (Multiplicative.toAdd (W.pointGaloisAction σ) (.some x y h)))).toRingEquiv.toRingHom
          (functionFieldGaloisAction W σ).toRingHom :=
    Affine.FunctionField.ringHom_ext (fun a ↦ by simp)
      (by simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        AlgEquiv.coe_toRingEquiv, functionFieldGaloisAction_genericX] using
        functionFieldGaloisAction_translation_genericX W σ h)
      (by simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        AlgEquiv.coe_toRingEquiv, functionFieldGaloisAction_genericY] using
        functionFieldGaloisAction_translation_genericY W σ h)
  simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv] using RingHom.congr_fun key z
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
section
section
open WeierstrassCurve WeierstrassCurve.Affine
namespace TauCeti
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable (W₁ W₂ : WeierstrassCurve F)
namespace CoordinatePullback
noncomputable def galoisConj
  (φ : CoordinatePullback (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    CoordinatePullback (W₁⁄K).toAffine (W₂⁄K).toAffine where
  toRingHom := (W₁.functionFieldGaloisAction σ).toRingHom.comp
    (φ.toRingHom.comp (W₂.coordinateRingGaloisAction σ.symm).toRingHom)
  commutes' a := by simp
@[simp]
theorem galoisConj_apply
    (φ : CoordinatePullback (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K)
    (z : (W₂⁄K).toAffine.CoordinateRing) :
    φ.galoisConj W₁ W₂ σ z =
      W₁.functionFieldGaloisAction σ
        (φ (W₂.coordinateRingGaloisAction σ.symm z)) :=
  (rfl)
@[simp]
theorem galoisConj_one
    (φ : CoordinatePullback (W₁⁄K).toAffine (W₂⁄K).toAffine) :
    φ.galoisConj W₁ W₂ 1 = φ := by
  apply CoordinateRing.algHom_ext <;> simp
@[simp]
theorem galoisConj_galoisConj
    (φ : CoordinatePullback (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ τ : K ≃ₐ[F] K) :
    (φ.galoisConj W₁ W₂ τ).galoisConj W₁ W₂ σ =
      φ.galoisConj W₁ W₂ (σ * τ) := by
  apply CoordinateRing.algHom_ext <;> simp
theorem MapsInfinity.galoisConj
    {φ : CoordinatePullback (W₁⁄K).toAffine (W₂⁄K).toAffine} (hφ : φ.MapsInfinity)
    (σ : K ≃ₐ[F] K) : (φ.galoisConj W₁ W₂ σ).MapsInfinity := by
  rw [mapsInfinity_iff_isIntegralElem_genericX]
  have hX := (mapsInfinity_iff_isIntegralElem_genericX φ).mp hφ
  have hcomm :
      (φ.galoisConj W₁ W₂ σ).toRingHom.comp
          (W₂.coordinateRingGaloisAction σ).toRingHom =
        (W₁.functionFieldGaloisAction σ).toRingHom.comp φ.toRingHom := by
    apply CoordinateRing.ringHom_ext <;> simp
  apply RingHom.IsIntegralElem.of_comp
    (f := (W₂.coordinateRingGaloisAction σ).toRingHom)
  rw [hcomm]
  simpa using hX.map (W₁.functionFieldGaloisAction σ).toRingHom
end CoordinatePullback
namespace Isogeny
noncomputable def galoisConj
    (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine where
  pullback := φ.pullback.galoisConj W₁ W₂ σ
  mapsInfinity := φ.mapsInfinity.galoisConj W₁ W₂ σ
@[simp]
theorem galoisConj_pullback
    (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    (φ.galoisConj W₁ W₂ σ).pullback = φ.pullback.galoisConj W₁ W₂ σ :=
  (rfl)
@[simp]
theorem galoisConj_fieldPullback
    (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K)
    (z : (W₂⁄K).toAffine.FunctionField) :
    (φ.galoisConj W₁ W₂ σ).fieldPullback
        (W₂.functionFieldGaloisAction σ z) =
      W₁.functionFieldGaloisAction σ (φ.fieldPullback z) := by
  have h :
      (φ.galoisConj W₁ W₂ σ).fieldPullback.toRingHom.comp
          (W₂.functionFieldGaloisAction σ).toRingHom =
        (W₁.functionFieldGaloisAction σ).toRingHom.comp
          φ.fieldPullback.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := (W₂⁄K).toAffine.CoordinateRing)
    intro x
    simp only [RingHom.comp_apply]
    change (φ.galoisConj W₁ W₂ σ).fieldPullback
        (W₂.functionFieldGaloisAction σ
          (algebraMap (W₂⁄K).toAffine.CoordinateRing (W₂⁄K).toAffine.FunctionField x)) =
      W₁.functionFieldGaloisAction σ
        (φ.fieldPullback
          (algebraMap (W₂⁄K).toAffine.CoordinateRing (W₂⁄K).toAffine.FunctionField x))
    rw [
      W₂.functionFieldGaloisAction_algebraMap_coordinateRing,
      fieldPullback_algebraMap, fieldPullback_algebraMap]
    rw [galoisConj_pullback, CoordinatePullback.galoisConj_apply]
    have hσ : σ.symm * σ = 1 := by
      ext a
      exact σ.symm_apply_apply a
    have hx : W₂.coordinateRingGaloisAction σ.symm
        (W₂.coordinateRingGaloisAction σ x) = x := by
      have hmap := congrArg (fun e : (W₂⁄K).toAffine.CoordinateRing ≃+*
          (W₂⁄K).toAffine.CoordinateRing ↦ e x)
        (map_mul (W₂.coordinateRingGaloisAction) σ.symm σ)
      simpa [hσ] using hmap.symm
    exact congrArg (fun y ↦ W₁.functionFieldGaloisAction σ (φ.pullback y)) hx
  exact RingHom.congr_fun h z
theorem galoisConj_eq_iff_fieldPullback_equivariant
    (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    φ.galoisConj W₁ W₂ σ = φ ↔
      ∀ z, W₁.functionFieldGaloisAction σ (φ.fieldPullback z) =
        φ.fieldPullback (W₂.functionFieldGaloisAction σ z) := by
  constructor
  · intro h z
    rw [← galoisConj_fieldPullback W₁ W₂ φ σ, h]
  · intro h
    have hfield : (φ.galoisConj W₁ W₂ σ).fieldPullback = φ.fieldPullback := by
      apply AlgHom.ext
      intro z
      obtain ⟨z, rfl⟩ := (W₂.functionFieldGaloisAction σ).surjective z
      rw [galoisConj_fieldPullback, h]
    apply Isogeny.ext
    apply AlgHom.ext
    intro z
    exact (fieldPullback_algebraMap _ z).symm.trans
      ((congrArg (fun g ↦ g (algebraMap (W₂⁄K).toAffine.CoordinateRing
        (W₂⁄K).toAffine.FunctionField z)) hfield).trans (fieldPullback_algebraMap _ z))
@[simp]
theorem galoisConj_one (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) :
    φ.galoisConj W₁ W₂ 1 = φ :=
  Isogeny.ext <| CoordinatePullback.galoisConj_one W₁ W₂ φ.pullback
@[simp]
theorem galoisConj_galoisConj
    (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ τ : K ≃ₐ[F] K) :
    (φ.galoisConj W₁ W₂ τ).galoisConj W₁ W₂ σ =
      φ.galoisConj W₁ W₂ (σ * τ) :=
  Isogeny.ext <| CoordinatePullback.galoisConj_galoisConj W₁ W₂ φ.pullback σ τ
@[simp]
theorem galoisConj_id (σ : K ≃ₐ[F] K) :
    (Isogeny.id (W₁⁄K).toAffine).galoisConj W₁ W₁ σ =
      Isogeny.id (W₁⁄K).toAffine := by
  apply Isogeny.ext
  apply CoordinateRing.algHom_ext <;> simp
@[simp]
theorem galoisConj_comp (W₃ : WeierstrassCurve F)
    (ψ : Isogeny (W₂⁄K).toAffine (W₃⁄K).toAffine)
    (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    (ψ.comp φ).galoisConj W₁ W₃ σ =
      (ψ.galoisConj W₂ W₃ σ).comp (φ.galoisConj W₁ W₂ σ) := by
  apply Isogeny.ext
  apply CoordinateRing.algHom_ext <;>
    simp only [galoisConj_pullback, CoordinatePullback.galoisConj_apply, comp_pullback,
      AlgHom.comp_apply, galoisConj_fieldPullback]
@[simp]
theorem galoisConj_map_algebraMap
    (φ : Isogeny W₁.toAffine W₂.toAffine) (σ : K ≃ₐ[F] K) :
    (φ.map (algebraMap F K)).galoisConj W₁ W₂ σ = φ.map (algebraMap F K) := by
  apply Isogeny.ext
  have hconj :
      ((φ.map (algebraMap F K)).galoisConj W₁ W₂ σ).pullback =
        (φ.map (algebraMap F K)).pullback.galoisConj W₁ W₂ σ :=
    galoisConj_pullback W₁ W₂ (φ.map (algebraMap F K)) σ
  rw [hconj, map_pullback]
  have hconj_apply (z : (W₂⁄K).toAffine.CoordinateRing) :
      (φ.pullback.map (algebraMap F K)).galoisConj W₁ W₂ σ z =
        W₁.functionFieldGaloisAction σ
          (φ.pullback.map (algebraMap F K)
            (W₂.coordinateRingGaloisAction σ.symm z)) :=
    CoordinatePullback.galoisConj_apply W₁ W₂ (φ.pullback.map (algebraMap F K)) σ z
  have hmap_x :
      φ.pullback.map (algebraMap F K)
          (AdjoinRoot.of (W₂⁄K).toAffine.polynomial Polynomial.X) =
        Affine.FunctionField.map W₁.toAffine (algebraMap F K)
          (φ.pullback (AdjoinRoot.of W₂.toAffine.polynomial Polynomial.X)) :=
    CoordinatePullback.map_of_X φ.pullback (algebraMap F K)
  have hmap_y :
      φ.pullback.map (algebraMap F K) (AdjoinRoot.root (W₂⁄K).toAffine.polynomial) =
        Affine.FunctionField.map W₁.toAffine (algebraMap F K)
          (φ.pullback (AdjoinRoot.root W₂.toAffine.polynomial)) :=
    CoordinatePullback.map_root φ.pullback (algebraMap F K)
  apply CoordinateRing.algHom_ext
  · rw [hconj_apply, coordinateRingGaloisAction_of, Polynomial.map_X, hmap_x,
      W₁.functionFieldGaloisAction_map_algebraMap]
    exact hmap_x.symm
  · rw [hconj_apply, coordinateRingGaloisAction_root, hmap_y,
      W₁.functionFieldGaloisAction_map_algebraMap]
    exact hmap_y.symm
noncomputable def galoisAction :
    (K ≃ₐ[F] K) →* Equiv.Perm (Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) where
  toFun σ :=
    { toFun := fun φ ↦ φ.galoisConj W₁ W₂ σ
      invFun := fun φ ↦ φ.galoisConj W₁ W₂ σ.symm
      left_inv := fun φ ↦
        (galoisConj_galoisConj W₁ W₂ φ σ.symm σ).trans <| by
          have hσ : σ.symm * σ = 1 := by
            ext a
            exact σ.symm_apply_apply a
          rw [hσ]
          exact galoisConj_one W₁ W₂ φ
      right_inv := fun φ ↦
        (galoisConj_galoisConj W₁ W₂ φ σ σ.symm).trans <| by
          have hσ : σ * σ.symm = 1 := by
            ext a
            exact σ.apply_symm_apply a
          rw [hσ]
          exact galoisConj_one W₁ W₂ φ }
  map_one' := Equiv.ext fun φ ↦ galoisConj_one W₁ W₂ φ
  map_mul' σ τ := Equiv.ext fun φ ↦
    (galoisConj_galoisConj W₁ W₂ φ σ τ).symm
@[simp]
theorem galoisAction_apply
    (σ : K ≃ₐ[F] K) (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) :
    galoisAction W₁ W₂ σ φ = φ.galoisConj W₁ W₂ σ :=
  (rfl)
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Basis
section
section
open Polynomial
namespace WeierstrassCurve.Affine.FunctionField
variable {R : Type*} [CommRing R] [IsDomain R] (W : WeierstrassCurve.Affine R)
variable (L : Type*) [Field L] [Algebra R[X] L] [IsFractionRing R[X] L]
  [Algebra L W.FunctionField] [IsScalarTower R[X] L W.FunctionField]
noncomputable def basis : Module.Basis (Fin 2) L W.FunctionField := by
  let f := (IsScalarTower.toAlgHom R[X] W.CoordinateRing W.FunctionField).toLinearMap
  have hli := (CoordinateRing.basis W).linearIndependent.map' f
    (LinearMap.ker_eq_bot.mpr
      (FaithfulSMul.algebraMap_injective W.CoordinateRing W.FunctionField))
  exact basisOfLinearIndependentOfCardEqFinrank
    ((LinearIndependent.iff_fractionRing R[X] L).mp hli) (by simp)
theorem basis_apply (i : Fin 2) :
    basis W L i = algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.basis W i) := by
  simp [basis, coe_basisOfLinearIndependentOfCardEqFinrank]
@[simp]
theorem basis_zero : basis W L 0 = 1 := by simp [basis_apply]
@[simp]
theorem basis_one : basis W L 1 = W.genericY := by simp [basis_apply, genericY_def]
end WeierstrassCurve.Affine.FunctionField
end
end

-- TauCeti.Algebra.Polynomial.Lifts
section
section
namespace Polynomial
variable {A B : Type*} [Semiring A] [Semiring B] {f : A →+* B}
theorem mem_lifts_of_forall_map_eq {S : Set (B ≃+* B)}
    (hS : ∀ c : B, (∀ σ ∈ S, σ c = c) → c ∈ Set.range f) {p : B[X]}
    (hp : ∀ σ ∈ S, p.map (σ : B →+* B) = p) : p ∈ lifts f :=
  (lifts_iff_coeff_lifts p).mpr fun n ↦ hS _ fun σ hσ ↦ by
    simpa using congrArg (fun f : Polynomial B => f.coeff n) (hp σ hσ)
end Polynomial
end
end

-- TauCeti.FieldTheory.RatFunc.Map
section
open scoped Polynomial
open RatFunc
section
namespace TauCeti.RatFunc
variable {K L M : Type*} [Field K] [Field L] [Field M]
noncomputable def mapRingEquiv (σ : K ≃+* L) : RatFunc K ≃+* RatFunc L :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ)
variable (σ : K ≃+* L)
@[simp]
theorem mapRingEquiv_algebraMap (p : K[X]) :
    mapRingEquiv σ (algebraMap K[X] (RatFunc K) p) = algebraMap L[X] (RatFunc L) (p.map σ) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ p
theorem coe_mapRingEquiv : ⇑(mapRingEquiv σ) = mapRingHom (Polynomial.mapRingHom (σ : K →+* L))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ σ.injective)) := by
  funext f
  induction f using RatFunc.induction_on with
  | f p q _ =>
    rw [coe_mapRingHom_eq_coe_map, map_apply_div, map_div₀, mapRingEquiv_algebraMap,
      mapRingEquiv_algebraMap, Polynomial.coe_mapRingHom]
@[simp]
theorem mapRingEquiv_X : mapRingEquiv σ X = X := by
  rw [← algebraMap_X, mapRingEquiv_algebraMap, Polynomial.map_X, algebraMap_X]
@[simp]
theorem mapRingEquiv_C (c : K) : mapRingEquiv σ (C c) = C (σ c) := by
  rw [← algebraMap_C, mapRingEquiv_algebraMap, Polynomial.map_C, RingHom.coe_coe, algebraMap_C]
theorem mapRingEquiv_algebraMap_const (c : K) :
    mapRingEquiv σ (algebraMap K (RatFunc K) c) = algebraMap L (RatFunc L) (σ c) := by
  rw [algebraMap_eq_C, algebraMap_eq_C, mapRingEquiv_C]
@[simp]
theorem mapRingEquiv_refl : mapRingEquiv (RingEquiv.refl K) = RingEquiv.refl (RatFunc K) := by
  have h : Polynomial.mapEquiv (RingEquiv.refl K) = RingEquiv.refl K[X] :=
    RingEquiv.ext fun _ ↦ Polynomial.map_id
  rw [mapRingEquiv, h, IsFractionRing.ringEquivOfRingEquiv_refl]
@[simp]
theorem mapRingEquiv_symm : (mapRingEquiv σ).symm = mapRingEquiv σ.symm := by
  have h : (Polynomial.mapEquiv σ).symm = Polynomial.mapEquiv σ.symm := RingEquiv.ext fun _ ↦ rfl
  rw [mapRingEquiv, mapRingEquiv, IsFractionRing.ringEquivOfRingEquiv_symm, h]
theorem mapRingEquiv_trans (τ : L ≃+* M) :
    mapRingEquiv (σ.trans τ) = (mapRingEquiv σ).trans (mapRingEquiv τ) := by
  have h : Polynomial.mapEquiv (σ.trans τ) =
      (Polynomial.mapEquiv σ).trans (Polynomial.mapEquiv τ) :=
    RingEquiv.ext fun p ↦ by simp [Polynomial.map_map]
  rw [mapRingEquiv, mapRingEquiv, mapRingEquiv, h,
    IsFractionRing.ringEquivOfRingEquiv_comp (RatFunc K) (RatFunc L) (RatFunc M)]
end TauCeti.RatFunc
namespace TauCeti
section Extension
variable {K L F F' : Type*} [Field K] [Field L] [Field F] [Field F']
  [Algebra (RatFunc K) F] [Algebra (RatFunc L) F']
  (σ : K ≃+* L) (τ : F ≃+* F')
  (hτ : ∀ x, τ (algebraMap (RatFunc K) F x) =
    algebraMap (RatFunc L) F' (RatFunc.mapRingEquiv σ x))
include hτ
theorem apply_algebraMap_eq_of_mapRingEquiv [Algebra K F] [Algebra L F']
    [IsScalarTower K (RatFunc K) F] [IsScalarTower L (RatFunc L) F'] (c : K) :
    τ (algebraMap K F c) = algebraMap L F' (σ c) := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) F, hτ,
    RatFunc.mapRingEquiv_algebraMap_const, ← IsScalarTower.algebraMap_apply]
theorem finrank_eq_of_mapRingEquiv :
    Module.finrank (RatFunc L) F' = Module.finrank (RatFunc K) F :=
  (Algebra.finrank_eq_of_equiv_equiv (RatFunc.mapRingEquiv σ) τ
    (RingHom.ext fun x ↦ (hτ x).symm)).symm
end Extension
section Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra (RatFunc K) (RatFunc L)]
  [IsScalarTower K (RatFunc K) (RatFunc L)]
theorem algebraMap_ratFunc_algebraMap_polynomial
    (hX : algebraMap (RatFunc K) (RatFunc L) RatFunc.X = RatFunc.X) (f : K[X]) :
    algebraMap (RatFunc K) (RatFunc L) (algebraMap K[X] (RatFunc K) f) =
      algebraMap L[X] (RatFunc L) (f.map (algebraMap K L)) := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap, ← Polynomial.aeval_algebraMap_apply, hX,
    ← RatFunc.aeval_X_left_eq_algebraMap, Polynomial.aeval_map_algebraMap]
end Polynomial
end TauCeti
namespace RatFunc
open TauCeti.RatFunc
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Algebra (RatFunc F) (RatFunc K)]
  [IsScalarTower F (RatFunc F) (RatFunc K)]
theorem mapRingEquiv_algebraMap_ratFunc
    (hX : algebraMap (RatFunc F) (RatFunc K) RatFunc.X = RatFunc.X)
    {σ : K ≃+* K} (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (w : RatFunc F) :
    mapRingEquiv σ (algebraMap (RatFunc F) (RatFunc K) w) =
      algebraMap (RatFunc F) (RatFunc K) w := by
  have h : (mapRingEquiv σ : RatFunc K →+* RatFunc K).comp
      (algebraMap (RatFunc F) (RatFunc K)) = algebraMap (RatFunc F) (RatFunc K) := by
    refine IsFractionRing.ringHom_ext (A := F[X]) fun p ↦ ?_
    have hp : (p.map (algebraMap F K)).map (σ : K →+* K) = p.map (algebraMap F K) := by
      ext n
      simp [hσ]
    rw [RingHom.comp_apply, RingHom.coe_coe, TauCeti.algebraMap_ratFunc_algebraMap_polynomial hX,
      mapRingEquiv_algebraMap, hp]
  exact congr($h w)
end RatFunc
end
end

-- TauCeti.FieldTheory.RatFunc.NumDenom
section
section
open Polynomial
open scoped nonZeroDivisors
namespace RatFunc
variable {F K : Type*} [Field F] [Field K]
theorem num_denom_eq_of_isCoprime_of_monic {z : RatFunc K} {p q : K[X]}
    (hpq : IsCoprime p q) (hq : q.Monic)
    (hz : z = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) :
    z.num = p ∧ z.denom = q := by
  have hcross := (num_mul_eq_mul_denom_iff hq.ne_zero).2 hz
  have hq_dvd : q ∣ z.denom :=
    hpq.symm.dvd_of_dvd_mul_left ⟨z.num, by simpa [mul_comm] using hcross.symm⟩
  have hdenom : z.denom = q := Polynomial.eq_of_monic_of_associated (monic_denom z) hq
    (associated_of_dvd_dvd ((denom_dvd hq.ne_zero).2 ⟨p, hz⟩) hq_dvd)
  exact ⟨mul_right_cancel₀ hq.ne_zero (hdenom ▸ hcross), hdenom⟩
@[simp]
theorem num_mapRingHom (f : F →+* K)
    (h : F[X]⁰ ≤ K[X]⁰.comap (Polynomial.mapRingHom f)) (z : RatFunc F) :
    (mapRingHom (Polynomial.mapRingHom f) h z).num = z.num.map f := by
  apply (num_denom_eq_of_isCoprime_of_monic
    ((isCoprime_num_denom z).map (Polynomial.mapRingHom f)) ((monic_denom z).map f) ?_).1
  rw [coe_mapRingHom_eq_coe_map]
  exact map_apply (Polynomial.mapRingHom f) h z
@[simp]
theorem denom_mapRingHom (f : F →+* K)
    (h : F[X]⁰ ≤ K[X]⁰.comap (Polynomial.mapRingHom f)) (z : RatFunc F) :
    (mapRingHom (Polynomial.mapRingHom f) h z).denom = z.denom.map f := by
  apply (num_denom_eq_of_isCoprime_of_monic
    ((isCoprime_num_denom z).map (Polynomial.mapRingHom f)) ((monic_denom z).map f) ?_).2
  rw [coe_mapRingHom_eq_coe_map]
  exact map_apply (Polynomial.mapRingHom f) h z
end RatFunc
end
end

-- TauCeti.FieldTheory.RatFunc.Galois
section
open RatFunc
section
open Polynomial
open scoped nonZeroDivisors
namespace TauCeti.RatFunc
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable [Algebra (RatFunc F) (RatFunc K)] [IsScalarTower F (RatFunc F) (RatFunc K)]
theorem mem_range_of_forall_mapRingEquiv_eq
    (hX : algebraMap (RatFunc F) (RatFunc K) RatFunc.X = RatFunc.X)
    {S : Set (K ≃+* K)} (hS : ∀ c : K, (∀ σ ∈ S, σ c = c) → c ∈ Set.range (algebraMap F K))
    {z : RatFunc K} (hz : ∀ σ ∈ S, mapRingEquiv σ z = z) :
    z ∈ Set.range (algebraMap (RatFunc F) (RatFunc K)) := by
  obtain ⟨p, hp⟩ := (Polynomial.mem_lifts _).mp <|
    Polynomial.mem_lifts_of_forall_map_eq hS (p := z.num) fun σ hσ ↦ by
      simpa only [coe_mapRingEquiv, num_mapRingHom] using congrArg num (hz σ hσ)
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).mp <|
    Polynomial.mem_lifts_of_forall_map_eq hS (p := z.denom) fun σ hσ ↦ by
      simpa only [coe_mapRingEquiv, denom_mapRingHom] using congrArg denom (hz σ hσ)
  refine ⟨algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q, ?_⟩
  rw [map_div₀, algebraMap_ratFunc_algebraMap_polynomial hX,
    algebraMap_ratFunc_algebraMap_polynomial hX, hp, hq, num_div_denom]
theorem forall_mapRingEquiv_eq_iff_mem_range
    (hX : algebraMap (RatFunc F) (RatFunc K) RatFunc.X = RatFunc.X)
    {S : Set (K ≃+* K)} (hS : ∀ c : K, (∀ σ ∈ S, σ c = c) ↔ c ∈ Set.range (algebraMap F K))
    {z : RatFunc K} :
    (∀ σ ∈ S, mapRingEquiv σ z = z) ↔ z ∈ Set.range (algebraMap (RatFunc F) (RatFunc K)) := by
  refine ⟨mem_range_of_forall_mapRingEquiv_eq hX fun c ↦ (hS c).mp, ?_⟩
  rintro ⟨w, rfl⟩ σ hσ
  exact mapRingEquiv_algebraMap_ratFunc hX (fun c ↦ (hS _).mpr ⟨c, rfl⟩ σ hσ) w
theorem mem_lifts_of_forall_map_mapRingEquiv_eq
    (hX : algebraMap (RatFunc F) (RatFunc K) RatFunc.X = RatFunc.X)
    {S : Set (K ≃+* K)} (hS : ∀ c : K, (∀ σ ∈ S, σ c = c) → c ∈ Set.range (algebraMap F K))
    {μ : (RatFunc K)[X]} (hμ : ∀ σ ∈ S, μ.map (mapRingEquiv σ : RatFunc K →+* RatFunc K) = μ) :
    μ ∈ Polynomial.lifts (algebraMap (RatFunc F) (RatFunc K)) :=
  (Polynomial.lifts_iff_coeff_lifts μ).mpr fun n ↦ mem_range_of_forall_mapRingEquiv_eq hX hS
    fun σ hσ ↦ by simpa using congrArg (fun f : Polynomial (RatFunc K) => f.coeff n) (hμ σ hσ)
theorem forall_map_mapRingEquiv_eq_iff_mem_lifts
    (hX : algebraMap (RatFunc F) (RatFunc K) RatFunc.X = RatFunc.X)
    {S : Set (K ≃+* K)} (hS : ∀ c : K, (∀ σ ∈ S, σ c = c) ↔ c ∈ Set.range (algebraMap F K))
    {μ : (RatFunc K)[X]} :
    (∀ σ ∈ S, μ.map (mapRingEquiv σ : RatFunc K →+* RatFunc K) = μ) ↔
      μ ∈ Polynomial.lifts (algebraMap (RatFunc F) (RatFunc K)) := by
  refine ⟨mem_lifts_of_forall_map_mapRingEquiv_eq hX fun c ↦ (hS c).mp, ?_⟩
  rintro ⟨ν, rfl⟩ σ hσ
  rw [Polynomial.coe_mapRingHom, Polynomial.map_map]
  congr 1
  exact RingHom.ext <| mapRingEquiv_algebraMap_ratFunc hX fun c ↦ (hS _).mpr ⟨c, rfl⟩ σ hσ
end TauCeti.RatFunc
namespace RatFunc
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsGalois F K]
theorem mem_range_mapRingHom_iff_fixed (z : RatFunc K) :
    z ∈ Set.range (mapRingHom (Polynomial.mapRingHom (algebraMap F K))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ (algebraMap F K).injective))) ↔
      ∀ σ : K ≃ₐ[F] K,
        mapRingHom (Polynomial.mapRingHom σ.toRingHom)
          (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
            (Polynomial.map_injective _ σ.injective)) z = z := by
  let : Algebra (RatFunc F) (RatFunc K) :=
    (mapRingHom (Polynomial.mapRingHom (algebraMap F K))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ (algebraMap F K).injective))).toAlgebra
  have hpoly (p : F[X]) : algebraMap (RatFunc F) (RatFunc K) (algebraMap F[X] _ p) =
      algebraMap K[X] _ (p.map (algebraMap F K)) := by
    rw [RingHom.algebraMap_toAlgebra, coe_mapRingHom_eq_coe_map]
    simpa using map_apply_div (Polynomial.mapRingHom (algebraMap F K)) _ p 1
  have : IsScalarTower F (RatFunc F) (RatFunc K) := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply F K (RatFunc K), algebraMap_eq_C, algebraMap_eq_C,
      ← algebraMap_C, ← algebraMap_C, hpoly, Polynomial.map_C]
  have hX : algebraMap (RatFunc F) (RatFunc K) X = X := by
    rw [← algebraMap_X, hpoly, Polynomial.map_X, algebraMap_X]
  rw [← RingHom.algebraMap_toAlgebra (mapRingHom _ _),
    ← TauCeti.RatFunc.forall_mapRingEquiv_eq_iff_mem_range hX (S := Set.range AlgEquiv.toRingEquiv)
      fun c ↦ by simpa using (InfiniteGalois.mem_range_algebraMap_iff_fixed c).symm]
  simp [TauCeti.RatFunc.coe_mapRingEquiv]
end RatFunc
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.FixedField
section
section
open Polynomial
open scoped WeierstrassCurve RatFunc nonZeroDivisors
namespace WeierstrassCurve
variable {F K : Type*} [Field F] [Field K] [Algebra F K] (W : WeierstrassCurve F)
@[simp]
theorem functionFieldGaloisAction_algebraMap_ratFunc (σ : K ≃ₐ[F] K) (z : RatFunc K) :
    functionFieldGaloisAction W σ (algebraMap (RatFunc K) (W⁄K).toAffine.FunctionField z) =
      algebraMap (RatFunc K) (W⁄K).toAffine.FunctionField
        (RatFunc.mapRingHom (Polynomial.mapRingHom σ.toRingHom)
          (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
            (Polynomial.map_injective _ σ.injective)) z) := by
  have hpoly (p : K[X]) : functionFieldGaloisAction W σ
      (algebraMap K[X] (W⁄K).toAffine.FunctionField p) =
      algebraMap K[X] (W⁄K).toAffine.FunctionField (p.map σ.toRingHom) := by
    simp only [IsScalarTower.algebraMap_apply K[X] (W⁄K).toAffine.CoordinateRing
      (W⁄K).toAffine.FunctionField, AdjoinRoot.algebraMap_eq,
      functionFieldGaloisAction_algebraMap_coordinateRing, coordinateRingGaloisAction_of]
    rfl
  induction z using RatFunc.induction_on with
  | f p q _ =>
    rw [RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
    simp only [map_div₀, ← IsScalarTower.algebraMap_apply, hpoly, Polynomial.coe_mapRingHom]
theorem functionFieldGaloisAction_basis_repr (σ : K ≃ₐ[F] K)
    (z : (W⁄K).toAffine.FunctionField) (i : Fin 2) :
    (Affine.FunctionField.basis (W⁄K).toAffine (RatFunc K)).repr
        (functionFieldGaloisAction W σ z) i =
      RatFunc.mapRingHom (Polynomial.mapRingHom σ.toRingHom)
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (Polynomial.map_injective _ σ.injective))
        ((Affine.FunctionField.basis (W⁄K).toAffine (RatFunc K)).repr z i) := by
  let b := Affine.FunctionField.basis (W⁄K).toAffine (RatFunc K)
  have hfixed (j : Fin 2) : functionFieldGaloisAction W σ (b j) = b j := by
    fin_cases j <;> simp [b]
  have hexp : functionFieldGaloisAction W σ z = ∑ j : Fin 2,
      RatFunc.mapRingHom (Polynomial.mapRingHom σ.toRingHom)
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (Polynomial.map_injective _ σ.injective)) (b.repr z j) • b j := by
    conv_lhs => rw [← b.sum_repr z, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Algebra.smul_def, map_mul, functionFieldGaloisAction_algebraMap_ratFunc, hfixed]
  have hrepr := congrArg (fun u ↦ b.repr u i) hexp
  fin_cases i <;> simpa [Module.Basis.repr_self] using hrepr
theorem mem_range_functionFieldMap_iff_fixed [IsGalois F K]
    (z : (W⁄K).toAffine.FunctionField) :
    z ∈ Set.range (Affine.FunctionField.map W.toAffine (algebraMap F K)) ↔
      ∀ σ : K ≃ₐ[F] K, functionFieldGaloisAction W σ z = z := by
  constructor
  · rintro ⟨w, rfl⟩ σ
    exact functionFieldGaloisAction_map_algebraMap W σ w
  · intro hz
    let b := Affine.FunctionField.basis (W⁄K).toAffine (RatFunc K)
    have hcoeff (i : Fin 2) : b.repr z i ∈ Set.range
        (RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap F K))
          (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
            (Polynomial.map_injective _ (algebraMap F K).injective))) := by
      apply (RatFunc.mem_range_mapRingHom_iff_fixed (b.repr z i)).mpr
      intro σ
      rw [← functionFieldGaloisAction_basis_repr, hz σ]
    choose r hr using hcoeff
    let bF := Affine.FunctionField.basis W.toAffine (RatFunc F)
    have hb (i : Fin 2) :
        Affine.FunctionField.map W.toAffine (algebraMap F K) (bF i) = b i := by
      fin_cases i <;> simp [b, bF] <;> rfl
    refine ⟨∑ i : Fin 2, r i • bF i, ?_⟩
    simp only [map_sum, Algebra.smul_def, map_mul,
      Affine.FunctionField.map_algebraMap_ratFunc, hr, hb]
    exact b.sum_repr z
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.Descent
section
section
open scoped WeierstrassCurve
namespace WeierstrassCurve
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsGalois F K]
  (W₁ W₂ : WeierstrassCurve F)
theorem existsUnique_functionFieldMap_iff_galoisEquivariant
    (g : (W₂⁄K).toAffine.FunctionField →ₐ[K] (W₁⁄K).toAffine.FunctionField) :
    (∃! f : W₂.toAffine.FunctionField →ₐ[F] W₁.toAffine.FunctionField,
      ∀ z, Affine.FunctionField.map W₁.toAffine (algebraMap F K) (f z) =
        g (Affine.FunctionField.map W₂.toAffine (algebraMap F K) z)) ↔
      ∀ (σ : K ≃ₐ[F] K) z,
        W₁.functionFieldGaloisAction σ (g z) = g (W₂.functionFieldGaloisAction σ z) := by
  classical
  constructor
  · rintro ⟨f, hf, -⟩ σ z
    have h : (W₁.functionFieldGaloisAction σ).toRingHom.comp g.toRingHom =
        g.toRingHom.comp (W₂.functionFieldGaloisAction σ).toRingHom := by
      apply Affine.FunctionField.ringHom_ext
      · intro a
        simp
      ·
        change W₁.functionFieldGaloisAction σ (g (W₂⁄K).toAffine.genericX) =
          g (W₂.functionFieldGaloisAction σ (W₂⁄K).toAffine.genericX)
        have hm : Affine.FunctionField.map W₂.toAffine (algebraMap F K)
            W₂.toAffine.genericX = (W₂⁄K).toAffine.genericX :=
          Affine.FunctionField.map_genericX ..
        have hx := hf W₂.toAffine.genericX
        rw [hm] at hx
        rw [functionFieldGaloisAction_genericX, ← hx,
          functionFieldGaloisAction_map_algebraMap]
      ·
        change W₁.functionFieldGaloisAction σ (g (W₂⁄K).toAffine.genericY) =
          g (W₂.functionFieldGaloisAction σ (W₂⁄K).toAffine.genericY)
        have hm : Affine.FunctionField.map W₂.toAffine (algebraMap F K)
            W₂.toAffine.genericY = (W₂⁄K).toAffine.genericY :=
          Affine.FunctionField.map_genericY ..
        have hy := hf W₂.toAffine.genericY
        rw [hm] at hy
        rw [functionFieldGaloisAction_genericY, ← hy,
          functionFieldGaloisAction_map_algebraMap]
    exact RingHom.congr_fun h z
  · intro hg
    let b₁ : W₁.toAffine.FunctionField →ₐ[F] (W₁⁄K).toAffine.FunctionField :=
      { toRingHom := Affine.FunctionField.map W₁.toAffine (algebraMap F K)
        commutes' := fun a ↦ (Affine.FunctionField.map_algebraMap ..).trans
          (IsScalarTower.algebraMap_apply F K (W₁⁄K).toAffine.FunctionField a).symm }
    let b₂ : W₂.toAffine.FunctionField →ₐ[F] (W₂⁄K).toAffine.FunctionField :=
      { toRingHom := Affine.FunctionField.map W₂.toAffine (algebraMap F K)
        commutes' := fun a ↦ (Affine.FunctionField.map_algebraMap ..).trans
          (IsScalarTower.algebraMap_apply F K (W₂⁄K).toAffine.FunctionField a).symm }
    let r : W₂.toAffine.FunctionField →ₐ[F] (W₁⁄K).toAffine.FunctionField :=
      (g.restrictScalars F).comp b₂
    have hr (z : W₂.toAffine.FunctionField) : r z ∈ b₁.fieldRange.toSubalgebra := by
      apply (W₁.mem_range_functionFieldMap_iff_fixed _).mpr
      intro σ
      change W₁.functionFieldGaloisAction σ
          (g (Affine.FunctionField.map W₂.toAffine (algebraMap F K) z)) =
        g (Affine.FunctionField.map W₂.toAffine (algebraMap F K) z)
      exact (hg σ _).trans
        (congrArg g (functionFieldGaloisAction_map_algebraMap W₂ σ z))
    let f : W₂.toAffine.FunctionField →ₐ[F] W₁.toAffine.FunctionField :=
      (AlgEquiv.ofInjectiveField b₁).symm.toAlgHom.comp (r.codRestrict _ hr)
    have hf (z : W₂.toAffine.FunctionField) :
        Affine.FunctionField.map W₁.toAffine (algebraMap F K) (f z) =
          g (Affine.FunctionField.map W₂.toAffine (algebraMap F K) z) := by
      change b₁ ((AlgEquiv.ofInjectiveField b₁).symm ⟨r z, hr z⟩) = r z
      simpa only [AlgEquiv.ofInjectiveField, AlgEquiv.ofInjective_apply] using
        congrArg Subtype.val ((AlgEquiv.ofInjectiveField b₁).apply_symm_apply ⟨r z, hr z⟩)
    refine ⟨f, hf, ?_⟩
    intro f' hf'
    apply AlgHom.ext
    intro z
    exact (Affine.FunctionField.map W₁.toAffine (algebraMap F K)).injective
      ((hf' z).trans (hf z).symm)
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
section
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve
namespace TauCeti
namespace Isogeny
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  (W₁ W₂ : WeierstrassCurve F)
variable [IsGalois F K]
theorem existsUnique_map_eq_iff_galoisEquivariant
    (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) :
    (∃! ψ : Isogeny W₁.toAffine W₂.toAffine, ψ.map (algebraMap F K) = φ) ↔
      ∀ (σ : K ≃ₐ[F] K) z,
        W₁.functionFieldGaloisAction σ (φ.fieldPullback z) =
          φ.fieldPullback (W₂.functionFieldGaloisAction σ z) := by
  constructor
  · rintro ⟨ψ, hψ, -⟩ σ z
    exact (galoisConj_eq_iff_fieldPullback_equivariant W₁ W₂ φ σ).mp
      (hψ ▸ galoisConj_map_algebraMap W₁ W₂ ψ σ) z
  · intro hφ
    obtain ⟨f, hf, hunique⟩ :=
      (W₁.existsUnique_functionFieldMap_iff_galoisEquivariant W₂ φ.fieldPullback).mpr hφ
    let p : CoordinatePullback W₁.toAffine W₂.toAffine :=
      f.comp (IsScalarTower.toAlgHom F W₂.toAffine.CoordinateRing W₂.toAffine.FunctionField)
    have hmap : p.map (algebraMap F K) = φ.pullback := by
      apply CoordinateRing.algHom_ext
      · rw [CoordinatePullback.map_of_X]
        change Affine.FunctionField.map W₁.toAffine (algebraMap F K)
            (f (algebraMap W₂.toAffine.CoordinateRing W₂.toAffine.FunctionField
              (AdjoinRoot.of W₂.toAffine.polynomial Polynomial.X))) =
          φ.pullback (AdjoinRoot.of (W₂⁄K).toAffine.polynomial Polynomial.X)
        rw [hf, Affine.FunctionField.map_algebraMap_coordinateRing,
          CoordinateRing.map_of_X]
        exact φ.fieldPullback_algebraMap _
      · rw [CoordinatePullback.map_root]
        change Affine.FunctionField.map W₁.toAffine (algebraMap F K)
            (f (algebraMap W₂.toAffine.CoordinateRing W₂.toAffine.FunctionField
              (AdjoinRoot.root W₂.toAffine.polynomial))) =
          φ.pullback (AdjoinRoot.root (W₂⁄K).toAffine.polynomial)
        rw [hf, Affine.FunctionField.map_algebraMap_coordinateRing,
          CoordinateRing.map_root]
        exact φ.fieldPullback_algebraMap _
    have hp : p.MapsInfinity := (CoordinatePullback.mapsInfinity_map_iff p _).mp
      (hmap.symm ▸ φ.mapsInfinity)
    let ψ : Isogeny W₁.toAffine W₂.toAffine := ⟨p, hp⟩
    have hψ : ψ.map (algebraMap F K) = φ := by
      apply Isogeny.ext
      rw [map_pullback]
      exact hmap
    refine ⟨ψ, hψ, ?_⟩
    intro ψ' hψ'
    have hfield : ψ'.fieldPullback = f := hunique _ fun z ↦ by
      rw [← map_fieldPullback_map, hψ']
      rfl
    apply Isogeny.ext
    apply AlgHom.ext
    intro z
    rw [← fieldPullback_algebraMap ψ' z, hfield]
    rfl
theorem existsUnique_map_eq_iff_galoisFixed
    (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) :
    (∃! ψ : Isogeny W₁.toAffine W₂.toAffine, ψ.map (algebraMap F K) = φ) ↔
      ∀ σ : K ≃ₐ[F] K, φ.galoisConj W₁ W₂ σ = φ := by
  rw [existsUnique_map_eq_iff_galoisEquivariant]
  exact forall_congr' fun σ ↦ (galoisConj_eq_iff_fieldPullback_equivariant W₁ W₂ φ σ).symm
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separable
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
section
variable {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic]
theorem existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree_of_card_ker_eq {φ : Isogeny W₁ W₂}
    (hφ : Nat.card φ.ker = φ.degree) :
    ∃! χ : Isogeny W₂ W₁,
      χ.comp φ = mulByIntIsogenyOfNeZero W₁ (n := φ.degree) (mod_cast φ.degree_pos.ne') := by
  refine (existsUnique_comp_eq_iff_ker_le hφ _).2 fun P hP ↦ ?_
  rw [mem_ker_mulByIntIsogenyOfNeZero_iff, natCast_zsmul, ← hφ]
  exact congrArg Subtype.val (card_nsmul_eq_zero' (G := φ.ker) (x := ⟨P, hP⟩))
omit [DecidableEq F] in
theorem degree_eq_of_comp_eq_mulByIntIsogenyOfNeZero_degree {φ : Isogeny W₁ W₂}
    {χ : Isogeny W₂ W₁} {hn : (φ.degree : ℤ) ≠ 0}
    (h : χ.comp φ = mulByIntIsogenyOfNeZero W₁ hn) : χ.degree = φ.degree := by
  have hdeg := congrArg degree h
  rw [degree_comp, degree_mulByIntIsogenyOfNeZero, Int.natAbs_natCast, sq] at hdeg
  exact Nat.eq_of_mul_eq_mul_right φ.degree_pos hdeg
end
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁ W₂) [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField]
theorem existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree_of_isSeparable :
    ∃! χ : Isogeny W₂ W₁,
      χ.comp φ = mulByIntIsogenyOfNeZero W₁ (n := φ.degree) (mod_cast φ.degree_ne_zero) := by
  classical
  refine existsUnique_of_exists_of_unique ?_ fun χ χ' h h' ↦
    comp_right_injective φ (h.trans h'.symm)
  let L := SeparableClosure F
  let ι := algebraMap F L
  let φL : Isogeny (W₁⁄L).toAffine (W₂⁄L).toAffine := φ.map ι
  let nL : Isogeny (W₁⁄L).toAffine (W₁⁄L).toAffine :=
    (mulByIntIsogenyOfNeZero W₁ (n := φ.degree) (mod_cast φ.degree_ne_zero)).map ι
  have : Algebra.IsSeparable φL.fieldPullback.fieldRange (W₁⁄L).toAffine.FunctionField :=
    isSeparable_map φ ι
  have hn : mulByIntIsogenyOfNeZero (W₁⁄L).toAffine (n := φL.degree)
      (mod_cast φL.degree_ne_zero) = nL :=
    ((mulByIntIsogeny_map W₁ ι _).trans <| (mulByIntIsogeny_inj (W₁.map ι)
      (m := φ.degree) (n := (φ.map ι).degree) _ _).2 (by rw [degree_map])).symm
  obtain ⟨χ, hχ, -⟩ :=
    existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree_of_card_ker_eq (card_ker_eq_degree φL)
  rw [hn] at hχ
  have hfix (σ : L ≃ₐ[F] L) : χ.galoisConj W₂ W₁ σ = χ := by
    have hφ : φL.galoisConj W₁ W₂ σ = φL := galoisConj_map_algebraMap W₁ W₂ φ σ
    refine comp_right_injective φL ?_
    calc (χ.galoisConj W₂ W₁ σ).comp φL
        = (χ.galoisConj W₂ W₁ σ).comp (φL.galoisConj W₁ W₂ σ) := by rw [hφ]
      _ = nL.galoisConj W₁ W₁ σ := by rw [← galoisConj_comp, hχ]
      _ = χ.comp φL := (galoisConj_map_algebraMap W₁ W₁ _ σ).trans hχ.symm
  obtain ⟨χ₀, hχ₀, -⟩ := (existsUnique_map_eq_iff_galoisFixed W₂ W₁ χ).2 hfix
  refine ⟨χ₀, Hom.ofIsogeny_injective (Hom.map_injective ι ?_)⟩
  have h : (χ₀.comp φ).map ι = nL := by rw [comp_map, hχ₀]; exact hχ
  exact (Hom.ofIsogeny_map _ ι).trans
    ((congrArg Hom.ofIsogeny h).trans (Hom.ofIsogeny_map _ ι).symm)
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Commute
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁ W₂)
@[simp]
theorem comp_mulByIntIsogenyOfNeZero {n : ℤ} (hn : n ≠ 0) :
    φ.comp (mulByIntIsogenyOfNeZero W₁ hn) = (mulByIntIsogenyOfNeZero W₂ hn).comp φ :=
  Hom.ofIsogeny_injective <| by
    simp only [← Hom.ofIsogeny_comp_ofIsogeny, ofIsogeny_mulByIntIsogeny,
      Hom.comp_zsmul, Hom.zsmul_comp, Hom.comp_id, Hom.id_comp]
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
  [W₂.IsElliptic] (φ : Isogeny W₁ W₂)
theorem existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree :
    ∃! χ : Isogeny W₂ W₁,
      χ.comp φ = mulByIntIsogenyOfNeZero W₁ (n := φ.degree) (mod_cast φ.degree_ne_zero) := by
  refine existsUnique_of_exists_of_unique ?_ fun χ χ' h h' ↦
    comp_right_injective φ (h.trans h'.symm)
  obtain ⟨p, _⟩ : ∃ p, ExpChar F p := ⟨_, ringExpChar.expChar F⟩
  obtain ⟨r, φₛ, _, hφ⟩ := exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq p φ
  set Fr := iterateRelativeFrobeniusIsogeny p W₁ r
  have hp : (p : ℤ) ^ r ≠ 0 := pow_ne_zero r (mod_cast expChar_ne_zero F p)
  have hs : (φₛ.degree : ℤ) ≠ 0 := mod_cast φₛ.degree_ne_zero
  obtain ⟨V, hV, -⟩ := (existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq_iff p
    (mulByIntIsogenyOfNeZero W₁ hp)).2
    (pow_dvd_inseparableDegree_mulByIntIsogenyOfNeZero_pow W₁ p r)
  obtain ⟨χ, hχ, -⟩ := existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree_of_isSeparable φₛ
  refine ⟨V.comp χ, ?_⟩
  calc (V.comp χ).comp φ = V.comp ((χ.comp φₛ).comp Fr) := by
        rw [← hφ, comp_assoc, comp_assoc]
    _ = (V.comp Fr).comp (mulByIntIsogenyOfNeZero W₁ hs) := by
        rw [hχ, ← comp_mulByIntIsogenyOfNeZero, comp_assoc]
    _ = mulByIntIsogenyOfNeZero W₁ (n := φ.degree) (mod_cast φ.degree_ne_zero) := by
        rw [hV, mulByIntIsogenyOfNeZero_comp_mulByIntIsogenyOfNeZero, mulByIntIsogeny_inj, ← hφ,
          degree_comp, degree_iterateRelativeFrobeniusIsogeny]
        push_cast
        ring
noncomputable def dual : Isogeny W₂ W₁ :=
  (existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree φ).exists.choose
@[simp]
theorem dual_comp :
    φ.dual.comp φ = mulByIntIsogenyOfNeZero W₁ (n := φ.degree) (mod_cast φ.degree_ne_zero) :=
  (existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree φ).exists.choose_spec
theorem eq_dual_iff_comp_eq {χ : Isogeny W₂ W₁} :
    χ = φ.dual ↔
      χ.comp φ = mulByIntIsogenyOfNeZero W₁ (n := φ.degree) (mod_cast φ.degree_ne_zero) :=
  ⟨fun h ↦ h ▸ φ.dual_comp, fun h ↦ comp_right_injective φ (h.trans φ.dual_comp.symm)⟩
@[simp]
theorem degree_dual : φ.dual.degree = φ.degree :=
  degree_eq_of_comp_eq_mulByIntIsogenyOfNeZero_degree φ.dual_comp
@[simp]
theorem comp_dual :
    φ.comp φ.dual = mulByIntIsogenyOfNeZero W₂ (n := φ.degree) (mod_cast φ.degree_ne_zero) :=
  comp_right_inj.mp <| by rw [comp_assoc, dual_comp, comp_mulByIntIsogenyOfNeZero]
theorem ofIsogeny_dual_comp_ofIsogeny :
    (Hom.ofIsogeny φ.dual).comp (Hom.ofIsogeny φ) = φ.degree • Hom.id W₁ := by
  rw [Hom.ofIsogeny_comp_ofIsogeny, dual_comp, ofIsogeny_mulByIntIsogeny, natCast_zsmul]
theorem ofIsogeny_comp_ofIsogeny_dual :
    (Hom.ofIsogeny φ).comp (Hom.ofIsogeny φ.dual) = φ.degree • Hom.id W₂ := by
  rw [Hom.ofIsogeny_comp_ofIsogeny, comp_dual, ofIsogeny_mulByIntIsogeny, natCast_zsmul]
@[simp]
theorem pointMap_dual_pointMap [DecidableEq F] (P : W₁.Point) :
    (Hom.ofIsogeny φ.dual).pointMap ((Hom.ofIsogeny φ).pointMap P) = φ.degree • P := by
  rw [← Hom.comp_pointMap, ofIsogeny_dual_comp_ofIsogeny, Hom.nsmul_pointMap, Hom.id_pointMap]
@[simp]
theorem pointMap_pointMap_dual [DecidableEq F] (Q : W₂.Point) :
    (Hom.ofIsogeny φ).pointMap ((Hom.ofIsogeny φ.dual).pointMap Q) = φ.degree • Q := by
  rw [← Hom.comp_pointMap, ofIsogeny_comp_ofIsogeny_dual, Hom.nsmul_pointMap, Hom.id_pointMap]
@[simp]
theorem dual_dual : φ.dual.dual = φ :=
  ((eq_dual_iff_comp_eq φ.dual).mpr <| by
    rw [comp_dual, mulByIntIsogeny_inj, degree_dual]).symm
variable {W₃ : WeierstrassCurve.Affine F} [W₃.IsElliptic] (ψ : Isogeny W₂ W₃)
theorem dual_comp_dual : φ.dual.comp ψ.dual = (ψ.comp φ).dual := by
  have hφ : (φ.degree : ℤ) ≠ 0 := mod_cast φ.degree_ne_zero
  have hψ : (ψ.degree : ℤ) ≠ 0 := mod_cast ψ.degree_ne_zero
  refine (eq_dual_iff_comp_eq (ψ.comp φ)).mpr ?_
  calc (φ.dual.comp ψ.dual).comp (ψ.comp φ)
      = φ.dual.comp ((ψ.dual.comp ψ).comp φ) := by rw [comp_assoc, comp_assoc]
    _ = (φ.dual.comp φ).comp (mulByIntIsogenyOfNeZero W₁ hψ) := by
        rw [dual_comp ψ, ← comp_mulByIntIsogenyOfNeZero φ, comp_assoc]
    _ = mulByIntIsogenyOfNeZero W₁ (mul_ne_zero hφ hψ) := by
        rw [dual_comp φ, mulByIntIsogenyOfNeZero_comp_mulByIntIsogenyOfNeZero]
    _ = mulByIntIsogenyOfNeZero W₁ (n := (ψ.comp φ).degree)
          (mod_cast (ψ.comp φ).degree_ne_zero) := by
        rw [mulByIntIsogeny_inj, degree_comp, Nat.cast_mul, mul_comm]
variable (W : WeierstrassCurve.Affine F) [W.IsElliptic]
@[simp]
theorem dual_mulByIntIsogeny {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    (mulByIntIsogeny W hn).dual = mulByIntIsogeny W hn :=
  ((eq_dual_iff_comp_eq _).mpr <| by
    have hn₀ : n ≠ 0 := by
      have h := (mulByIntIsogeny W hn).degree_ne_zero
      rwa [degree_mulByIntIsogeny, pow_ne_zero_iff two_ne_zero, Int.natAbs_ne_zero] at h
    rw [mulByIntIsogeny_comp_mulByIntIsogeny W hn hn
        (psiFunctionField_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero (mul_ne_zero hn₀ hn₀)),
      mulByIntIsogeny_inj, degree_mulByIntIsogeny, Nat.cast_pow, Int.natAbs_sq, sq]).symm
variable {K : Type*} [Field K]
@[simp]
theorem dual_map (f : F →+* K) : φ.dual.map f = (φ.map f).dual :=
  (eq_dual_iff_comp_eq _).mpr <| by
    rw [← comp_map, dual_comp, mulByIntIsogeny_map, mulByIntIsogeny_inj, degree_map]
namespace Hom
variable {W₃ : WeierstrassCurve.Affine F} [W₃.IsElliptic]
open scoped Classical in
noncomputable def dual (f : Hom W₁ W₂) : Hom W₂ W₁ :=
  if hf : f = 0 then 0 else ofIsogeny (toIsogeny hf).dual
@[simp]
theorem dual_zero : (0 : Hom W₁ W₂).dual = 0 := by
  classical
  simp [dual]
@[simp]
theorem dual_ofIsogeny (φ : Isogeny W₁ W₂) : (ofIsogeny φ).dual = ofIsogeny φ.dual := by
  classical
  simp [dual]
@[simp]
theorem dual_dual (f : Hom W₁ W₂) : f.dual.dual = f := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩ <;> simp
@[simp]
theorem dual_eq_zero_iff {f : Hom W₁ W₂} : f.dual = 0 ↔ f = 0 :=
  ⟨fun h ↦ by rw [← f.dual_dual, h, dual_zero], fun h ↦ by rw [h, dual_zero]⟩
@[simp]
theorem degree_dual (f : Hom W₁ W₂) : f.dual.degree = f.degree := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩ <;> simp
@[simp]
theorem dual_comp_self (f : Hom W₁ W₂) : f.dual.comp f = f.degree • id W₁ := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp
  · rw [dual_ofIsogeny, ofIsogeny_dual_comp_ofIsogeny, degree_ofIsogeny]
@[simp]
theorem comp_dual_self (f : Hom W₁ W₂) : f.comp f.dual = f.degree • id W₂ := by
  simpa only [dual_dual, degree_dual] using f.dual.dual_comp_self
@[simp]
theorem dual_pointMap_pointMap [DecidableEq F] (f : Hom W₁ W₂) (P : W₁.Point) :
    f.dual.pointMap (f.pointMap P) = f.degree • P := by
  rw [← comp_pointMap, dual_comp_self, nsmul_pointMap, id_pointMap]
@[simp]
theorem pointMap_dual_pointMap [DecidableEq F] (f : Hom W₁ W₂) (Q : W₂.Point) :
    f.pointMap (f.dual.pointMap Q) = f.degree • Q := by
  rw [← comp_pointMap, comp_dual_self, nsmul_pointMap, id_pointMap]
@[simp]
theorem dual_pointMapHom_comp_pointMapHom [DecidableEq F] (f : Hom W₁ W₂) :
    f.dual.pointMapHom.comp f.pointMapHom = nsmulAddMonoidHom f.degree := by
  ext P
  simp
@[simp]
theorem dual_comp (g : Hom W₂ W₃) (f : Hom W₁ W₂) : (g.comp f).dual = f.dual.comp g.dual := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp
  rcases eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
  · simp
  simp [dual_comp_dual]
@[simp]
theorem dual_id (W : WeierstrassCurve.Affine F) [W.IsElliptic] : (id W).dual = id W := by
  have h := psiFunctionField_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero one_ne_zero
  rw [← one_smul ℤ (id W), ← ofIsogeny_mulByIntIsogeny W h, dual_ofIsogeny,
    dual_mulByIntIsogeny]
end Hom
end TauCeti.Isogeny
end
end

-- TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed
section
section
namespace TauCeti
variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [IsIntegrallyClosedIn R A]
variable (n : ℕ) [NeZero n]
theorem restrictRootsOfUnity_bijective :
    Function.Bijective (restrictRootsOfUnity (algebraMap R A) n) := by
  have hinj : Function.Injective (algebraMap R A) := IsIntegralClosure.algebraMap_injective R R A
  refine ⟨fun x y h => Subtype.ext (Units.map_injective hinj (congrArg Subtype.val h)), fun ξ => ?_⟩
  have hξ : ((ξ : Aˣ) : A) ^ n = 1 := (mem_rootsOfUnity' n _).1 ξ.2
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow
    (R := R) (A := A) (NeZero.pos n) (hξ ▸ isIntegral_one)
  have hyn : y ^ n = 1 := hinj (by rw [map_pow, hy, hξ, map_one])
  exact ⟨rootsOfUnity.mkOfPowEq y hyn, by ext; simpa using hy⟩
noncomputable def rootsOfUnityMulEquiv : rootsOfUnity n R ≃* rootsOfUnity n A :=
  MulEquiv.ofBijective (restrictRootsOfUnity (algebraMap R A) n)
    (restrictRootsOfUnity_bijective R A n)
@[simp] theorem coe_rootsOfUnityMulEquiv (x : rootsOfUnity n R) :
    ((rootsOfUnityMulEquiv R A n x : Aˣ) : A) = algebraMap R A ((x : Rˣ) : R) := by
  simp [rootsOfUnityMulEquiv]
@[simp] theorem algebraMap_rootsOfUnityMulEquiv_symm_apply (x : rootsOfUnity n A) :
    algebraMap R A (((rootsOfUnityMulEquiv R A n).symm x : Rˣ) : R) = ((x : Aˣ) : A) := by
  rw [← coe_rootsOfUnityMulEquiv, MulEquiv.apply_symm_apply]
end TauCeti
end
end

-- TauCeti.FieldTheory.Kummer.Character
section
section
namespace TauCeti
theorem apply_div_pow_eq_one {M S : Type*} [CommGroupWithZero M] [FunLike S M M]
    [MonoidHomClass S M M] {σ : S} {α : M} {n : ℕ} (hα : α ≠ 0) (h : σ (α ^ n) = α ^ n) :
    (σ α / α) ^ n = 1 := by
  rw [div_pow, ← map_pow, h, div_self (pow_ne_zero _ hα)]
end TauCeti
namespace MonoidHom
variable {F L G : Type*} [CommRing F] [Field L] [Algebra F L] [IsIntegrallyClosedIn F L] [Monoid G]
  (ρ : G →* (L ≃ₐ[F] L)) (n : ℕ) [NeZero n]
private noncomputable def ratio {α : Lˣ} (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n) (σ : G) :
    rootsOfUnity n L :=
  rootsOfUnity.mkOfPowEq (ρ σ α / α) (TauCeti.apply_div_pow_eq_one α.ne_zero (hα σ))
omit [IsIntegrallyClosedIn F L] in
@[simp]
private theorem coe_ratio {α : Lˣ} (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n) (σ : G) :
    ((ratio ρ n hα σ : Lˣ) : L) = ρ σ α / α :=
  rootsOfUnity.coe_mkOfPowEq _
noncomputable def kummerCharacter (α : Lˣ) (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n) :
    G →* rootsOfUnity n F where
  toFun σ := (TauCeti.rootsOfUnityMulEquiv F L n).symm (ratio ρ n hα σ)
  map_one' := by
    rw [MulEquiv.symm_apply_eq, map_one]
    ext
    simp
  map_mul' σ τ := by
    rw [MulEquiv.symm_apply_eq, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    ext
    have hτ : ρ τ α = ((ratio ρ n hα τ : Lˣ) : L) * α := by
      rw [coe_ratio, div_mul_cancel₀ _ α.ne_zero]
    have hc : ρ σ ((ratio ρ n hα τ : Lˣ) : L) = ((ratio ρ n hα τ : Lˣ) : L) := by
      rw [← TauCeti.algebraMap_rootsOfUnityMulEquiv_symm_apply F L n, AlgEquiv.commutes]
    simp only [coe_ratio, Subgroup.coe_mul, Units.val_mul, map_mul, AlgEquiv.mul_apply]
    rw [← coe_ratio ρ n hα τ, hτ, map_mul, hc, coe_ratio]
    field_simp
private theorem kummerCharacter_apply (α : Lˣ) (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n)
    (σ : G) :
    ρ.kummerCharacter n α hα σ = (TauCeti.rootsOfUnityMulEquiv F L n).symm (ratio ρ n hα σ) :=
  rfl
variable {ρ n}
@[simp]
theorem algebraMap_kummerCharacter {α : Lˣ} (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n) (σ : G) :
    algebraMap F L (ρ.kummerCharacter n α hα σ : Fˣ) = ρ σ α / α := by
  rw [kummerCharacter_apply, TauCeti.algebraMap_rootsOfUnityMulEquiv_symm_apply, coe_ratio]
theorem apply_eq_algebraMap_kummerCharacter_mul {α : Lˣ}
    (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n) (σ : G) :
    ρ σ α = algebraMap F L (ρ.kummerCharacter n α hα σ : Fˣ) * α := by
  rw [algebraMap_kummerCharacter, div_mul_cancel₀ _ α.ne_zero]
theorem kummerCharacter_mul {α β : Lˣ} (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n)
    (hβ : ∀ σ, ρ σ ((β : L) ^ n) = (β : L) ^ n) :
    ρ.kummerCharacter n (α * β) (fun σ ↦ by rw [Units.val_mul, mul_pow, map_mul, hα, hβ]) =
      ρ.kummerCharacter n α hα * ρ.kummerCharacter n β hβ := by
  ext σ
  refine IsIntegralClosure.algebraMap_injective F F L ?_
  simp only [MonoidHom.mul_apply, Subgroup.coe_mul, Units.val_mul, map_mul,
    algebraMap_kummerCharacter]
  exact mul_div_mul_comm _ _ _ _
theorem kummerCharacter_algebraMap_mul {α : Lˣ} (c : Fˣ)
    (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n) :
    ρ.kummerCharacter n (Units.map (algebraMap F L : F →* L) c * α) (fun σ ↦ by
      rw [Units.val_mul, mul_pow, map_mul, hα, Units.coe_map, MonoidHom.coe_ofClass,
        ← map_pow, AlgEquiv.commutes]) =
      ρ.kummerCharacter n α hα := by
  ext σ
  refine IsIntegralClosure.algebraMap_injective F F L ?_
  rw [algebraMap_kummerCharacter, algebraMap_kummerCharacter, Units.val_mul, Units.coe_map,
    MonoidHom.coe_ofClass, map_mul, AlgEquiv.commutes,
    mul_div_mul_left _ _ (c.isUnit.map (algebraMap F L)).ne_zero]
theorem kummerCharacter_eq_one_iff {α : Lˣ} (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n) :
    ρ.kummerCharacter n α hα = 1 ↔ ∀ σ, ρ σ α = α := by
  refine ⟨fun h σ ↦ ?_, fun h ↦ MonoidHom.ext fun σ ↦ Subtype.ext <| Units.ext <|
    IsIntegralClosure.algebraMap_injective F F L ?_⟩
  · simpa [h] using apply_eq_algebraMap_kummerCharacter_mul hα σ
  · rw [algebraMap_kummerCharacter, h, div_self α.ne_zero]
    simp
end MonoidHom
end
end
