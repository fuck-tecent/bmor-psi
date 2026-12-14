import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.SeparatedMap
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part000Puiseux
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part002SFT
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part009Splitting
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part012Arrow
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part022PathTopology
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part029EtO
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Curves.AlgebraDefs
section

/-!
# Algebraic input for curves

A smooth affine curve over a field specified by its affine algebra. We do
not impose connectedness. Smooth means smooth of finite presentation; the
cotangent rank is required to be 1 at every point (relative dimension 1).

`HdR` is affine first de Rham cohomology on such a curve, using the concrete
description (global differentials modulo exact differentials).
-/

section
noncomputable section

open KaehlerDifferential

namespace OAI.NumberTheory.Transcendence.Curves

/-- `A` presents a smooth affine curve over `k`. -/
class SmoothCurve (k A : Type*) [Field k] [CommRing A] [Algebra k A] : Prop
    extends Algebra.Smooth k A where
  rankAtStalk : Module.rankAtStalk (R := A) Ω[A⁄k] = 1

/-- First de Rham cohomology (curve case). This formula is only intended to
compute de Rham cohomology on smooth affine curves: all forms are closed.
-/
abbrev HdR (k A : Type*) [Field k] [CommRing A] [Algebra k A] :=
  Ω[A⁄k] ⧸ LinearMap.range (D k A).toLinearMap

/-- Class of a regular form. -/
abbrev classOf (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    Ω[A⁄k] →ₗ[k] HdR k A :=
  Submodule.mkQ _

end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Algebra
section

/-!
# Regular forms on affine curves, and their classes

* Calculus of regular differentials `omegaMap` etc for maps of curves
* Pullback of classes `HdR.map` and change of field `HdR.isBaseChange`
* Stability of `SmoothCurve` under étale extensions and base change
-/

section
noncomputable section

open KaehlerDifferential TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

section Omega
variable {k A B C : Type*} [CommRing k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

lemma omega_induction {P : Ω[A⁄k] → Prop} (w : Ω[A⁄k])
    (term : ∀ a b : A, P (a • D k A b)) (add : ∀ w v, P w → P v → P (w+v)) : P w := by
  obtain ⟨w,rfl⟩ := tensorProductTo_surjective k A w
  induction w with
  | tmul a b => rw [Derivation.tensorProductTo_tmul]; exact term a b
  | add w v hw hv => rw [map_add]; exact add _ _ hw hv

local instance fieldb77p0 : OAI.projectionType (@SMulCommClass.of_commMonoid) := @SMulCommClass.of_commMonoid

section
variable (K : Type*) [CommRing K] [Algebra k K] [Algebra K B] [IsScalarTower k K B]

/-- Pullback of regular forms, allowing change of base. -/
def omegaMapTo (f : A →ₐ[k] B) : Ω[A⁄k] →ₗ[k] Ω[B⁄K] :=
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  (KaehlerDifferential.map k K A B).restrictScalars k

@[simp] 
lemma omegaMapTo_D (f : A →ₐ[k] B) (a : A) :
    omegaMapTo K f (D k A a) = D K B (f a) :=
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  map_D k K A B a

@[simp] 
lemma omegaMapTo_smul (f : A →ₐ[k] B) (a : A) (w : Ω[A⁄k]) :
    omegaMapTo K f (a • w) = f a • omegaMapTo K f w := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  change _ = algebraMap A B a • _
  rw [algebraMap_smul]
  exact LinearMap.map_smul (KaehlerDifferential.map k K A B) a w

lemma omegaMapTo_toAlgHom [Algebra A B] [IsScalarTower k A B] :
    omegaMapTo K (IsScalarTower.toAlgHom k A B) =
      (KaehlerDifferential.map k K A B).restrictScalars k := by
  refine LinearMap.ext ?_
  intro w
  change _ = KaehlerDifferential.map k K A B w
  induction w using omega_induction with
  | term a b => rw [omegaMapTo_smul, omegaMapTo_D,
      LinearMap.map_smul, map_D, IsScalarTower.toAlgHom_apply, algebraMap_smul]; rfl
  | add w v hw hv => rw [map_add, map_add, hw, hv]
end

/-- Pullback of regular forms. -/
def omegaMap (f : A →ₐ[k] B) : Ω[A⁄k] →ₗ[k] Ω[B⁄k] := omegaMapTo k f

@[simp] 
lemma omegaMap_D (f : A →ₐ[k] B) (a : A) :
    omegaMap f (D k A a) = D k B (f a) :=
  omegaMapTo_D _ f a

@[simp] 
lemma omegaMap_smul (f : A →ₐ[k] B) (a : A) (w : Ω[A⁄k]) :
    omegaMap f (a • w) = f a • omegaMap f w :=
  omegaMapTo_smul _ f a w

@[simp] 
lemma omegaMap_id (w : Ω[A⁄k]) : omegaMap (AlgHom.id k A) w = w := by
  induction w using omega_induction <;> simp [*]

lemma omegaMap_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    omegaMap (g.comp f) w = omegaMap g (omegaMap f w) := by
  induction w using omega_induction <;> simp [*]

/-- Evaluation of a finite expression representing a regular differential. -/
def omegaExpr (k : Type*) [CommRing k] [Algebra k A] (l : List (A × A)) : Ω[A⁄k] :=
  (l.map fun p => p.1 • D k A p.2).sum

lemma exists_omegaExpr (w : Ω[A⁄k]) : ∃ l, omegaExpr k l = w := by
  induction w using omega_induction with
  | term a b => exact ⟨[(a,b)], by simp [omegaExpr]⟩
  | add w v hw hv =>
    obtain ⟨l,rfl⟩ := hw
    obtain ⟨m,rfl⟩ := hv
    exact ⟨l++m, by simp [omegaExpr]⟩

end Omega

variable {k A B C : Type*} [Field k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

lemma classOf_eq_zero (w : Ω[A⁄k]) :
    classOf k A w = 0 ↔ ∃ a, D k A a = w :=
  Submodule.Quotient.mk_eq_zero _

@[simp] 
lemma classOf_D (a : A) : classOf k A (D k A a) = 0 :=
  (classOf_eq_zero _).mpr ⟨a,rfl⟩

variable (k A) in
lemma classOf_surjective : Function.Surjective (classOf k A) :=
  Submodule.mkQ_surjective _

namespace HdR

section
variable (K : Type*) [Field K] [Algebra k K] [Algebra K B] [IsScalarTower k K B]

def mapTo (f : A →ₐ[k] B) : HdR k A →ₗ[k] HdR K B :=
  Submodule.liftQ _ (((classOf K B).restrictScalars k).comp (omegaMapTo K f)) <| by
    rintro _ ⟨x,rfl⟩
    change classOf K B (omegaMapTo K f (D k A x)) = 0
    rw [omegaMapTo_D, classOf_D]

@[simp] 
lemma mapTo_classOf (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    mapTo K f (classOf k A w) = classOf K B (omegaMapTo K f w) := rfl

end

def map (f : A →ₐ[k] B) : HdR k A →ₗ[k] HdR k B := mapTo k f

@[simp] 
lemma map_classOf (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    map f (classOf k A w) = classOf k B (omegaMap f w) := rfl

@[simp] 
lemma map_id (x : HdR k A) : map (AlgHom.id k A) x = x := by
  obtain ⟨w,rfl⟩ := classOf_surjective k A x
  rw [map_classOf, omegaMap_id]

lemma map_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (x : HdR k A) :
    map (g.comp f) x = map g (map f x) := by
  obtain ⟨w,rfl⟩ := classOf_surjective k A x
  rw [map_classOf, map_classOf, map_classOf, omegaMap_comp]

end HdR

section Pushout

variable (k K A B : Type*) [Field k] [Field K] [CommRing A] [CommRing B]
  [Algebra k K] [Algebra k A] [Algebra k B] [Algebra K B] [Algebra A B]
  [IsScalarTower k K B] [IsScalarTower k A B]

local instance fieldb77p1 : OAI.projectionType (@SMulCommClass.of_commMonoid) := @SMulCommClass.of_commMonoid

namespace HdR

def mapBase : HdR k A →ₗ[k] HdR K B :=
  mapTo K (IsScalarTower.toAlgHom k A B)

@[simp] 
lemma mapBase_classOf (w : Ω[A⁄k]) :
    mapBase k K A B (classOf k A w) = classOf K B (KaehlerDifferential.map k K A B w) := by
  rw [mapBase, mapTo_classOf, omegaMapTo_toAlgHom]; rfl

/-- Cohomology is compatible with field extension. -/
lemma isBaseChange [h : Algebra.IsPushout k K A B] :
    IsBaseChange K (mapBase k K A B) := by
  refine IsBaseChange.of_right_exact K _ _ _ (f := (D k A).toLinearMap)
    (g := classOf k A) (f' := (D K B).toLinearMap) (g' := classOf K B)
    ?_ ?_ h.out (KaehlerDifferential.isBaseChange k K A B)
    classOf_eq_zero (classOf_surjective k A) classOf_eq_zero (classOf_surjective K B)
  · exact LinearMap.ext fun a => map_D k K A B a
  · exact LinearMap.ext fun w => mapBase_classOf k K A B w

end HdR

lemma SmoothCurve.of_isPushout [Algebra.IsPushout k K A B] [SmoothCurve k A] :
    SmoothCurve K B := by
  let := Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv k K A B)
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquiv k K A B).symm,
    Module.rankAtStalk_baseChange x, SmoothCurve.rankAtStalk]
  rfl

end Pushout

local instance fieldb77p2 : OAI.projectionType (@Algebra.TensorProduct.rightAlgebra) := @Algebra.TensorProduct.rightAlgebra in
instance (K : Type*) [Field K] [Algebra k K] [SmoothCurve k A] :
    SmoothCurve K (K ⊗[k] A) :=
  SmoothCurve.of_isPushout k K A _

local instance fieldb77p3 : OAI.projectionType (@Algebra.TensorProduct.rightAlgebra) := @Algebra.TensorProduct.rightAlgebra in
lemma HdR.isBaseChange_tensor (k K A : Type*) [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] :
    IsBaseChange K (HdR.mapTo K (Algebra.TensorProduct.includeRight :
      A →ₐ[k] (K ⊗[k] A))) :=
  HdR.isBaseChange k K A _

variable (k A B) in
lemma SmoothCurve.of_etale [SmoothCurve k A] [Algebra A B] [IsScalarTower k A B]
    [Algebra.Etale A B] : SmoothCurve k B := by
  let := Algebra.Smooth.comp k A B
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquivOfFormallyEtale k A B).symm,
    Module.rankAtStalk_baseChange x, SmoothCurve.rankAtStalk]
  rfl

instance [SmoothCurve k A] (a : A) : SmoothCurve k (Localization.Away a) :=
  SmoothCurve.of_etale k A _

instance (k : Type*) [Field k] : SmoothCurve k (Polynomial k) where
  rankAtStalk := by
    rw [Module.rankAtStalk_eq_of_equiv (polynomialEquiv k),
      Module.rankAtStalk_self]

section Line
variable {k : Type} [Field k]

instance (L : Line k) : SmoothCurve k L.R := by
  let : Algebra.Etale (Polynomial k) L.R :=
    Algebra.Etale.of_isLocalizationAway L.d
  exact SmoothCurve.of_etale k (Polynomial k) _

instance {L : Line k} (A : Cover L) : SmoothCurve k A :=
  SmoothCurve.of_etale k L.R A

end Line

end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.SolMaps
section

/-!
# Principal and finite maps on affine points

* Points of localizations and the corresponding open embedding
* Properness and finite fibres for finite algebra extensions
-/

section
noncomputable section

open Topology Filter

namespace OAI.NumberTheory.Transcendence.Sol

variable {R A B L : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing L]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

section Restrict
variable {ι : R →+* L}

variable (A) in
/-- Restrict a point along an algebra map. -/
def restrict (q : Sol ι B) : Sol ι A := q.comp (IsScalarTower.toAlgHom R A B)

@[simp] theorem restrict_apply (q : Sol ι B) (a : A) :
    q.restrict A a = q (algebraMap _ _ a) := rfl

variable (A) in

theorem continuous_restrict [TopologicalSpace L] : Continuous (restrict A (ι := ι) (B := B)) :=
  continuous_comp _

variable (A) in
/-- Restriction as a continuous map. -/
def restrictC [TopologicalSpace L] : C(Sol ι B, Sol ι A) :=
  ⟨_, continuous_restrict A⟩

@[simp] theorem coe_restrictC [TopologicalSpace L] :
    ⇑(restrictC A (ι := ι) (B := B)) = (restrict A : _ → Sol ι A) := rfl

theorem restrict_injective (S : Submonoid A) [IsLocalization S B] :
    Function.Injective (restrict A (ι := ι) (B := B)) := by
  intro q r h
  apply Sol.ext
  apply DFunLike.congr_fun (f := q.toRingHom) (g := r.toRingHom)
  apply IsLocalization.ringHom_ext S
  exact congrArg toRingHom h

end Restrict

section Away
variable (B) {ι : R →+* L} (s : A) [IsLocalization.Away s B]

/-- Point of a localization. -/
def liftAway (q : Sol ι A) (h : IsUnit (q s)) : Sol ι B :=
  ⟨IsLocalization.Away.lift s (g := q.toRingHom) h, fun a => by
    rw [IsScalarTower.algebraMap_apply R A B, IsLocalization.Away.lift_eq]
    exact q.commutes a⟩

@[simp] theorem liftAway_apply (q : Sol ι A) (h) (a : A) :
    q.liftAway B s h (algebraMap A B a) = q a :=
  IsLocalization.Away.lift_eq s (g := q.toRingHom) h a

@[simp] theorem restrict_liftAway (q : Sol ι A) (h) :
    (q.liftAway B s h).restrict A = q :=
  Sol.ext (liftAway_apply B s q h)

variable {B}

theorem restrict_isUnit (q : Sol ι B) : IsUnit (q.restrict A s) :=
  (IsLocalization.Away.algebraMap_isUnit (S := B) s).map q

theorem range_restrict_away :
    Set.range (restrict A (ι := ι) (B := B)) = {x | IsUnit (x s)} :=
  Set.ext fun x => ⟨by rintro ⟨q,rfl⟩; exact q.restrict_isUnit s,
    fun h => ⟨x.liftAway B s h, restrict_liftAway ..⟩⟩

end Away

open Analytic

variable (A) in

theorem regAt_restrict {k : Reg} {ι : R →+* ℂ} (q : Sol ι B) :
    RegAt k (restrict A) q :=
  q.regAt_comp _

/-- Regularity into a localization is detected before localizing. -/
theorem regAt_restrict_iff (S : Submonoid A) [IsLocalization S B] {ι : R →+* ℂ}
    {X : Type*} [TopologicalSpace X] [Plots X] {x : X} {f : X → Sol ι B} {k : Reg} :
    RegAt k (restrict A ∘ f) x ↔ RegAt k f x := by
  refine ⟨fun h => ?_, fun h => (regAt_restrict _ _).comp h⟩
  rw [regAt_iff] at h ⊢
  filter_upwards [h] with y hy b
  obtain ⟨⟨a,s⟩,hb⟩ := IsLocalization.surj S b
  have hn (z : X) : (restrict A ∘ f) z s ≠ 0 :=
    ((IsLocalization.map_units B s).map (f z)).ne_zero
  have eq : (fun z => f z b) =
      (fun z => (restrict A ∘ f) z a / (restrict A ∘ f) z s) := by
    funext z
    rw [eq_div_iff (hn z)]
    change _ * f z _ = f z _
    rw [← map_mul]
    exact congrArg (f z) hb
  rw [eq]
  exact (hy a).div (hy s) (hn y)

section AwayComplex
variable (B) {ι : R →+* ℂ} (s : A) [IsLocalization.Away s B]

def awayHomeo : Sol ι B ≃ₜ {x : Sol ι A | x s ≠ 0} where
  toFun q := ⟨q.restrict A, (q.restrict_isUnit s).ne_zero⟩
  invFun x := x.val.liftAway B s (isUnit_iff_ne_zero.mpr x.property)
  left_inv _ := restrict_injective (Submonoid.powers s) (restrict_liftAway ..)
  right_inv _ := Subtype.ext (restrict_liftAway ..)
  continuous_toFun := (continuous_restrict _).subtype_mk _
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro x
    apply RegAt.continuousAt (k := .hol)
    rw [← regAt_restrict_iff (Submonoid.powers s)]
    simpa only [Function.comp_def, restrict_liftAway] using
      (regAt_subtype_val (k := .hol) (x := x))

@[simp] 
theorem val_awayHomeo (q : Sol ι B) : (awayHomeo B s q).val = q.restrict A := rfl

@[simp] 
theorem restrict_awayHomeo_symm (x : {x : Sol ι A | x s ≠ 0}) :
    ((awayHomeo B s).symm x).restrict A = x.val := restrict_liftAway ..

theorem regAt_awayHomeo {k : Reg} (q : Sol ι B) :
    RegAt k (awayHomeo B s) q :=
  regAt_subtype.mpr (regAt_restrict ..)

theorem regAt_awayHomeo_symm {k : Reg} (x : {x : Sol ι A | x s ≠ 0}) :
    RegAt k (awayHomeo B s).symm x := by
  rw [← regAt_restrict_iff (Submonoid.powers s)]
  simpa only [Function.comp_def, restrict_awayHomeo_symm] using
    (regAt_subtype_val (k := k) (x := x))

theorem isOpen_away : IsOpen {x : Sol ι A | x s ≠ 0} :=
  isOpen_ne_fun (continuous_apply _) continuous_const

include s in
theorem isOpenEmbedding_restrict_away :
    IsOpenEmbedding (restrict A (ι := ι) (B := B)) :=
  (isOpen_away _).isOpenEmbedding_subtypeVal.comp (awayHomeo (ι := ι) B s).isOpenEmbedding

/-- An affine principal open as a chart (when nonempty). -/
theorem exists_chart_away (hne : Nonempty (Sol ι B)) :
    ∃ e : Chart (Sol ι B) (Sol ι A),
      ⇑e = restrict A ∧ e.source = Set.univ ∧ e.target = {x | x s ≠ 0} := by
  let e := RegChart.ofHomeomorph (k := .hol) (awayHomeo (ι := ι) B s)
    (regAt_awayHomeo B s) (regAt_awayHomeo_symm B s)
  obtain ⟨q⟩ := hne
  refine ⟨e.trans (Chart.subtype _ ⟨_,(e q).property⟩), rfl, ?_, ?_⟩
  · erw [RegChart.trans_source, Chart.subtype_source, (isOpen_away _).interior_eq,
      Subtype.coe_preimage_self, Set.preimage_univ, Set.inter_univ]
    rfl
  · erw [RegChart.trans_target, Chart.subtype_target, (isOpen_away _).interior_eq,
      show e.target = Set.univ from rfl, Set.preimage_univ, Set.inter_univ]

end AwayComplex

section Proper
variable {ι : R →+* L}
open Polynomial

theorem isRoot_restrict {b : B} {p : A[X]} (h : aeval b p = 0) (q : Sol ι B) :
    (p.map (q.restrict A).toRingHom).IsRoot (q b) := by
  change (p.map (q.toRingHom.comp (algebraMap A B))).IsRoot (q.toRingHom b)
  rw [IsRoot, ← Polynomial.map_map, eval_map, eval₂_at_apply, eval_map,
    ← aeval_def, h, map_zero]

open scoped NNReal

private theorem continuous_cb {A R : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : R →+* ℂ} {p : A[X]} (hp : p.Monic) :
    Continuous (fun q : Sol ι A => (p.map q.toRingHom).cauchyBound) := by
  simp only [cauchyBound, (hp.map _).leadingCoeff, nnnorm_one, div_one, hp.natDegree_map,
    coeff_map, coe_toRingHom]
  exact Continuous.add (Continuous.finset_sup_apply (fun i _ =>
    (continuous_apply (p.coeff i)).nnnorm)) continuous_const

variable (A) in
/-- The complex-points map of an integral algebra is proper. -/
theorem isProperMap_restrict [Algebra.IsIntegral A B] {σ : R →+* ℂ} :
    IsProperMap (restrict A (ι := σ) (B := B)) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_restrict _, ?_⟩
  intro 𝒰 x hx
  have hcoord (b : B) : ∃ z : ℂ, Tendsto (fun q => q b) (𝒰 : Filter (Sol σ B)) (𝓝 z) := by
    obtain ⟨p, hp, hb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    obtain ⟨d,hd⟩ := exists_gt (p.map x.toRingHom).cauchyBound
    have hd' : ∀ᶠ q in (𝒰 : Filter (Sol σ B)), (p.map (q.restrict A).toRingHom).cauchyBound < d :=
      ((continuous_cb hp).continuousAt.tendsto.comp hx).eventually (gt_mem_nhds hd)
    have hlim : ↑(𝒰.map fun q => q b) ≤ 𝓟 (Metric.closedBall (0 : ℂ) d) := by
      apply le_principal_iff.mpr
      change ∀ᶠ q in (𝒰 : Filter (Sol σ B)), dist (q b) 0 ≤ d
      filter_upwards [hd'] with q hq
      rw [dist_zero_right]
      exact NNReal.coe_le_coe.mpr
        (((isRoot_restrict hb q).norm_lt_cauchyBound (hp.map _).ne_zero).trans hq).le
    obtain ⟨z,-,hz⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds _ hlim
    exact ⟨z,hz⟩
  choose z hz using hcoord
  let q : Sol σ B :=
    { toFun := z
      map_add' := fun a b => tendsto_nhds_unique_of_eventuallyEq (hz _) ((hz a).add (hz b))
        (.of_forall fun q => map_add q _ _)
      map_mul' := fun a b => tendsto_nhds_unique_of_eventuallyEq (hz _) ((hz a).mul (hz b))
        (.of_forall fun q => map_mul q _ _)
      map_zero' := tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun q => map_zero q)
      map_one' := tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun q => map_one q)
      commutes' := fun _ => tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun q => q.commutes _) }
  refine ⟨q, Sol.ext fun a => tendsto_nhds_unique (hz (algebraMap A B a))
    ((continuous_apply a).continuousAt.tendsto.comp hx), ?_⟩
  exact tendsto_id'.mp (isEmbedding.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hz))

end Proper

section Fiber

variable (B) {ι : R →+* L}

def restrictFiberEquiv (p : Sol ι A) :
    {q : Sol ι B // q.restrict A = p} ≃ Sol p.toRingHom B where
  toFun q := ⟨q.val.toRingHom, fun a => DFunLike.congr_fun q.property a⟩
  invFun q := ⟨⟨q.toRingHom, fun r => by
    rw [IsScalarTower.algebraMap_apply R A B, q.commutes']
    exact p.commutes r⟩, Sol.ext fun a => q.commutes a⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_restrictFiber [Module.Finite A B] {K : Type*} [Field K]
    {σ : R →+* K} (p : Sol σ A) :
    {q : Sol σ B | q.restrict A = p}.Finite := by
  let := p.toRingHom.toAlgebra
  exact Set.finite_coe_iff.mp (Finite.of_equiv (B →ₐ[A] K)
    ((restrictFiberEquiv B p).trans equivAlgHom).symm)

end Fiber

section Poly
open Polynomial

def polynomialEquiv (ι : R →+* L) : Sol ι R[X] ≃ L where
  toFun p := p X
  invFun z := ⟨eval₂RingHom ι z, fun a => by rw [Polynomial.algebraMap_eq]; simp⟩
  right_inv z := eval₂_X ..
  left_inv p := by
    apply Sol.ext
    change ∀ a, (eval₂RingHom ι (p X)) a = p.toRingHom a
    apply DFunLike.congr_fun
    apply Polynomial.ringHom_ext
    · intro a; simpa [Polynomial.algebraMap_eq] using (p.commutes a).symm
    · simp

@[simp] theorem polynomialEquiv_apply (ι : R →+* L) (p) : polynomialEquiv ι p = p X := rfl

@[simp] theorem polynomialEquiv_symm_apply (ι : R →+* L) (z) (a : R[X]) :
    (polynomialEquiv ι).symm z a = a.eval₂ ι z := rfl

theorem regAt_polynomialEquiv_symm {k : Reg} (ι : R →+* ℂ) (z) :
    RegAt k (polynomialEquiv ι).symm z := by
  refine regAt_iff.mpr <| .of_forall fun w a => ?_
  induction a using Polynomial.induction_on' with
  | monomial =>
    simp only [polynomialEquiv_symm_apply, eval₂_monomial]
    exact regAt_const.mul (regAt_id.pow _)
  | add a b ha hb => simp only [map_add]; exact ha.add hb

def polynomialHomeo (ι : R →+* ℂ) : Sol ι R[X] ≃ₜ ℂ where
  toEquiv := polynomialEquiv ι
  continuous_toFun := continuous_apply _
  continuous_invFun := continuous_iff_continuousAt.mpr fun z =>
    (regAt_polynomialEquiv_symm (k := .hol) ι z).continuousAt

@[simp] theorem polynomialHomeo_apply (ι : R →+* ℂ) (p) : polynomialHomeo ι p = p X := rfl

@[simp] theorem polynomialHomeo_symm_apply (ι : R →+* ℂ) (z) (a : R[X]) :
    (polynomialHomeo ι).symm z a = a.eval₂ ι z := rfl

end Poly

end OAI.NumberTheory.Transcendence.Sol

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.ShrinkSpec
section

/-!
# Shrinking an affine curve

For a smooth affine curve over a field of characteristic zero we need
cofinal charts by finite étale covers of punctured lines. We state the
projection and navigation specifications here:

* `Shrinking.projection`: a finite projection étale over 0, taking prescribed
  closed points to 0. Over a punctured line, this gives the desired cover.
* `Shrinking.inside`: basis of principal neighbourhoods of cover type.
* `CurveTopo`: charts, and lifting paths up to homotopy upon deleting finitely
  many points.
* `CurveConn`: comparison of geometric and analytic connectivity.

Also provides APIs for points, projection on complex points and so forth.
-/

section
noncomputable section

open Polynomial TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

/-- Geometrically connected (affine definition, quantifying over field
extensions). Includes nonempty. -/
def GeoConn (k A : Type) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K], ConnectedSpace (PrimeSpectrum (K ⊗[k] A))

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

/-- A finite projection giving an affine cover after inverting `d`. The
particular choice of punctures is for convenience. -/
structure Projection (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  t : A
  finite : (aeval (R := k) t).Finite
  L : Line k
  B : Cover L
  [alg : Algebra A B]
  [tower : IsScalarTower k A B]
  t_map : algebraMap A B t = B.t
  away : IsLocalization.Away (aeval t L.d) B
  good : L.d.eval 0 ≠ 0
  one : L.d.eval 1 = 0
  neg_one : L.d.eval (-1) = 0

instance fieldb79p0 : OAI.projectionType (@Projection.alg) := @Projection.alg
instance fieldb79p1 : OAI.projectionType (@Projection.tower) := @Projection.tower

namespace Projection

variable (P : Projection k A)

/-- Element to invert in `A`. -/
def s : A := aeval P.t P.L.d

instance : IsLocalization.Away P.s P.B := P.away

variable {K : Type} [Field K] {ι : k →+* K}

/-- Projection on points. -/
def z (x : Sol ι A) := x P.t

@[simp] 
lemma z_restrict (y : Sol ι P.B) :
    P.z (y.restrict A) = P.B.z y := by
  rw [z, Sol.restrict_apply, P.t_map]; rfl

lemma apply_s (x : Sol ι A) :
    x P.s = P.L.d.eval₂ ι (P.z x) := by
  let := ι.toAlgebra
  change Sol.equivAlgHom x (aeval _ _) = aeval (P.z x) _
  rw [← aeval_algHom_apply]; rfl

lemma ne_zero_of_z {x : Sol ι A} (h : P.z x = 0) : x P.s ≠ 0 := by
  rw [P.apply_s, h, ← map_zero ι, eval₂_at_apply]
  exact ι.injective.ne P.good

section

variable [Algebra k[X] A] [IsScalarTower k k[X] A]

private lemma z_eq (h : algebraMap k[X] A X = P.t) :
    P.z (ι := ι) = Sol.polynomialEquiv ι ∘ Sol.restrict k[X] := by
  funext x
  simp only [z, Function.comp_apply, Sol.polynomialEquiv_apply, Sol.restrict_apply, h]

end

lemma finite_fiber (a : K) : {x : Sol ι A | P.z x = a}.Finite := by
  let := (aeval (R := k) P.t).toRingHom.toAlgebra
  let : IsScalarTower k k[X] A := .of_algebraMap_eq (fun a => (aeval P.t |>.commutes a).symm)
  let : Module.Finite k[X] A := P.finite
  simp_rw [P.z_eq (aeval_X ..), Function.comp_apply, ← Equiv.eq_symm_apply]
  exact Sol.finite_restrictFiber ..

variable (σ : k →+* ℂ)

lemma isProperMap : IsProperMap (P.z (ι := σ)) := by
  let := (aeval (R := k) P.t).toRingHom.toAlgebra
  let : IsScalarTower k k[X] A := .of_algebraMap_eq (fun a => (aeval P.t |>.commutes a).symm)
  let : Module.Finite k[X] A := P.finite
  rw [P.z_eq (aeval_X ..)]
  exact (Sol.polynomialHomeo σ).isProperMap.comp (Sol.isProperMap_restrict _)

lemma mem_poles (x : Sol σ A) : P.z x ∈ P.L.poles σ ↔ x P.s = 0 := by
  rw [P.apply_s, P.L.mem_poles]

lemma range_restrict :
    Set.range (Sol.restrict A (ι := σ) (B := P.B)) = P.z ⁻¹' U (P.L.poles σ) := by
  rw [Sol.range_restrict_away P.s]
  ext; simp [P.mem_poles]

lemma finite_compl :
    (Set.range (Sol.restrict A (ι := σ) (B := P.B)))ᶜ.Finite := by
  rw [P.range_restrict, ← Set.preimage_compl, U, compl_compl]
  exact (P.L.poles σ).finite_toSet.preimage' fun z _ => P.finite_fiber z

lemma one_mem_poles : 1 ∈ P.L.poles σ := by
  rw [P.L.mem_poles, ← map_one σ, eval₂_at_apply, P.one, map_zero]

lemma neg_one_mem_poles : -1 ∈ P.L.poles σ := by
  rw [P.L.mem_poles, ← map_one σ, ← map_neg, eval₂_at_apply, P.neg_one, map_zero]

lemma two_le_poles : 2 ≤ (P.L.poles σ).card :=
  Finset.one_lt_card.mpr ⟨_,P.one_mem_poles σ,_,P.neg_one_mem_poles σ,by norm_num⟩

end Projection

/-- Shrinking specifications. -/
class Shrinking : Prop where
  projection (k A : Type) [Field k] [CharZero k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (S : Finset (MaximalSpectrum A)) :
    ∃ P : Projection k A, ∀ m ∈ S, P.t ∈ m.asIdeal
  inside (k : Type) {A : Type} [Field k] [CharZero k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (p : Ideal A) [p.IsPrime] (x : A) (hx : x ∉ p) :
    ∃ (L : Line k) (B : Cover L) (_ : Algebra A B) (s : A),
      IsScalarTower k A B ∧ IsLocalization.Away s B ∧ x ∣ s ∧ s ∉ p

lemma Shrinking.rational [Shrinking] [CharZero k] [SmoothCurve k A]
    (S : Finset (Sol (RingHom.id k) A)) :
    ∃ P : Projection k A, ∀ x ∈ S, P.z x = 0 := by
  classical
  let m (x : Sol (RingHom.id k) A) : MaximalSpectrum A :=
    ⟨RingHom.ker x, RingHom.ker_isMaximal_of_surjective x fun a => ⟨_, x.commutes a⟩⟩
  obtain ⟨P,h⟩ := Shrinking.projection k A (S.image m)
  exact ⟨P,fun x hx => h (m x) (Finset.mem_image_of_mem m hx)⟩

open Analytic Topology

/-- Topology specifications. Last conclusion concerns finite deletions. -/
class CurveTopo : Prop where
  chart {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {σ : k →+* ℂ} (x : Sol σ A) :
    ∃ e : Chart (Sol σ A) ℂ, x ∈ e.source
  loc {k : Type} (A : Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (σ : k →+* ℂ) :
    LocallyPathConnectedSpace (Sol σ A)
  finite {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {σ : k →+* ℂ} {X : Type} [TopologicalSpace X]
      (f : C(X, Sol σ A)) (hf : IsOpenEmbedding f) (hfin : (Set.range f)ᶜ.Finite) :
    DenseRange f ∧ (ConnectedSpace X ↔ ConnectedSpace (Sol σ A)) ∧
    ∀ x y : X, Function.Surjective (fun p : πpath x y => p.map f)

/-- Connectivity specification. -/
class CurveConn : Prop where
  iff_connected {k : Type} (A : Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (σ : k →+* ℂ) :
    GeoConn k A ↔ ConnectedSpace (Sol σ A)

variable [SmoothCurve k A]

lemma GeoConn.connected [CurveConn] (h : GeoConn k A) (σ : k →+* ℂ) :
    ConnectedSpace (Sol σ A) :=
  (CurveConn.iff_connected A σ).mp h

lemma GeoConn.pathConnected [CurveConn] [CurveTopo] (h : GeoConn k A) (σ : k →+* ℂ) :
    PathConnectedSpace (Sol σ A) := by
  have := CurveTopo.loc A σ
  exact pathConnectedSpace_iff_connectedSpace.mpr (h.connected σ)

namespace Projection
variable [CurveTopo] (P : Projection k A) (σ : k →+* ℂ)

lemma denseRange : DenseRange (Sol.restrict A (B := P.B) (ι := σ)) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).1

lemma connected_iff : ConnectedSpace (Sol σ P.B) ↔ ConnectedSpace (Sol σ A) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).2.1

lemma surjective_path (x y : Sol σ P.B) :
    Function.Surjective (fun p : πpath x y => p.map (Sol.restrictC A)) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).2.2 x y

include σ in
lemma geoConn_iff [CurveConn] : GeoConn k P.B ↔ GeoConn k A := by
  rw [CurveConn.iff_connected _ σ, CurveConn.iff_connected A σ, P.connected_iff]

end Projection

end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Cover.RET
section

/-!
# Riemann existence for finite covers: interface

We will prove `A.isCoveringMap ι` (in a separate file). `Cover.RET`
below gives our Riemann existence claims.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] {L : Line k}

def proj (A : Cover L) (ι : k →+* ℂ) (p : A.Pt ι) : U (L.poles ι) :=
  ⟨A.z p, A.z_notMem_poles p⟩

section

variable (A : Cover L) (ι : k →+* ℂ)

@[simp] theorem coe_proj (p : A.Pt ι) : (A.proj ι p : ℂ) = A.z p := rfl

theorem continuous_proj : Continuous (A.proj ι) :=
  Continuous.subtype_mk (A.continuous_z ι) _

def projFiber (x : U (L.poles ι)) :
    (A.proj ι ⁻¹' {x}) ≃ A.Fiber ι x.val :=
  Equiv.subtypeEquiv (Equiv.refl _) fun _ => Subtype.ext_iff

theorem finite_fiber_proj (x : U (L.poles ι)) :
    (A.proj ι ⁻¹' {x}).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (A.projFiber ι x).symm)

theorem card_fiber_proj (x : U (L.poles ι)) :
    Nat.card (A.proj ι ⁻¹' {x}) = A.deg := by
  rw [Nat.card_congr (A.projFiber ι x), Nat.card_eq_fintype_card]
  exact A.card_fiber (mt (L.mem_poles ..).mpr x.property)

theorem surjective_proj (h : 0 < A.deg) : Function.Surjective (A.proj ι) := by
  intro x
  rw [← A.card_fiber_proj ι x] at h
  exact Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp h).1

variable {A ι}
variable {B : Cover L}

@[simp] theorem proj_pull (f : A →ₐ[L.R] B) (p : B.Pt ι) :
    A.proj ι (pull f p) = B.proj ι p :=
  Subtype.ext (z_pull f p)

theorem pull_injective (ι : k →+* ℂ) :
    Function.Injective (fun f : A →ₐ[L.R] B => pull f (ι := ι)) := by
  intro f g e
  exact DFunLike.ext _ _ fun a => B.pt_ext ι fun p =>
    DFunLike.congr_fun (congrFun e p) a

end

/-- Algebraicity of clopens, also with descent to an algebraically
closed field. -/
class Clopen : Prop where
  exists_idempotent {k : Type} [Field k] [IsAlgClosed k] {L : Line k}
    (A : Cover L) (ι : k →+* ℂ) (S : Set (A.Pt ι)) (h : IsClopen S) :
    ∃ a : A, IsIdempotentElem a ∧ ∀ p : A.Pt ι, p a = 1 ↔ p ∈ S

class RET : Prop where
  /-- Full faithfulness. -/
  full {k : Type} [Field k] [IsAlgClosed k] {L : Line k} {A B : Cover L}
    {ι : k →+* ℂ}
    (g : B.Pt ι → A.Pt ι) (hc : Continuous g) (hg : ∀ p, A.z (g p) = B.z p) :
    ∃! f : A →ₐ[L.R] B, pull f = g
  /-- Essential surjectivity, after *some* finite extension. -/
  ess_surj_finite {k : Type} [Field k] [Algebra k ℂ]
    (L : Line k) {X : Type} [TopologicalSpace X]
    (p : X → U (L.poles (algebraMap k ℂ))) (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ K : IntermediateField k ℂ, FiniteDimensional k K ∧
    ∃ A : Cover (L.map (algebraMap k K)), ∃ e : X ≃ₜ A.Pt (algebraMap K ℂ),
      ∀ x, A.z (e x) = p x

namespace RET
variable [RET]

theorem ess_surj [IsAlgClosed k]
    (L : Line k) (ι : k →+* ℂ) {X : Type} [TopologicalSpace X]
    (p : X → U (L.poles ι)) (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ A : Cover L, ∃ e : X ≃ₜ A.Pt ι, ∀ x, A.proj ι (e x) = p x := by
  let := ι.toAlgebra
  obtain ⟨K,hK,A,e,he⟩ := ess_surj_finite L p hp hf
  let f : K →ₐ[k] k := IsAlgClosed.lift
  have hι : ι.comp f.toRingHom = algebraMap K ℂ := by
    apply DFunLike.ext
    intro x
    have : algebraMap k K (f x) = x := f.injective (f.commutes _)
    exact congrArg (algebraMap K ℂ) this
  have hL : Line.Change f.toRingHom (L.map (algebraMap k K)) L :=
    ⟨by simp [Line.map, Polynomial.map_map]⟩
  exact ⟨_, e.trans ((A.changeTo hL).homeo hι).symm,
    fun x => Subtype.ext (((A.changeTo hL).z_homeo_symm hι _).trans (he x))⟩

theorem cofinal
    (L : Line k) (ι : k →+* ℂ) {X : Type} [TopologicalSpace X]
    (p : X → U (L.poles ι)) (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ A : Cover L, ∃ f : X → A.Pt ι, Continuous f ∧ Function.Injective f ∧
      ∀ x, A.proj ι (f x) = p x := by
  let := ι.toAlgebra
  obtain ⟨K,hK,A,e,he⟩ := ess_surj_finite L p hp hf
  have : CharZero k := ι.charZero
  let hL := L.change (algebraMap k K)
  exact ⟨A.restrict hL, A.restrictPt hL (ι := algebraMap K ℂ) ∘ e,
    (A.continuous_restrictPt hL).comp e.continuous,
    (A.injective_restrictPt hL).comp e.injective,
    fun x => Subtype.ext ((A.z_restrictPt hL _).trans (he x))⟩

end RET

section
variable {A B C : Cover L} {ι : k →+* ℂ}

private theorem pull_id (p : A.Pt ι) : pull (AlgHom.id L.R A) p = p := rfl

private theorem pull_comp (f : B →ₐ[L.R] C) (g : A →ₐ[L.R] B) (p : C.Pt ι) :
    pull (f.comp g) p = pull g (pull f p) := rfl

theorem exists_equiv_of_full (e : B.Pt ι ≃ₜ A.Pt ι)
    (hz : ∀ p, A.z (e p) = B.z p)
    (full : ∀ {A B : Cover L} (g : B.Pt ι → A.Pt ι), Continuous g →
      (∀ p, A.z (g p) = B.z p) → ∃ f : A →ₐ[L.R] B, pull f = g) :
    ∃ f : A ≃ₐ[L.R] B, pull f.toAlgHom = e := by
  obtain ⟨f,hf⟩ := full e e.continuous hz
  obtain ⟨g,hg⟩ := full e.symm e.symm.continuous (fun p => by rw [← hz, e.apply_symm_apply])
  exact ⟨AlgEquiv.ofAlgHom f g
    (pull_injective ι (by funext p; simp [pull_comp,pull_id,hg,hf]))
    (pull_injective ι (by funext p; simp [pull_comp,pull_id,hg,hf])), hf⟩

theorem RET.exists_equiv [RET] [IsAlgClosed k] (e : B.Pt ι ≃ₜ A.Pt ι)
    (hz : ∀ p, A.z (e p) = B.z p) : ∃ f : A ≃ₐ[L.R] B, pull f.toAlgHom = e :=
  exists_equiv_of_full e hz fun g hc hg => (RET.full g hc hg).exists

end

end OAI.NumberTheory.Transcendence.Curves.Cover

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.An.Immersion
section

/-!
# Holomorphic immersions and embeddings

Topological and local analytic predicates on plot spaces. We use split immersions
(split at the level of germs), to have local extension of holomorphic functions.
On manifolds these are the maps with injective differential.
-/

section
noncomputable section

open Filter Topology Function

namespace OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z W : Type*}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W]

structure HolImmersionAt (f : X → Y) (x : X) : Prop where
  holAt : HolAt f x
  exists_retract : ∃ g, HolAt g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id

def HolImmersion (f : X → Y) : Prop :=
  ∀ x, HolImmersionAt f x

structure HolEmbedding (f : X → Y) : Prop where
  holImmersion : HolImmersion f
  isEmbedding : IsEmbedding f

structure HolIsoAt (f : X → Y) (x : X) : Prop where
  holAt : HolAt f x
  exists_inverse : ∃ g, HolAt g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id ∧ f ∘ g =ᶠ[𝓝 (f x)] id

variable {f f' : X → Y} {g : Y → Z} {x : X} {y : Y} {z : Z}
private theorem regAt_prodMap {p : Z → W} {k : Reg} (hf : RegAt k f x) (hp : RegAt k p z) :
    RegAt k (Prod.map f p) (x,z) :=
  (hf.comp regAt_fst).prodMk (hp.comp regAt_snd)

namespace HolImmersionAt

theorem of_comp (hg : HolAt g (f x)) (hf : HolAt f x)
    (h : HolImmersionAt (g ∘ f) x) : HolImmersionAt f x :=
  ⟨hf, let ⟨_,hr,e⟩ := h.exists_retract; ⟨_,hr.comp (f := g) hg,e⟩⟩

protected theorem id : HolImmersionAt id x := ⟨regAt_id,_,regAt_id,.rfl⟩

theorem congr (h : HolImmersionAt f x) (e : f =ᶠ[𝓝 x] f') : HolImmersionAt f' x :=
  ⟨h.holAt.congr e, let ⟨r,hr,he⟩ := h.exists_retract
                    ⟨r,e.self_of_nhds ▸ hr,(e.symm.fun_comp r).trans he⟩⟩

theorem comp (hg : HolImmersionAt g (f x)) (hf : HolImmersionAt f x) :
    HolImmersionAt (g ∘ f) x := by
  obtain ⟨r,hr,er⟩ := hf.exists_retract
  obtain ⟨s,hs,es⟩ := hg.exists_retract
  refine ⟨hg.holAt.comp hf.holAt, r ∘ s, RegAt.comp ?_ hs,
    ((es.comp_tendsto hf.holAt.continuousAt).fun_comp r).trans er⟩
  rwa [show s ((g ∘ f) x) = _ from es.self_of_nhds]

theorem eventually (h : HolImmersionAt f x) : ∀ᶠ u in 𝓝 x, HolImmersionAt f u := by
  obtain ⟨r,hr,e⟩ := h.exists_retract
  filter_upwards [h.holAt.eventually, h.holAt.continuousAt.tendsto.eventually hr.eventually,
    eventually_eventually_nhds.mpr e] with _ h k e
  exact ⟨h,r,k,e⟩

theorem injOn (h : HolImmersionAt f x) : ∃ s ∈ 𝓝 x, Set.InjOn f s :=
  let ⟨r,_,e⟩ := h.exists_retract
  ⟨_,e,fun _ hx _ hy hxy => hx.symm.trans ((congrArg r hxy).trans hy)⟩

theorem regAt_comp_iff {p : Z → X} {k : Reg} (h : HolImmersionAt f (p z))
    (hp : ContinuousAt p z) : RegAt k (f ∘ p) z ↔ RegAt k p z := by
  obtain ⟨r,hr,e⟩ := h.exists_retract
  exact ⟨fun h' => (hr.of_holAt.comp (f := f ∘ p) h').congr (e.comp_tendsto hp),
    fun h' => h.holAt.of_holAt.comp h'⟩

theorem prodMk (h : HolImmersionAt f x) {p : X → Z} (hp : HolAt p x) :
    HolImmersionAt (fun u => (f u, p u)) x :=
  of_comp regAt_fst (h.holAt.prodMk hp) h

theorem prodMap (h : HolImmersionAt f x) {p : Z → W} (hp : HolImmersionAt p z) :
    HolImmersionAt (Prod.map f p) (x,z) := by
  obtain ⟨r,hr,er⟩ := h.exists_retract
  obtain ⟨s,hs,es⟩ := hp.exists_retract
  refine ⟨regAt_prodMap h.holAt hp.holAt, Prod.map r s, regAt_prodMap hr hs, ?_⟩
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually er,
    continuous_snd.continuousAt.tendsto.eventually es] with _ e e'
  exact Prod.ext e e'

end HolImmersionAt

namespace HolImmersion

theorem holAt (h : HolImmersion f) (x : X) : HolAt f x := (h x).holAt

theorem continuous (h : HolImmersion f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.holAt x).continuousAt

theorem isLocallyInjective (h : HolImmersion f) : IsLocallyInjective f :=
  isLocallyInjective_iff_nhds.mpr fun x => (h x).injOn

protected theorem id : HolImmersion (id : X → X) := fun _ => .id

theorem comp (hg : HolImmersion g) (hf : HolImmersion f) : HolImmersion (g ∘ f) :=
  fun _ => (hg _).comp (hf _)

theorem holEmbedding [CompactSpace X] [T2Space Y] (h : HolImmersion f)
    (hi : Injective f) : HolEmbedding f :=
  ⟨h, (h.continuous.isClosedEmbedding hi).isEmbedding⟩

end HolImmersion

namespace HolEmbedding

theorem holAt (h : HolEmbedding f) (x : X) : HolAt f x := h.holImmersion.holAt x
theorem continuous (h : HolEmbedding f) : Continuous f := h.isEmbedding.continuous
theorem injective (h : HolEmbedding f) : Injective f := h.isEmbedding.injective

protected theorem id : HolEmbedding (id : X → X) := ⟨.id, .id⟩

theorem comp (hg : HolEmbedding g) (hf : HolEmbedding f) : HolEmbedding (g ∘ f) :=
  ⟨hg.holImmersion.comp hf.holImmersion, hg.isEmbedding.comp hf.isEmbedding⟩

theorem regAt_comp_iff {p : Z → X} {k : Reg} (h : HolEmbedding f) :
    RegAt k (f ∘ p) z ↔ RegAt k p z :=
  ⟨fun h' => ((h.holImmersion _).regAt_comp_iff
      (h.isEmbedding.continuousAt_iff.mpr h'.continuousAt)).mp h',
   fun h' => (h.holAt _).of_holAt.comp h'⟩

theorem of_comp (hg : ∀ y, HolAt g y) (hf : ∀ x, HolAt f x)
    (h : HolEmbedding (g ∘ f)) : HolEmbedding f := by
  have he : HolImmersion f := fun _ => .of_comp (hg _) (hf _) (h.holImmersion _)
  exact ⟨he, .of_comp he.continuous
    (continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt) h.isEmbedding⟩

theorem comp_iff (hg : HolEmbedding g) :
    HolEmbedding (g ∘ f) ↔ HolEmbedding f :=
  ⟨fun h => .of_comp hg.holAt (fun x => hg.regAt_comp_iff.mp (h.holAt x)) h, hg.comp⟩

theorem prodMk (h : HolEmbedding f) {p : X → Z} (hp : ∀ x, HolAt p x) :
    HolEmbedding (fun u => (f u, p u)) :=
  of_comp (fun _ => regAt_fst) (fun x => (h.holAt x).prodMk (hp x)) h

theorem prodMap (h : HolEmbedding f) {p : Z → W} (hp : HolEmbedding p) :
    HolEmbedding (Prod.map f p) :=
  ⟨fun _ => (h.holImmersion _).prodMap (hp.holImmersion _), h.isEmbedding.prodMap hp.isEmbedding⟩

end HolEmbedding

namespace HolIsoAt

theorem holImmersionAt (h : HolIsoAt f x) : HolImmersionAt f x :=
  ⟨h.holAt, let ⟨_,hr,e,_⟩ := h.exists_inverse; ⟨_,hr,e⟩⟩

theorem map_nhds_eq (h : HolIsoAt f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨g,hg,e,e'⟩ := h.exists_inverse
  have eg : Tendsto g (𝓝 (f x)) (𝓝 x) :=
    hg.continuousAt.tendsto.trans_eq (congrArg nhds e.self_of_nhds)
  refine le_antisymm h.holAt.continuousAt ?_
  simpa only [map_map, map_congr e', map_id] using map_mono (m := f) eg

theorem of_map_nhds (h : HolImmersionAt f x) (hm : 𝓝 (f x) ≤ map f (𝓝 x)) :
    HolIsoAt f x := by
  obtain ⟨g,hg,e⟩ := h.exists_retract
  refine ⟨h.holAt,g,hg,e,?_⟩
  apply Eventually.filter_mono hm
  exact eventually_map.mpr (e.fun_comp f)

protected theorem id : HolIsoAt id x := of_map_nhds .id (by simp)

theorem congr (h : HolIsoAt f x) (e : f =ᶠ[𝓝 x] f') : HolIsoAt f' x :=
  of_map_nhds (h.holImmersionAt.congr e)
    (by rw [← e.self_of_nhds, ← map_congr e, h.map_nhds_eq])

theorem comp (hg : HolIsoAt g (f x)) (hf : HolIsoAt f x) :
    HolIsoAt (g ∘ f) x :=
  of_map_nhds (hg.holImmersionAt.comp hf.holImmersionAt)
    (by rw [← map_map, hf.map_nhds_eq, hg.map_nhds_eq]; exact le_rfl)

theorem exists_chart_subset {s : Set X} (h : HolIsoAt f x) (hs : s ∈ 𝓝 x) :
    ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f ∧ e.source ⊆ s := by
  obtain ⟨g,hg,e,e'⟩ := h.exists_inverse
  obtain ⟨U,hU,oU,hx⟩ := mem_nhds_iff.mp (inter_mem hs (e.and h.holAt.eventually))
  obtain ⟨V,hV,oV,hy⟩ := mem_nhds_iff.mp (e'.and hg.eventually)
  refine ⟨RegChart.ofPartialEquiv {
    toFun := f
    invFun := g
    source := U ∩ f ⁻¹' V
    target := V ∩ g ⁻¹' U
    map_source' := fun _ h => ⟨h.2, show (g ∘ f) _ ∈ U by rw [(hU h.1).2.1]; exact h.1⟩
    map_target' := fun _ h => ⟨h.2, show (f ∘ g) _ ∈ V by rw [(hV h.1).1]; exact h.1⟩
    left_inv' := fun _ h => (hU h.1).2.1
    right_inv' := fun _ h => (hV h.1).1
  } ?_ ?_ (fun _ h => (hU h.1).2.2) (fun _ h => (hV h.1).2), ⟨hx,hy⟩,rfl,
    fun _ h => (hU h.1).1⟩
  · exact ContinuousOn.isOpen_inter_preimage
      (fun _ h => (hU h).2.2.continuousAt.continuousWithinAt) oU oV
  · exact ContinuousOn.isOpen_inter_preimage
      (fun _ h => (hV h).2.continuousAt.continuousWithinAt) oV oU

theorem exists_chart (h : HolIsoAt f x) : ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f :=
  let ⟨e,a,b,_⟩ := h.exists_chart_subset univ_mem
  ⟨e,a,b⟩

end HolIsoAt

theorem RegChart.holIsoAt (e : Chart X Y) (hx : x ∈ e.source) : HolIsoAt e x :=
  ⟨e.regAt hx, e.symm, e.symm_regAt (e.map_source hx), e.eventually_left_inv hx,
    e.eventually_right_inv (e.map_source hx)⟩

namespace HolIsoAt

theorem hasDim_iff {n : ℕ} (h : HolIsoAt f x) : HasDim x n ↔ HasDim (f x) n := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  exact (e.hasDim_iff hx).symm

theorem cdim_eq (h : HolIsoAt f x) : cdim x = cdim (f x) := by
  by_cases hx : ∃ n, HasDim x n
  · obtain ⟨n,hx⟩ := hx
    rw [hx.cdim_eq, (h.hasDim_iff.mp hx).cdim_eq]
  · have hy : ¬ ∃ n, HasDim (f x) n := by simpa only [h.hasDim_iff] using hx
    rw [cdim, cdim, dite_eq_right hx, dite_eq_right hy]

theorem eventually (h : HolIsoAt f x) : ∀ᶠ u in 𝓝 x, HolIsoAt f u := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  exact (e.open_source.eventually_mem hx).mono fun _ => e.holIsoAt

theorem regAt_comp_iff {k : Reg} (h : HolIsoAt f x) :
    RegAt k (g ∘ f) x ↔ RegAt k g (f x) := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  exact e.regAt_comp_iff (Reg.le_hol _) hx

theorem symm {r : Y → X} (h : HolIsoAt f x) (hr : r ∘ f =ᶠ[𝓝 x] id) :
    HolIsoAt r (f x) := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  refine (e.symm.holIsoAt (e.map_source hx)).congr ?_
  rw [← h.map_nhds_eq, EventuallyEq, eventually_map]
  filter_upwards [e.eventually_left_inv hx, hr] with _ a b using a.trans b.symm

theorem exists_symm (h : HolIsoAt f x) :
    ∃ r, HolIsoAt r (f x) ∧ r ∘ f =ᶠ[𝓝 x] id ∧ f ∘ r =ᶠ[𝓝 (f x)] id :=
  let ⟨r,_,l,t⟩ := h.exists_inverse
  ⟨r,h.symm l,l,t⟩

theorem prodMap (h : HolIsoAt f x) {p : Z → W} (hp : HolIsoAt p z) :
    HolIsoAt (Prod.map f p) (x,z) := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  obtain ⟨e',hz,rfl⟩ := hp.exists_chart
  exact (e.prod e').holIsoAt ⟨hx,hz⟩

theorem holImmersionAt_comp_iff (h : HolIsoAt f x) :
    HolImmersionAt (g ∘ f) x ↔ HolImmersionAt g (f x) := by
  obtain ⟨r,hr,l,t⟩ := h.exists_symm
  have lr : r (f x) = x := l.self_of_nhds
  refine ⟨fun hg => (HolImmersionAt.comp (g := g ∘ f) ?_ hr.holImmersionAt).congr (t.fun_comp g),
    fun hg => hg.comp h.holImmersionAt⟩
  rwa [lr]

theorem comp_iff (h : HolIsoAt f x) :
    HolIsoAt (g ∘ f) x ↔ HolIsoAt g (f x) :=
  ⟨fun hg => of_map_nhds (h.holImmersionAt_comp_iff.mp hg.holImmersionAt)
    (by rw [← h.map_nhds_eq, map_map, hg.map_nhds_eq]; exact le_rfl),
   fun hg => hg.comp h⟩

theorem postcomp_iff (h : HolIsoAt g (f x)) (hf : ContinuousAt f x) :
    HolIsoAt (g ∘ f) x ↔ HolIsoAt f x := by
  obtain ⟨r,hr,l,t⟩ := h.exists_symm
  exact ⟨fun hg => (hr.comp (f := g ∘ f) hg).congr (l.comp_tendsto hf), h.comp⟩

theorem isLocalHomeomorph (h : ∀ x, HolIsoAt f x) : IsLocalHomeomorph f := by
  intro x
  obtain ⟨e,hx,rfl⟩ := (h x).exists_chart
  exact ⟨e.toOpenPartialHomeomorph,hx,rfl⟩

theorem subtype_val {s : Set X} {p : s} (h : s ∈ 𝓝 (p : X)) :
    HolIsoAt Subtype.val p :=
  (Chart.subtype s ⟨_,p.2⟩).holIsoAt (mem_interior_iff_mem_nhds.mpr h)

theorem ofHomeomorph (e : X ≃ₜ Y) (he : HolAt e x) (hs : HolAt e.symm (e x)) :
    HolIsoAt e x :=
  ⟨he, e.symm, hs, .of_forall (e.symm_apply_apply), .of_forall (e.apply_symm_apply)⟩

end HolIsoAt

theorem HolEmbedding.subtype_val {s : Set X} (hs : IsOpen s) :
    HolEmbedding (Subtype.val : s → X) :=
  ⟨fun p => (HolIsoAt.subtype_val (hs.mem_nhds p.2)).holImmersionAt, .subtypeVal⟩

theorem HolEmbedding.ofHomeomorph (e : X ≃ₜ Y) (he : ∀ x, HolAt e x)
    (hs : ∀ y, HolAt e.symm y) : HolEmbedding e :=
  ⟨fun _ => (HolIsoAt.ofHomeomorph e (he _) (hs _)).holImmersionAt, e.isEmbedding⟩

theorem HolEmbedding.holIsoAt_range (h : HolEmbedding f) (x : X) :
    HolIsoAt h.isEmbedding.toHomeomorph x :=
  .of_map_nhds
    (.of_comp regAt_subtype_val (regAt_subtype.mpr (h.holAt x)) (h.holImmersion x))
    (Homeomorph.map_nhds_eq _ x).ge

end OAI.NumberTheory.Transcendence.Analytic

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.An.Eval
section

/-!
# Characterizing the analytic topology via regular functions

* Support to the underlying scheme is continuous.
* Locally-defined regular functions give holomorphic functions on complex points.
* Convergence iff convergence of supports and convergence on regularly defined raws.
* Criteria for continuity and regularity.
* Maps for open immersions are local charts.
* Compatibility with binary products and fiber products.

All of this is absolute and without finiteness hypotheses.
-/

section
noncomputable section

open CategoryTheory Topology Filter OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}} {R : Type} [CommRing R] {k : Reg}
    {T : Type*} [TopologicalSpace T] [Plots T] {t : T}

namespace Sp

theorem complex_support_mem (x : (Sp R).pt ℂ) (r : R) :
    x.support ∈ PrimeSpectrum.basicOpen r ↔ x.toRingHom r ≠ 0 := by
  rw [← pt_toRingHom x, toRingHom_pt]
  change (¬¬IsUnit (x.toRingHom r)) ↔ _
  simp

theorem continuous_support :
    Continuous (fun x : (Sp R).pt ℂ => x.support) := by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨r,rfl⟩
  have e : ((fun x : (Sp R).pt ℂ => x.support) ⁻¹' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum _)))
      = {x | x.toRingHom r ≠ 0} := Set.ext fun x => complex_support_mem x r
  erw [e]
  exact isOpen_ne_fun (continuous_toRingHom_apply R r) continuous_const

end Sp

theorem Scheme.pt.continuous_support :
    Continuous (fun x : X.pt ℂ => x.support) := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_complex_iff.mpr
  intro R _ g
  exact hU.preimage (g.continuous.comp Sp.continuous_support)

namespace Sp

private lemma exists_fraction (x : Sp R) (a : (Sp R).Os x) :
    ∃ r s : R, IsUnit (raw s x) ∧ a * raw s x = raw r x := by
  let p : PrimeSpectrum R := x
  let B := (Spec.structureSheaf R).presheaf.stalk p
  have h (r) : raw r x = algebraMap R B r := raw_eq_germ r x
  obtain ⟨⟨r,s⟩,e⟩ := IsLocalization.surj p.asIdeal.primeCompl (show B from a)
  refine ⟨r,s,?_,?_⟩
  · rw [h]
    exact IsLocalization.map_units B s
  · rw [h,h]
    exact e

theorem regAt_eval {x : (Sp R).pt ℂ} {f : (Sp R).Raw}
    (h : (Sp R).RegAt x.support f) :
    RegAt k (fun y => y.eval f) x := by
  obtain ⟨r,s,u,e⟩ := exists_fraction _ (f x.support)
  have hs : x.toRingHom s ≠ 0 := by
    rw [← eval_raw]
    exact (u.map x.evalOs).ne_zero
  have he := (h.mul (regAt_raw s _)).eventuallyEq (regAt_raw r _) e
  apply ((regAt_toRingHom_apply x r).div (regAt_toRingHom_apply x s) hs).congr
  filter_upwards [continuous_support.continuousAt.tendsto.eventually he,
      (continuous_toRingHom_apply R s).continuousAt.eventually_ne hs] with y ey hy
  apply (div_eq_iff hy).mpr
  rw [← eval_raw, ← eval_raw, ← map_mul]
  exact y.eval_congr ey.symm

end Sp

section Final

variable {Z : Type*} [TopologicalSpace Z] {f : X.pt ℂ → Z} {U : Set (X.pt ℂ)}

theorem Scheme.pt.continuousOn_iff (hU : IsOpen U) :
    ContinuousOn f U ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      ContinuousOn (f ∘ g.pt) (g.pt ⁻¹' U) := by
  refine ⟨fun h R _ g => h.comp g.continuous_pt.continuousOn (fun _ => id), fun h => ?_⟩
  rw [continuousOn_open_iff hU]
  intro V hV
  apply isOpen_complex_iff.mpr
  intro R _ g
  exact (h R g).isOpen_inter_preimage (hU.preimage g.continuous_pt) hV

variable [Plots Z]

theorem regOn_pt_iff (hU : IsOpen U) :
    RegOn k f U ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      RegOn k (f ∘ g.pt) (g.pt ⁻¹' U) := by
  refine ⟨fun h _ _ g _ hx => (h hx).comp (g.regAt_pt _), fun h => ?_⟩
  have hc := (Scheme.pt.continuousOn_iff hU).mpr
    (fun R _ g => (h R g).continuousOn)
  intro x hx
  filter_upwards [hU.eventually_mem hx] with y hy
  refine ⟨hc.continuousAt (hU.mem_nhds hy), ?_⟩
  rintro l le _ p s rfl ⟨R, _, g, q, e, hq⟩
  rw [e.eq_of_nhds] at hy
  exact (((h R g hy).mono le).comp (Sp.regAt_point_iff.mpr hq)).plotAt.congr (e.symm.fun_comp f)

end Final

theorem Scheme.pt.regAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => y.eval f) x := by
  obtain ⟨U,hx,hU⟩ := h.exists_regOn
  have ho := U.isOpen.preimage continuous_support
  refine (regOn_pt_iff ho).mpr ?_ hx
  intro R _ g
  simp only [Function.comp_def, eval_pt]
  intro y hy
  exact Sp.regAt_eval ((hU _ hy).map g _)

theorem Scheme.RegAt.holAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    HolAt (fun y => y.eval f) x := pt.regAt_eval h

theorem Scheme.pt.continuousAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    ContinuousAt (fun y => y.eval f) x :=
  h.holAt_eval.continuousAt

namespace Scheme.pt

variable {I : Type*} {l : Filter I}

theorem exists_affine (x : X.pt ℂ) :
    ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X) (_ : IsOpenImmersion g)
      (y : (Sp R).pt ℂ), g.pt y = x := by
  let f := X.affineCover.f (X.affineCover.idx x.support)
  have h : x.support ∈ Set.range f := X.affineCover.covers _
  have : IsOpenImmersion f := by unfold f; infer_instance
  have e := x.pt_lift f h
  exact ⟨_, _, f, this, _, e⟩

theorem eventually_range_pt (g : X ⟶ Y) [IsOpenImmersion g] (x : X.pt ℂ)
    {v : I → Y.pt ℂ}
    (h : Tendsto (fun i => (v i).support) l (𝓝 (g.pt x).support)) :
    ∀ᶠ i in l, v i ∈ Set.range g.pt := by
  have := g.isOpenEmbedding.isOpen_range.eventually_mem
    (show (g.pt x).support ∈ Set.range g from ⟨_,rfl⟩)
  exact (h.eventually this).mono fun _ => (mem_range_pt_iff _ _).mpr

theorem pull_eval (g : X ⟶ Y) [SurjectiveOnStalks g]
    {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    ∃ s : Y.Raw, Y.RegAt (g.pt x).support s ∧
      ∀ᶠ z in 𝓝 x.support, g.rawMap s z = f z := by
  obtain ⟨a,e⟩ := g.stalkMap_surjective x.support (f x.support)
  obtain ⟨s,hs,rfl⟩ := Y.exists_regAt a
  exact ⟨s,hs,(hs.map g _).eventuallyEq h e⟩

section Limit

def EvalLimit (u : I → X.pt ℂ) (l : Filter I) (x : X.pt ℂ) : Prop :=
  Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
  ∀ f : X.Raw, X.RegAt x.support f →
    Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f))

variable {u : I → X.pt ℂ} {x : X.pt ℂ}

theorem EvalLimit.of_preimmersion
    (g : X ⟶ Y) [IsPreimmersion g] {v : I → Y.pt ℂ}
    (h : EvalLimit v l (g.pt x)) (e : v =ᶠ[l] g.pt ∘ u) :
    EvalLimit u l x := by
  have hc : Tendsto (fun i => (u i).support) l (𝓝 x.support) :=
    g.isEmbedding.tendsto_nhds_iff.mpr (h.1.congr' (e.fun_comp support))
  refine ⟨hc, fun f hf => ?_⟩
  obtain ⟨s,hs,es⟩ := pull_eval g hf
  have ht := h.2 s hs
  rw [eval_pt, x.eval_congr es.self_of_nhds] at ht
  apply ht.congr'
  filter_upwards [e,hc.eventually es] with i ei hi
  rw [ei, Function.comp_apply, eval_pt]
  exact (u i).eval_congr hi

theorem EvalLimit.tendsto_affine {u : I → (Sp R).pt ℂ} {x : (Sp R).pt ℂ}
    (h : EvalLimit u l x) : Tendsto u l (𝓝 x) := by
  rw [(Sp.isEmbedding_toRingHom R).tendsto_nhds_iff,tendsto_pi_nhds]
  intro r
  simpa only [Sp.eval_raw] using! h.2 _ (Sp.regAt_raw r _)

theorem EvalLimit.tendsto (h : EvalLimit u l x) : Tendsto u l (𝓝 x) := by
  classical
  obtain ⟨R,_,g,_,z,rfl⟩ := exists_affine x
  let v : I → (Sp R).pt ℂ := fun i =>
    if h : u i ∈ Set.range g.pt then h.choose else z
  have e : g.pt ∘ v =ᶠ[l] u := by
    filter_upwards [eventually_range_pt g z h.1] with i hi
    simp only [Function.comp_apply,v,dite_eq_left hi]
    exact hi.choose_spec
  have hv := (EvalLimit.of_preimmersion g h e.symm).tendsto_affine
  exact (g.continuous_pt.continuousAt.tendsto.comp hv).congr' e

theorem tendsto_iff : Tendsto u l (𝓝 x) ↔
    Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
    ∀ f : X.Raw, X.RegAt x.support f →
      Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f)) :=
  ⟨fun h => ⟨continuous_support.continuousAt.tendsto.comp h,
    fun _ hf => (continuousAt_eval hf).tendsto.comp h⟩,
   EvalLimit.tendsto⟩

end Limit

omit [Plots T] in
theorem continuousAt_iff {u : T → X.pt ℂ} : ContinuousAt u t ↔
    ContinuousAt (fun z => (u z).support) t ∧
    ∀ f : X.Raw, X.RegAt (u t).support f → ContinuousAt (fun z => (u z).eval f) t :=
  tendsto_iff

section Regular

def EvalReg (k : Reg) (u : T → X.pt ℂ) (t : T) : Prop :=
  ∀ᶠ z in 𝓝 t, ContinuousAt (fun w => (u w).support) z ∧
    ∀ f : X.Raw, X.RegAt (u z).support f → OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun w => (u w).eval f) z

variable {u : T → X.pt ℂ}

theorem EvalReg.of_preimmersion (g : X ⟶ Y) [IsPreimmersion g]
    {v : T → Y.pt ℂ} (h : EvalReg k v t) (e : v =ᶠ[𝓝 t] g.pt ∘ u) :
    EvalReg k u t := by
  unfold EvalReg
  filter_upwards [h,e.eventuallyEq_nhds] with z hz ez
  have hc : ContinuousAt (fun w => (u w).support) z :=
    g.isEmbedding.continuousAt_iff.mpr (hz.1.congr (ez.fun_comp support))
  refine ⟨hc, fun f hf => ?_⟩
  obtain ⟨s,hs,es⟩ := pull_eval g hf
  apply (hz.2 s (by rw [ez.eq_of_nhds]; exact hs)).congr
  filter_upwards [ez,hc.tendsto.eventually es] with w ew hw
  rw [ew, Function.comp_apply, eval_pt]
  exact (u w).eval_congr hw

theorem EvalReg.affine {u : T → (Sp R).pt ℂ} (h : EvalReg k u t) : OAI.NumberTheory.Transcendence.Analytic.RegAt k u t := by
  rw [Sp.regAt_point_iff, regAt_pi']
  filter_upwards [h] with z hz
  intro r
  simpa only [Sp.eval_raw] using! hz.2 _ (Sp.regAt_raw r _)

theorem EvalReg.regAt (h : EvalReg k u t) : OAI.NumberTheory.Transcendence.Analytic.RegAt k u t := by
  classical
  obtain ⟨R,_,g,_,x,hx⟩ := exists_affine (u t)
  let v : T → (Sp R).pt ℂ := fun z =>
    if h : u z ∈ Set.range g.pt then h.choose else x
  have he : ∀ᶠ z in 𝓝 t, u z ∈ Set.range g.pt :=
    eventually_range_pt g x (by rw [hx]; exact h.self_of_nhds.1)
  have e : g.pt ∘ v =ᶠ[𝓝 t] u := by
    filter_upwards [he] with z hz
    simp only [Function.comp_apply,v,dite_eq_left hz]
    exact hz.choose_spec
  have hv := (EvalReg.of_preimmersion g h e.symm).affine
  exact ((g.regAt_pt _).comp hv).congr e

theorem regAt_iff : OAI.NumberTheory.Transcendence.Analytic.RegAt k u t ↔
    ∀ᶠ z in 𝓝 t, ContinuousAt (fun w => (u w).support) z ∧
      ∀ f : X.Raw, X.RegAt (u z).support f → OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun w => (u w).eval f) z :=
  ⟨fun h => h.eventually.mono (fun _ hz =>
      ⟨continuous_support.continuousAt.comp hz.continuousAt,
       fun _ hf => (regAt_eval hf).comp hz⟩),
    EvalReg.regAt⟩

end Regular
end Scheme.pt

namespace Scheme.Hom

variable (f : X ⟶ Y)

theorem range_pt_support [SurjectiveOnStalks f] {K : Type} [Field K] :
    Set.range (f.pt : X.pt K → _) = pt.support ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨z,hz⟩
    let g := y.evalOs' _ hz.symm
    have hk : RingHom.ker (f.mapOs z) ≤ RingHom.ker g := by
      intro a ha
      apply RingHom.mem_ker.mpr
      by_contra h
      have hu := (isUnit_map_iff g a).mp (isUnit_iff_ne_zero.mpr h)
      exact (hu.map (f.mapOs z)).ne_zero ha
    let h := (f.mapOs z).liftOfSurjective (f.stalkMap_surjective z) ⟨g,hk⟩
    have e : h.comp (f.mapOs z) = g := RingHom.liftOfSurjective_comp ..
    refine ⟨(X.ptOs z).map h, ?_⟩
    rw [pt.pt_map, pt_ptOs, pt.map_map,e]
    exact y.ptOs_map_evalOs' _ _

theorem isEmbedding_pt [IsPreimmersion f] :
    IsEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨isInducing_iff_nhds.mpr (fun x =>
    le_antisymm (map_le_iff_le_comap.mp f.continuous_pt.continuousAt) ?_), f.pt_injective⟩
  have ht : Tendsto (f.pt ∘ id) (comap f.pt (𝓝 (f.pt x))) (𝓝 (f.pt x)) :=
    map_le_iff_le_comap.mpr le_rfl
  exact tendsto_id'.mp (pt.EvalLimit.of_preimmersion f (u := id)
    (pt.tendsto_iff.mp ht) .rfl).tendsto

theorem isOpenEmbedding_pt [IsOpenImmersion f] :
    IsOpenEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨f.isEmbedding_pt, ?_⟩
  rw [range_pt_support]
  exact f.isOpenEmbedding.isOpen_range.preimage pt.continuous_support

theorem isClosedEmbedding_pt [IsClosedImmersion f] :
    IsClosedEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨f.isEmbedding_pt, ?_⟩
  rw [range_pt_support]
  exact f.isClosedEmbedding.isClosed_range.preimage pt.continuous_support

theorem regAt_pt_comp_iff [IsPreimmersion f] {u : T → X.pt ℂ} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun z => f.pt (u z)) t ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k u t :=
  ⟨fun h => (pt.EvalReg.of_preimmersion f (pt.regAt_iff.mp h) .rfl).regAt,
    fun h => (f.regAt_pt _).comp h⟩

variable {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}

def anSupport (π : X ⟶ S) (s : S.pt ℂ) : C(π.An s, X) :=
  ⟨fun x => x.1.support, pt.continuous_support.comp continuous_subtype_val⟩

theorem regAt_eval {x : π.An s} {v : X.Raw} (h : X.RegAt x.1.support v) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y : π.An s => y.1.eval v) x :=
  (pt.regAt_eval h).comp regAt_subtype_val

theorem regAt_an_iff {u : T → π.An s} : OAI.NumberTheory.Transcendence.Analytic.RegAt k u t ↔
    ∀ᶠ z in 𝓝 t, ContinuousAt (fun w => (u w).1.support) z ∧
      ∀ v : X.Raw, X.RegAt (u z).1.support v → OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun w => (u w).1.eval v) z :=
  regAt_subtype.trans pt.regAt_iff

theorem tendsto_an_iff {I : Type*} {l : Filter I} {u : I → π.An s} {x : π.An s} :
    Tendsto u l (𝓝 x) ↔
      Tendsto (fun i => (u i).1.support) l (𝓝 x.1.support) ∧
      ∀ v : X.Raw, X.RegAt x.1.support v →
        Tendsto (fun i => (u i).1.eval v) l (𝓝 (x.1.eval v)) :=
  IsEmbedding.subtypeVal.tendsto_nhds_iff.trans pt.tendsto_iff

theorem support_an (w : f ≫ π' = π) (x : π.An s) :
    (f.an w x).1.support = f x.1.support := rfl

theorem isEmbedding_an [IsPreimmersion f] (w : f ≫ π' = π) :
    IsEmbedding (f.an (s := s) w) :=
  IsEmbedding.of_comp (f.continuous_an w) continuous_subtype_val
    (f.isEmbedding_pt.comp IsEmbedding.subtypeVal)

theorem regAt_an_comp_iff [IsPreimmersion f] (w : f ≫ π' = π) {u : T → π.An s} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun z => f.an w (u z)) t ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k u t := by
  rw [regAt_subtype, regAt_subtype]
  exact f.regAt_pt_comp_iff

theorem range_an_support [SurjectiveOnStalks f] (w : f ≫ π' = π) :
    Set.range (f.an (s := s) w) = (π'.anSupport s) ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · intro hy
    obtain ⟨x,hx⟩ : y.1 ∈ Set.range f.pt := by rw [f.range_pt_support]; exact hy
    exact ⟨⟨x, by rw [← w,pt.pt_comp,hx,y.2]⟩,Subtype.ext hx⟩

theorem isOpenEmbedding_an [IsOpenImmersion f] (w : f ≫ π' = π) :
    IsOpenEmbedding (f.an (s := s) w) :=
  ⟨f.isEmbedding_an w, by
    rw [range_an_support]
    exact f.isOpenEmbedding.isOpen_range.preimage (π'.anSupport s).continuous⟩

theorem isClosedEmbedding_an [IsClosedImmersion f] (w : f ≫ π' = π) :
    IsClosedEmbedding (f.an (s := s) w) :=
  ⟨f.isEmbedding_an w, by
    rw [range_an_support]
    exact f.isClosedEmbedding.isClosed_range.preimage (π'.anSupport s).continuous⟩

def chartOpenAux {U V : Type} [TopologicalSpace U] [Plots U]
    [TopologicalSpace V] [Plots V] [Nonempty U]
    (g : U → V) (h : IsOpenEmbedding g) (hg : ∀ u, HolAt g u)
    (hi : ∀ (v : V → U) (x : V), HolAt (fun z => g (v z)) x → HolAt v x) :
    OAI.NumberTheory.Transcendence.Analytic.Chart U V where
  toOpenPartialHomeomorph := h.toOpenPartialHomeomorph g
  regOn _ _ := hg _
  regOn_symm := by
    let e := h.toOpenPartialHomeomorph g
    intro x hx
    exact hi _ x (regAt_id.congr
      ((e.open_target.eventually_mem hx).mono fun _ hy => (e.right_inv hy).symm))

def ptOpenChart [IsOpenImmersion f] [Nonempty (X.pt ℂ)] :
    OAI.NumberTheory.Transcendence.Analytic.Chart (X.pt ℂ) (Y.pt ℂ) :=
  chartOpenAux f.pt f.isOpenEmbedding_pt f.regAt_pt (fun _ _ => f.regAt_pt_comp_iff.mp)

def anOpenChart [IsOpenImmersion f] [Nonempty (π.An s)] (w : f ≫ π' = π) :
    OAI.NumberTheory.Transcendence.Analytic.Chart (π.An s) (π'.An s) :=
  chartOpenAux (f.an w) (f.isOpenEmbedding_an w) (f.regAt_an w)
    (fun _ _ => (f.regAt_an_comp_iff w).mp)

variable [IsOpenImmersion f]

section

variable [Nonempty (X.pt ℂ)]

@[simp] theorem ptOpenChart_source : f.ptOpenChart.source = Set.univ := rfl

@[simp] theorem ptOpenChart_target : f.ptOpenChart.target = Set.range f.pt :=
  f.isOpenEmbedding_pt.toOpenPartialHomeomorph_target _

@[simp] theorem coe_ptOpenChart : (f.ptOpenChart : X.pt ℂ → Y.pt ℂ) = f.pt := rfl

end

section

variable [Nonempty (π.An s)] (w : f ≫ π' = π)

@[simp] theorem anOpenChart_source :
    (f.anOpenChart (s := s) w).source = Set.univ := rfl

@[simp] theorem anOpenChart_target :
    (f.anOpenChart (s := s) w).target = Set.range (f.an w) :=
  (f.isOpenEmbedding_an w).toOpenPartialHomeomorph_target _

@[simp] theorem coe_anOpenChart :
    (f.anOpenChart w : π.An s → π'.An s) = f.an w := rfl

end

end Scheme.Hom

namespace Scheme.pt
open CategoryTheory.Limits

def prodPair (x : X.pt ℂ) (y : Y.pt ℂ) : (X ⨯ Y).pt ℂ :=
  ⟨prod.lift x.hom y.hom⟩

lemma fst_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.fst (prodPair x y) = x := pt.ext (prod.lift_fst ..)
lemma snd_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.snd (prodPair x y) = y := pt.ext (prod.lift_snd ..)

lemma prodPair_eq (z : (X ⨯ Y).pt ℂ) :
    prodPair (Hom.pt prod.fst z) (Hom.pt prod.snd z) = z :=
  pt.ext (prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..))

private lemma holPair_affine {A : Type} [CommRing A]
    (f : Sp R ⟶ X) (g : Sp A ⟶ Y)
    (w : (Sp R).pt ℂ × (Sp A).pt ℂ) :
    HolAt (fun z => prodPair (f.pt z.1) (g.pt z.2)) w := by
  let V := (Sp R).pt ℂ × (Sp A).pt ℂ
  let H : Subalgebra ℂ (V → ℂ) :=
    { carrier := {p | ∀ z, HolAt p z}
      algebraMap_mem' := fun _ _ => regAt_const
      , add_mem' := fun a b z => (a z).add (b z)
      mul_mem' := fun a b z => (a z).mul (b z) }
  let a := (RingHom.pi fun z : V => z.1.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_fst)
  let b := (RingHom.pi fun z : V => z.2.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_snd)
  let p := prod.lift (Sp.map a ≫ f) (Sp.map b ≫ g)
  let φ (z : V) := (Pi.evalRingHom _ z).comp H.val.toRingHom
  have hφ : HolAt (fun z => Sp.pt (φ z)) w :=
    Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (Eventually.of_forall fun z q => q.2 z))
  apply ((p.regAt_pt _).comp hφ).congr (Eventually.of_forall fun z => ?_)
  rw [Function.comp_apply, ← prodPair_eq (p.pt _)]
  unfold p
  rw [← pt_comp, ← pt_comp, prod.lift_fst, prod.lift_snd,
    pt_comp, pt_comp, Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt]
  have ha : (φ z).comp a = z.1.toRingHom := RingHom.ext fun _ => rfl
  have hb : (φ z).comp b = z.2.toRingHom := RingHom.ext fun _ => rfl
  rw [ha,hb,Sp.pt_toRingHom,Sp.pt_toRingHom]

lemma holPair (w : X.pt ℂ × Y.pt ℂ) : HolAt (fun z => prodPair z.1 z.2) w := by
  obtain ⟨x,y⟩ := w
  obtain ⟨R,_,f,_,x,rfl⟩ := exists_affine x
  obtain ⟨A,_,g,_,y,rfl⟩ := exists_affine y
  have : Nonempty ((Sp R).pt ℂ) := ⟨x⟩
  have : Nonempty ((Sp A).pt ℂ) := ⟨y⟩
  exact ((f.ptOpenChart.prod g.ptOpenChart).regAt_comp_iff
    (x := (x,y)) le_rfl ⟨trivial,trivial⟩).mp (holPair_affine f g _)

/-- Absolute product on complex points. -/
def prodHomeomorph (X Y : Scheme.{0}) : (X ⨯ Y).pt ℂ ≃ₜ X.pt ℂ × Y.pt ℂ where
  toFun z := (Hom.pt prod.fst z, Hom.pt prod.snd z)
  invFun w := ⟨prod.lift w.1.hom w.2.hom⟩
  left_inv := prodPair_eq
  right_inv _ := Prod.ext (fst_prodPair _ _) (snd_prodPair _ _)
  continuous_toFun := (Hom.continuous_pt _).prodMk (Hom.continuous_pt _)
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ => (holPair _).continuousAt

theorem regAt_prodHomeomorph (z : (X ⨯ Y).pt ℂ) : OAI.NumberTheory.Transcendence.Analytic.RegAt k (prodHomeomorph X Y) z :=
  (Hom.regAt_pt _ _).prodMk (Hom.regAt_pt _ _)

theorem regAt_prodHomeomorph_symm (w : X.pt ℂ × Y.pt ℂ) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (prodHomeomorph X Y).symm w :=
  (holPair w).mono (Reg.le_hol _)

theorem regAt_prod_iff {u : T → (X ⨯ Y).pt ℂ} : OAI.NumberTheory.Transcendence.Analytic.RegAt k u t ↔
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun z => Hom.pt prod.fst (u z)) t ∧ OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun z => Hom.pt prod.snd (u z)) t :=
  ⟨fun h => ⟨(Hom.regAt_pt _ _).comp h, (Hom.regAt_pt _ _).comp h⟩,
   fun h => ((regAt_prodHomeomorph_symm _).comp (h.1.prodMk h.2)).congr
    (Eventually.of_forall fun _ => prodPair_eq _)⟩

end Scheme.pt

end AlgebraicGeometry

open AlgebraicGeometry CategoryTheory.Limits
variable {X Y S : Scheme.{0}} {k : Reg}
    {T : Type*} [TopologicalSpace T] [Plots T] {t : T}
section Pullback

variable {P : Scheme.{0}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)

include h

theorem isImmersion_prod_of_isPullback : IsImmersion (prod.lift a b) := by
  have hd : IsPullback (a ≫ f) (prod.lift a b) (prod.lift (𝟙 S) (𝟙 S)) (prod.map f g) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · simp [h.w]
    · intro _ _ _ _ e
      exact h.hom_ext
        (by simpa [prod.lift_fst] using congrArg (· ≫ prod.fst) e)
        (by simpa [prod.lift_snd] using congrArg (· ≫ prod.snd) e)
    · intro _ u v e
      have e₁ : (v ≫ prod.fst) ≫ f = u := by simpa [prod.lift_fst] using congrArg (· ≫ prod.fst) e.symm
      have e₂ : (v ≫ prod.snd) ≫ g = u := by simpa [prod.lift_snd] using congrArg (· ≫ prod.snd) e.symm
      refine ⟨h.lift _ _ (e₁.trans e₂.symm), ?_, ?_⟩
      · rw [← Category.assoc, h.lift_fst, e₁]
      · apply prod.hom_ext <;> simp
  exact MorphismProperty.of_isPullback (P := @IsImmersion) hd inferInstance

open Scheme

theorem CategoryTheory.IsPullback.isEmbedding_pt :
    IsEmbedding (fun z : P.pt ℂ => (a.pt z, b.pt z)) := by
  have := isImmersion_prod_of_isPullback h
  have e : (pt.prodHomeomorph X Y) ∘ (prod.lift a b).pt =
      (fun z => (a.pt z, b.pt z)) := by
    funext z
    change (Hom.pt prod.fst _, Hom.pt prod.snd _) = _
    rw [← pt.pt_comp, ← pt.pt_comp, prod.lift_fst, prod.lift_snd]
  rw [← e]
  exact (pt.prodHomeomorph X Y).isEmbedding.comp (prod.lift a b).isEmbedding_pt

theorem CategoryTheory.IsPullback.regAt_pt_iff {u : T → P.pt ℂ} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k u t ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun z => a.pt (u z)) t ∧ OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun z => b.pt (u z)) t := by
  have := isImmersion_prod_of_isPullback h
  rw [← (prod.lift a b).regAt_pt_comp_iff, pt.regAt_prod_iff]
  simp only [← pt.pt_comp, prod.lift_fst, prod.lift_snd]

theorem CategoryTheory.IsPullback.range_pt :
    Set.range (fun z : P.pt ℂ => (a.pt z, b.pt z)) =
      {p | f.pt p.1 = g.pt p.2} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact (pt.pt_comp _ _ _).symm.trans (by rw [h.w]; exact pt.pt_comp _ _ _)
  · intro hp
    exact ⟨⟨h.lift p.1.hom p.2.hom (congrArg pt.hom hp)⟩,
      Prod.ext (pt.ext (h.lift_fst ..)) (pt.ext (h.lift_snd ..))⟩

variable {y : Y.pt ℂ} {s : S.pt ℂ} (e : g.pt y = s)

theorem CategoryTheory.IsPullback.regAt_anSq_iff {u : T → b.An y} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (a.anSq g h.w e ∘ u) t ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k u t := by
  rw [regAt_subtype, regAt_subtype, h.regAt_pt_iff]
  refine (and_iff_left ?_).symm
  exact regAt_const.congr (.of_forall fun z => (u z).2.symm)

theorem CategoryTheory.IsPullback.bijective_anSq :
    Function.Bijective (a.anSq g h.w e) := by
  constructor
  · intro x x' hx
    exact Subtype.ext (h.isEmbedding_pt.injective
      (Prod.ext (congrArg Subtype.val hx) (x.2.trans x'.2.symm)))
  · intro x
    have : (x.1,y) ∈ Set.range (fun z : P.pt ℂ => (a.pt z, b.pt z)) := by
      rw [h.range_pt]
      exact x.2.trans e.symm
    obtain ⟨z,hz⟩ := this
    exact ⟨⟨z,congrArg (fun v => v.2) hz⟩,Subtype.ext (congrArg (fun v => v.1) hz)⟩

/-- Base change for relative analytification. -/
def CategoryTheory.IsPullback.anHomeomorph : b.An y ≃ₜ f.An s where
  toEquiv := Equiv.ofBijective _ (h.bijective_anSq e)
  continuous_toFun := a.continuous_anSq g h.w e
  continuous_invFun := by
    let v := Equiv.ofBijective _ (h.bijective_anSq e)
    refine continuous_iff_continuousAt.mpr fun x => OAI.NumberTheory.Transcendence.Analytic.RegAt.continuousAt
      (k := .hol) ((h.regAt_anSq_iff e).mp ?_)
    exact regAt_id.congr (.of_forall fun z => (v.apply_symm_apply z).symm)

theorem CategoryTheory.IsPullback.coe_anHomeomorph :
    ⇑(h.anHomeomorph e) = a.anSq g h.w e := rfl

theorem CategoryTheory.IsPullback.regAt_anHomeomorph (x : b.An y) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (h.anHomeomorph e) x := a.regAt_anSq g h.w e x

theorem CategoryTheory.IsPullback.regAt_anHomeomorph_symm (x : f.An s) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (h.anHomeomorph e).symm x :=
  (h.regAt_anSq_iff e).mp (regAt_id.congr (.of_forall fun z =>
    ((h.anHomeomorph e).apply_symm_apply z).symm))

section

variable {π : P ⟶ S} (w : a ≫ f = π)

theorem CategoryTheory.IsPullback.regAt_anPair_iff {u : T → π.An s} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k u t ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k (a.an w ∘ u) t ∧ OAI.NumberTheory.Transcendence.Analytic.RegAt k (b.an (h.w.symm.trans w) ∘ u) t := by
  rw [regAt_subtype, h.regAt_pt_iff,
    regAt_subtype, regAt_subtype]
  rfl

theorem CategoryTheory.IsPullback.regAt_anProd_iff {u : T → π.An s} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun z => (a.an w (u z), b.an (h.w.symm.trans w) (u z))) t ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k u t := by
  rw [h.regAt_anPair_iff w]
  exact ⟨fun hu => ⟨hu.fst, hu.snd⟩, fun hu => hu.1.prodMk hu.2⟩

theorem CategoryTheory.IsPullback.bijective_anProd :
    Function.Bijective (fun z : π.An s => (a.an w z, b.an (h.w.symm.trans w) z)) := by
  constructor
  · intro x x' hx
    exact Subtype.ext (h.isEmbedding_pt.injective
      (congrArg (fun p => (p.1.1, p.2.1)) hx))
  · rintro ⟨x,y⟩
    have : (x.1,y.1) ∈ Set.range (fun z : P.pt ℂ => (a.pt z, b.pt z)) := by
      rw [h.range_pt]
      exact x.2.trans y.2.symm
    obtain ⟨z,hz⟩ := this
    have hx : a.pt z = x.1 := congrArg (fun v => v.1) hz
    exact ⟨⟨z,by rw [← w,pt.pt_comp,hx,x.2]⟩,
      Prod.ext (Subtype.ext hx) (Subtype.ext (congrArg (fun v => v.2) hz))⟩

/-- Products for relative analytification. -/
def CategoryTheory.IsPullback.anProdHomeomorph :
    π.An s ≃ₜ f.An s × g.An s where
  toEquiv := Equiv.ofBijective _ (h.bijective_anProd w)
  continuous_toFun := (a.continuous_an w).prodMk (b.continuous_an (h.w.symm.trans w))
  continuous_invFun := by
    let v := Equiv.ofBijective _ (h.bijective_anProd (s := s) w)
    refine continuous_iff_continuousAt.mpr fun x => OAI.NumberTheory.Transcendence.Analytic.RegAt.continuousAt
      (k := .hol) ((h.regAt_anProd_iff w).mp ?_)
    exact regAt_id.congr (.of_forall fun z => (v.apply_symm_apply z).symm)

theorem CategoryTheory.IsPullback.anProdHomeomorph_apply (x : π.An s) :
    h.anProdHomeomorph w x = (a.an w x, b.an (h.w.symm.trans w) x) := rfl

theorem CategoryTheory.IsPullback.regAt_anProdHomeomorph (x : π.An s) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (h.anProdHomeomorph w) x :=
  (a.regAt_an w x).prodMk (b.regAt_an (h.w.symm.trans w) x)

theorem CategoryTheory.IsPullback.regAt_anProdHomeomorph_symm (x : f.An s × g.An s) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (h.anProdHomeomorph w).symm x :=
  (h.regAt_anProd_iff w).mp (regAt_id.congr (.of_forall fun z =>
    ((h.anProdHomeomorph w).apply_symm_apply z).symm))

end

end Pullback

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.An.Separated
section

/-!
# Separated implies separated

And dually, open diagonal implies local injectivity. Also pullbacks as topological pullbacks.
-/

section
noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence.Analytic CategoryTheory CategoryTheory.Limits

open AlgebraicGeometry

variable {P X Y S : Scheme.{0}}

section Pullback
variable {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)

/-- Points of a scheme pullback as the topological pullback. -/
def CategoryTheory.IsPullback.ptHomeomorph :
    P.pt ℂ ≃ₜ Function.Pullback (f.pt : X.pt ℂ → _) g.pt :=
  h.isEmbedding_pt.toHomeomorph.trans (.setCongr h.range_pt)

theorem CategoryTheory.IsPullback.ptHomeomorph_val (z : P.pt ℂ) :
    (h.ptHomeomorph z).1 = (a.pt z, b.pt z) := rfl

variable {k : Reg}

theorem CategoryTheory.IsPullback.regAt_ptHomeomorph (z : P.pt ℂ) :
    RegAt k h.ptHomeomorph z :=
  regAt_subtype.mpr ((a.regAt_pt z).prodMk (b.regAt_pt z))

theorem CategoryTheory.IsPullback.regAt_ptHomeomorph_symm
    (w : Function.Pullback (f.pt : X.pt ℂ → _) g.pt) :
    RegAt k h.ptHomeomorph.symm w := by
  rw [h.regAt_pt_iff]
  refine (regAt_prod (h := fun p => (h.ptHomeomorph (h.ptHomeomorph.symm p)).1)).mp ?_
  exact regAt_subtype_val.congr (.of_forall fun p =>
    congrArg Subtype.val (h.ptHomeomorph.apply_symm_apply p).symm)

end Pullback

namespace AlgebraicGeometry

namespace Scheme.Hom

variable (f : X ⟶ Y) {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}

theorem toPullbackDiag_pt :
    toPullbackDiag (f.pt : X.pt ℂ → _) =
      (IsPullback.of_hasPullback f f).ptHomeomorph ∘ (pullback.diagonal f).pt := by
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply, IsPullback.ptHomeomorph_val, ← pt.pt_comp,
    pullback.diagonal_fst, pullback.diagonal_snd, pt.pt_id]
  rfl

section
variable [AlgebraicGeometry.IsSeparated f]

theorem isSeparatedMap_pt : IsSeparatedMap (f.pt : X.pt ℂ → _) := by
  rw [isSeparatedMap_iff_isClosedEmbedding, toPullbackDiag_pt]
  exact (Homeomorph.isClosedEmbedding _).comp (isClosedEmbedding_pt _)

theorem isSeparatedMap_an (w : f ≫ π' = π) : IsSeparatedMap (f.an (s := s) w) :=
  fun x y e => f.isSeparatedMap_pt.comp_right continuous_subtype_val Subtype.val_injective x y
    (congrArg Subtype.val e)

instance t2Space_an (y : Y.pt ℂ) : T2Space (f.An y) where
  t2 x x' := f.isSeparatedMap_pt.comp_right continuous_subtype_val Subtype.val_injective x x'
    (x.2.trans x'.2.symm)

end

instance AlgebraicGeometry.Scheme.pt.t2Space [Scheme.IsSeparated X] :
    T2Space (X.pt ℂ) where
  t2 x x' := (terminal.from X).isSeparatedMap_pt x x' (pt.ext (Subsingleton.elim ..))

section

variable [IsOpenImmersion (pullback.diagonal f)]

theorem isLocallyInjective_pt : IsLocallyInjective (f.pt : X.pt ℂ → _) := by
  rw [IsLocallyInjective_iff_isOpenEmbedding, toPullbackDiag_pt]
  exact (Homeomorph.isOpenEmbedding _).comp (isOpenEmbedding_pt _)

theorem isLocallyInjective_an (w : f ≫ π' = π) : IsLocallyInjective (f.an (s := s) w) := by
  intro x
  obtain ⟨U,hU,hx,h⟩ := f.isLocallyInjective_pt.comp_right continuous_subtype_val
    Subtype.val_injective x
  exact ⟨U,hU,hx,fun _ hx _ hy e => h hx hy (congrArg Subtype.val e)⟩

theorem discreteTopology_an (y : Y.pt ℂ) : DiscreteTopology (f.An y) := by
  rw [discreteTopology_iff_locallyInjective y,
    ← show f.pt ∘ (@Subtype.val _ _ : f.An y → _) = _ from funext (fun x => x.2)]
  exact f.isLocallyInjective_pt.comp_right continuous_subtype_val Subtype.val_injective

end

end Scheme.Hom
end AlgebraicGeometry

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.An.SmoothLift
section

/-!
# Smooth lifting over henselian local rings for scheme points
-/

section
noncomputable section

open CategoryTheory Filter Topology

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} {f : X ⟶ Y}

theorem SmoothAt.exists_affine_pair {x : X} (h : f.SmoothAt x) :
    ∃ (R S : Type u) (_ : CommRing R) (_ : CommRing S)
      (i : Sp R ⟶ Y) (_ : IsOpenImmersion i)
      (j : Sp S ⟶ X) (_ : IsOpenImmersion j)
      (g : R →+* S),
      x ∈ Set.range j ∧ Sp.map g ≫ i = j ≫ f ∧ g.Smooth := by
  obtain ⟨U,hU,hxU,_⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨W,hW,oW,hxW⟩ := mem_nhds_iff.mp h.eventually
  obtain ⟨V,hV,hxV,hVW⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ U ⊓ (⟨W,oW⟩ : X.Opens) from ⟨hxU,hxW⟩)
  have e := hU.SpecMap_appLE_fromSpec f hV (hVW.trans inf_le_left)
  refine ⟨Γ(Y,U), Γ(X,V), inferInstance, inferInstance, hU.fromSpec,inferInstance,
    hV.fromSpec,inferInstance,(f.appLE U V (hVW.trans inf_le_left)).hom,
    hV.range_fromSpec.ge hxV,e, (HasRingHomProperty.Spec_iff (P := @Smooth)).mp ?_⟩
  rw [smooth_iff_forall_smoothAt]
  intro z
  refine .of_comp ?_ (etaleAt hU.fromSpec _)
  rw [e]
  exact (smoothAt hV.fromSpec z).comp (hW (hVW (hV.range_fromSpec.le ⟨z,rfl⟩)).2)

end AlgebraicGeometry.Scheme.Hom

open IsLocalRing in
theorem RingHom.Smooth.exists_lift_henselian {R S A k : Type*}
    [CommRing R] [CommRing S] [CommRing A] [HenselianLocalRing A] [Field k]
    {f : R →+* S} (h : f.Smooth)
    {p : A →+* k} [IsLocalHom p] (hp : Function.Surjective p)
    {x : S →+* k} {y : R →+* A} (he : x.comp f = p.comp y) :
    ∃ z : S →+* A, p.comp z = x ∧ z.comp f = y := by
  let := f.toAlgebra
  let := y.toAlgebra
  have : Algebra.Smooth R S := h
  have hpres (a : A) : ResidueField.lift p (residue A a) = p a := rfl
  let e := RingEquiv.ofBijective (ResidueField.lift p)
    ⟨(ResidueField.lift p).injective, fun z => by
      obtain ⟨a,rfl⟩ := hp z; exact ⟨_,hpres a⟩⟩
  have hc (r : R) : e (algebraMap R (ResidueField A) r) = x (f r) :=
    DFunLike.congr_fun he.symm r
  obtain ⟨g,hg⟩ := OAI.NumberTheory.Transcendence.Hensel.smooth_lift (A := R)
    (.mk (e.symm.toRingHom.comp x) (fun r => e.symm_apply_eq.mpr (hc r).symm))
  exact ⟨g.toRingHom, RingHom.ext fun s =>
    (e.eq_symm_apply.mp (hg s)), g.comp_algebraMap⟩

namespace AlgebraicGeometry.Scheme.Hom

theorem SmoothAt.exists_lift_henselian
    {X Y : Scheme.{u}} {A k : Type u} [CommRing A] [HenselianLocalRing A] [Field k]
    {f : X ⟶ Y} {x : X.pt k} (h : f.SmoothAt x.support)
    {p : A →+* k} [IsLocalHom p] (hp : Function.Surjective p)
    {y : Y.pt A} (he : f.pt x = y.map p) :
    ∃ z : X.pt A, z.map p = x ∧ f.pt z = y := by
  obtain ⟨R,S,_,_,i,_,j,_,g,hx,e,hg⟩ := h.exists_affine_pair
  obtain ⟨x,rfl⟩ : ∃ x', j.pt x' = x := ⟨_, x.pt_lift j hx⟩
  rw [← pt.pt_comp, ← e, pt.pt_comp] at he
  have hy : y.support ∈ Set.range i := by
    rw [← y.support_map p, ← he, pt.support_pt]
    exact Set.mem_range_self _
  obtain ⟨y,rfl⟩ : ∃ y', i.pt y' = y := ⟨_, y.pt_lift i hy⟩
  rw [← pt.pt_map] at he
  obtain ⟨z,hz,hg⟩ := hg.exists_lift_henselian hp
    (x := x.toRingHom) (y := y.toRingHom) (by
      simpa [Sp.map_pt] using congrArg (·.toRingHom) (i.pt_injective he))
  refine ⟨j.pt (Sp.pt z), ?_, ?_⟩
  · rw [← pt.pt_map, Sp.pt_map, hz, Sp.pt_toRingHom]
  · rw [← pt.pt_comp, ← e, pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt, hg, Sp.pt_toRingHom]

end AlgebraicGeometry.Scheme.Hom

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.An.Etale
section

/-!
# Étale maps are analytic-local isomorphisms

First we lift a solution over holomorphic germs by henselianity, then spread by
finite presentation to get an actual local section. Local injectivity via diagonal.
-/

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence.Analytic CategoryTheory

namespace AlgebraicGeometry

namespace Sp

variable {R S : Type} [CommRing R] [CommRing S]
  {T : Type} [TopologicalSpace T] [Plots T] {t : T}

private def holGermHom {u : T → R →+* ℂ} (hu : HolAt (fun z => (u z : R → ℂ)) t) :
    R →+* HolOs t where
  toFun a := holGerm t fun z => u z a
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp only [map_add]; exact holGerm_add (hu.apply a) (hu.apply b)
  map_mul' a b := by simp only [map_mul]; exact holGerm_mul (hu.apply a) (hu.apply b)

private theorem factor {u : T → R →+* ℂ} (hu : HolAt (fun z => (u z : R → ℂ)) t)
    (f : R →+* S) (hf : Function.Surjective f) (hfg : (RingHom.ker f).FG)
    (v : S →+* HolOs t) (he : holGermHom hu = v.comp f) :
    ∃ w : T → S →+* ℂ, HolAt (fun z => (w z : S → ℂ)) t ∧
      w t = HolRing.value.toRingHom.comp v ∧
      ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
  obtain ⟨s,hs⟩ := hfg
  have hz : ∀ᶠ z in 𝓝 t, ∀ r ∈ s, u z r = 0 := by
    refine (eventually_all_finset _).mpr fun r hr => ?_
    have hr0 : f r = 0 := RingHom.mem_ker.mp (hs.le <| Submodule.subset_span hr)
    apply (holGerm_eq_iff (hu.apply r) regAt_const).mp
    change holGermHom hu r = _
    rw [he, RingHom.comp_apply, hr0, holGerm_const, map_zero, map_zero]
  classical
  let w := fun z => if h : RingHom.ker f ≤ RingHom.ker (u z) then
      f.liftOfSurjective hf ⟨u z,h⟩ else HolRing.value.toRingHom.comp v
  have hw : ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
    filter_upwards [hz] with z hz'
    have h : RingHom.ker f ≤ RingHom.ker (u z) := by rw [← hs]; exact Ideal.span_le.mpr hz'
    simp only [w, dite_eq_left h, RingHom.liftOfSurjective_comp]
  refine ⟨w, ?_, ?_, hw⟩
  · unfold HolAt; rw [regAt_pi']
    filter_upwards [eventually_eventually_nhds.mpr hw, hu.eventually] with z h hz b
    obtain ⟨r,rfl⟩ := hf b
    exact (hz.apply r).congr (h.mono fun _ e => DFunLike.congr_fun e.symm r)
  · apply (RingHom.cancel_right hf).mp
    rw [hw.self_of_nhds, RingHom.comp_assoc, ← he]
    exact RingHom.ext fun r => (value_holGerm (hu.apply r)).symm

open MvPolynomial in
private theorem exists_lift {u : T → R →+* ℂ} (hu : HolAt (fun z => (u z : R → ℂ)) t)
    {f : R →+* S} (hf : f.Smooth) {x : S →+* ℂ} (hx : x.comp f = u t) :
    ∃ w : T → S →+* ℂ, HolAt (fun z => (w z : S → ℂ)) t ∧
      w t = x ∧ ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
  have := HolRing.henselianLocalRing (HolOs t)
  have surj : Function.Surjective (HolRing.value (A := HolOs t)).toRingHom :=
    fun c => ⟨algebraMap ℂ _ c, HolRing.value.commutes c⟩
  have : IsLocalHom (HolRing.value (A := HolOs t)).toRingHom :=
    ⟨fun _ hx => HolRing.isUnit_iff.mpr hx.ne_zero⟩
  obtain ⟨v,rfl,hv⟩ := hf.exists_lift_henselian surj (y := holGermHom hu)
    (hx.trans (RingHom.ext fun r => (value_holGerm (hu.apply r)).symm))
  let := f.toAlgebra
  have : Algebra.Smooth R S := hf
  obtain ⟨n,P,hP,hfg⟩ := Algebra.FinitePresentation.out (R := R) (A := S)
  let y := fun z => eval₂Hom (u z) (fun i => (v (P (X i))).rep z)
  have hy : HolAt (fun z => (y z : _ → ℂ)) t := Sp.regAt_pt_iff.mp
    (regAt_pt_mvEval₂Hom hu (RegAt.pi fun _ => HolOs.holAt_rep _))
  have yc (z) : (y z).comp C = u z := eval₂Hom_comp_C ..
  have Pc : P.toRingHom.comp C = f := P.comp_algebraMap
  have he : holGermHom hy = v.comp P.toRingHom := by
    refine ringHom_ext' ?_ fun i => ?_
    · rw [RingHom.comp_assoc, Pc, hv]
      exact RingHom.ext fun r => holGerm_congr (.of_forall fun z => DFunLike.congr_fun (yc z) r)
    · change holGerm t (fun z => y z (X i)) = v (P (X i))
      simp [y]
  obtain ⟨w,hw,hw0,e⟩ := factor hy P.toRingHom hP hfg v he
  exact ⟨w,hw,hw0, e.mono fun z h => by rw [← Pc, ← RingHom.comp_assoc, h, yc]⟩

private theorem lift_pt {f : R →+* S} (hf : f.Smooth)
    {u : T → (Sp R).pt ℂ} (hu : HolAt u t)
    {x : (Sp S).pt ℂ} (hx : (Sp.map f).pt x = u t) :
    ∃ w, HolAt w t ∧ w t = x ∧ (Sp.map f).pt ∘ w =ᶠ[𝓝 t] u := by
  have h : x.toRingHom.comp f = (u t).toRingHom := by rw [← hx, Sp.map_pt, Sp.toRingHom_pt]
  obtain ⟨w,hw,hw0,e⟩ := exists_lift (Sp.regAt_point_iff.mp hu) hf h
  refine ⟨fun z => Sp.pt (w z), Sp.regAt_pt_iff.mpr hw,
    by simp only [hw0,Sp.pt_toRingHom], e.mono fun z he => ?_⟩
  rw [Function.comp_apply, Sp.map_pt, Sp.toRingHom_pt, he, Sp.pt_toRingHom]

end Sp

namespace Scheme.Hom

variable {X Y : Scheme.{0}} {f : X ⟶ Y}

section
variable {x : X.pt ℂ}

theorem holIsoAt_pt_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] (x : X.pt ℂ) :
    HolIsoAt f.pt x :=
  letI := Nonempty.intro x
  f.ptOpenChart.holIsoAt (by simp)

theorem SmoothAt.exists_ptSection (h : f.SmoothAt x.support) :
    ∃ g : Y.pt ℂ → X.pt ℂ, HolAt g (f.pt x) ∧ g (f.pt x) = x ∧
      f.pt ∘ g =ᶠ[𝓝 (f.pt x)] id := by
  obtain ⟨R,S,_,_,i,_,j,_,p,hx,e,hp⟩ := h.exists_affine_pair
  obtain ⟨x,rfl⟩ : ∃ x', j.pt x' = x := ⟨_, x.pt_lift j hx⟩
  rw [← pt.pt_comp, ← e, pt.pt_comp]
  obtain ⟨u,hu,l,r⟩ := (i.holIsoAt_pt_of_isOpenImmersion ((Sp.map p).pt x)).exists_inverse
  obtain ⟨w,hw,hw0,hew⟩ := Sp.lift_pt hp hu l.self_of_nhds.symm
  refine ⟨j.pt ∘ w, (j.regAt_pt _).comp hw, congrArg j.pt hw0, ?_⟩
  refine EventuallyEq.trans ?_ r
  filter_upwards [hew] with z he
  rw [Function.comp_apply, Function.comp_apply, ← pt.pt_comp, ← e, pt.pt_comp,
    Function.comp_apply, ← he]
  rfl

theorem SmoothAt.map_nhds_pt (h : f.SmoothAt x.support) :
    map f.pt (𝓝 x) = 𝓝 (f.pt x) := by
  obtain ⟨g,hg,l,r⟩ := h.exists_ptSection
  refine le_antisymm f.continuous_pt.continuousAt ?_
  have h' : Tendsto g (𝓝 (f.pt x)) (𝓝 x) := hg.continuousAt.tendsto.trans_eq (congrArg (fun p => 𝓝 p) l)
  simpa only [map_map, map_congr r, map_id] using map_mono (m := f.pt) h'

theorem isOpenMap_pt (f : X ⟶ Y) [Smooth f] :
    IsOpenMap (f.pt : X.pt ℂ → _) :=
  IsOpenMap.of_nhds_le fun _ => (f.smoothAt _).map_nhds_pt.ge

theorem holIsoAt_pt (f : X ⟶ Y) [Etale f] (x : X.pt ℂ) :
    HolIsoAt f.pt x := by
  obtain ⟨g,hg,l,r⟩ := (f.smoothAt x.support).exists_ptSection
  refine ⟨f.regAt_pt _,g,hg,?_,r⟩
  obtain ⟨U,hU,hx,hi⟩ := f.isLocallyInjective_pt x
  have hc := f.continuous_pt.continuousAt (x := x)
  have ht : Tendsto (g ∘ f.pt) (𝓝 x) (𝓝 x) :=
    (hg.continuousAt.comp hc).tendsto.trans_eq (congrArg nhds l)
  filter_upwards [hc.tendsto.eventually r, hU.eventually_mem hx,
    ht.eventually (hU.eventually_mem hx)] with z e hz hz'
  exact hi hz' hz e

theorem EtaleAt.holIsoAt_pt (h : f.EtaleAt x.support) : HolIsoAt f.pt x := by
  obtain ⟨U,hx,he⟩ := h.nhds
  obtain ⟨x,rfl⟩ : ∃ z, U.ι.pt z = x :=
    ⟨_, x.pt_lift U.ι (by rwa [U.range_ι])⟩
  exact (U.ι.holIsoAt_pt_of_isOpenImmersion x).comp_iff.mp
    (((U.ι ≫ f).holIsoAt_pt x).congr (.of_forall fun _ => pt.pt_comp ..))

theorem isLocalHomeomorph_pt (f : X ⟶ Y) [Etale f] :
    IsLocalHomeomorph (f.pt : X.pt ℂ → _) :=
  HolIsoAt.isLocalHomeomorph f.holIsoAt_pt

end

variable {S : Scheme.{0}} {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}
  {x : π.An s}

private theorem anSectionAux {g : Y.pt ℂ → X.pt ℂ}
    (w : f ≫ π' = π)
    (hg : HolAt g (f.pt x.1)) (l : g (f.pt x.1) = x.1)
    (r : f.pt ∘ g =ᶠ[𝓝 (f.pt x.1)] id) :
    ∃ h, HolAt h (f.an w x) ∧ h (f.an w x) = x ∧
      f.an w ∘ h =ᶠ[𝓝 (f.an w x)] id ∧
      ∀ᶠ y in 𝓝 (f.an w x), (h y).1 = g y.1 := by
  classical
  let h := fun y : π'.An s => if hy : π.pt (g y.1) = s then (⟨_,hy⟩ : π.An s) else x
  have er : ∀ᶠ y in 𝓝 (f.an w x), f.pt (g y.1) = y.1 :=
    (continuous_subtype_val.continuousAt (x := f.an w x)).tendsto.eventually r
  have eh : ∀ᶠ y in 𝓝 (f.an w x), (h y).1 = g y.1 := by
    filter_upwards [er] with y he
    have hy : π.pt (g y.1) = s := by rw [← w, pt.pt_comp, he]; exact y.2
    simp [h,hy]
  refine ⟨h,regAt_subtype.mpr ((hg.comp (f := Subtype.val) (x := f.an w x) regAt_subtype_val).congr
      (eh.mono fun _ e => e.symm)),
    Subtype.ext (eh.self_of_nhds.trans l), ?_,eh⟩
  filter_upwards [er,eh] with y er e
  exact Subtype.ext ((congrArg f.pt e).trans er)

theorem SmoothAt.exists_anSection (h : f.SmoothAt x.1.support)
    (w : f ≫ π' = π) :
    ∃ g, HolAt g (f.an w x) ∧ g (f.an w x) = x ∧
      f.an w ∘ g =ᶠ[𝓝 (f.an w x)] id :=
  let ⟨_,hg,l,r⟩ := h.exists_ptSection
  let ⟨_,a,b,c,_⟩ := anSectionAux (x := x) w hg l r
  ⟨_,a,b,c⟩

theorem SmoothAt.map_nhds_an (h : f.SmoothAt x.1.support)
    (w : f ≫ π' = π) :
    map (f.an w) (𝓝 x) = 𝓝 (f.an w x) := by
  obtain ⟨g,hg,l,r⟩ := h.exists_anSection w
  refine le_antisymm (f.continuous_an w).continuousAt ?_
  have h' : Tendsto g (𝓝 (f.an w x)) (𝓝 x) :=
    hg.continuousAt.tendsto.trans_eq (congrArg (fun p => 𝓝 p) l)
  simpa only [map_map, map_congr r, map_id] using map_mono (m := f.an w) h'

variable (f) in
theorem isOpenMap_an [Smooth f] (w : f ≫ π' = π) :
    IsOpenMap (f.an (s := s) w) :=
  IsOpenMap.of_nhds_le fun _ => ((f.smoothAt _).map_nhds_an w).ge

theorem EtaleAt.holIsoAt_an (h : f.EtaleAt x.1.support)
    (w : f ≫ π' = π) : HolIsoAt (f.an w) x := by
  obtain ⟨g,hg,l,r⟩ := h.holIsoAt_pt.exists_inverse
  obtain ⟨a,ha,_,r',e⟩ := anSectionAux (x := x) w hg l.self_of_nhds r
  refine ⟨f.regAt_an w _,a,ha,?_,r'⟩
  filter_upwards [(f.continuous_an w).continuousAt.tendsto.eventually e,
    continuous_subtype_val.continuousAt.tendsto.eventually l] with _ he hl
  exact Subtype.ext (he.trans hl)

variable (f)

theorem holIsoAt_an [Etale f] (w : f ≫ π' = π) (x : π.An s) :
    HolIsoAt (f.an w) x :=
  (f.etaleAt _).holIsoAt_an w

theorem isLocalHomeomorph_an [Etale f] (w : f ≫ π' = π) :
    IsLocalHomeomorph (f.an (s := s) w) :=
  HolIsoAt.isLocalHomeomorph (f.holIsoAt_an w)

end Scheme.Hom

end AlgebraicGeometry

end
end

-- OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
section

/-!
# Analytic finite covers

Using local holomorphic inverse for étale maps (`Geo.An.Etale`),
we show complex points of any finite cover give a covering space of
the punctured line, with projection holomorphic local isomorphism.
-/

section
noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.Sol
open AlgebraicGeometry

theorem holIsoAt_restrict {R : Type} [CommRing R] (A : Type) [CommRing A] [Algebra R A]
    {B : Type} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.Etale A B] {ι : R →+* ℂ} (p : Sol ι B) :
    HolIsoAt (restrict A) p := by
  have : Etale (Sp.map (algebraMap A B)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have w : CategoryTheory.CategoryStruct.comp (Sp.map (algebraMap A B))
      (Sp.map (algebraMap R A)) = Sp.map (algebraMap R B) := by
    rw [IsScalarTower.algebraMap_eq R A B, Sp.map_comp]
  have hb : HolIsoAt (ptHomeo ι B) p :=
    .ofHomeomorph _ (regAt_ptHomeo _) (regAt_ptHomeo_symm _)
  have ha : HolIsoAt (ptHomeo ι A) (restrict A p) :=
    .ofHomeomorph _ (regAt_ptHomeo _) (regAt_ptHomeo_symm _)
  rw [← ha.postcomp_iff (continuous_restrict A).continuousAt]
  refine (((Sp.map _).holIsoAt_an w _).comp hb).congr (.of_forall fun q => ?_)
  apply Subtype.ext
  exact (pt_comp q (IsScalarTower.toAlgHom R A B)).symm

theorem isCoveringMap_restrict {R : Type} [CommRing R]
    (A : Type) [CommRing A] [Algebra R A]
    {B : Type} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.Etale A B] [Module.Finite A B] {ι : R →+* ℂ} :
    IsCoveringMap (restrict A (ι := ι) (B := B)) :=
  fun x => (isProperMap_restrict A).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => finite_restrictFiber B y)
    (HolIsoAt.isLocalHomeomorph (holIsoAt_restrict A)).isLocalHomeomorphOn x (Set.mem_univ x)

end OAI.NumberTheory.Transcendence.Sol

namespace OAI.NumberTheory.Transcendence.Curves
variable {k : Type} [Field k]

namespace Line
variable (L : Line k) (ι : k →+* ℂ)

lemma eval_isUnit_coe (z : U (L.poles ι)) : IsUnit (L.d.eval₂ ι z.val) :=
  isUnit_iff_ne_zero.mpr (mt (L.mem_poles ..).mpr z.property)

set_option maxHeartbeats 1000000 in
lemma regAt_eval_coe {r : Reg} (z : U (L.poles ι)) :
    RegAt r (fun w => L.eval ι w.val (L.eval_isUnit_coe ι w)) z := by
  rw [← Sol.regAt_restrict_iff (Submonoid.powers L.d)]
  refine ((Sol.regAt_polynomialEquiv_symm ι _).comp regAt_subtype_val).congr ?_
  exact .of_forall fun w => Sol.ext fun f => by
    rw [Function.comp_apply, Sol.polynomialEquiv_symm_apply, Function.comp_apply,
      Sol.restrict_apply, L.sol_poly, L.eval_t]

def solEquiv : Sol ι L.R ≃ₜ U (L.poles ι) where
  toFun p := ⟨p L.t, mt (L.mem_poles ..).mp (L.eval_isUnit p).ne_zero⟩
  invFun w := L.eval ι w.val (L.eval_isUnit_coe ι w)
  left_inv _ := L.sol_ext (L.eval_t ..)
  right_inv _ := Subtype.ext (L.eval_t ..)
  continuous_toFun := (Sol.continuous_apply _).subtype_mk _
  continuous_invFun := continuous_iff_continuousAt.mpr fun z =>
    (L.regAt_eval_coe (r := .hol) ι z).continuousAt

@[simp] lemma coe_solEquiv (p : Sol ι L.R) : (L.solEquiv ι p : ℂ) = p L.t := rfl

lemma solEquiv_symm_apply (z : U (L.poles ι)) :
    (L.solEquiv ι).symm z = L.eval ι z.val (L.eval_isUnit_coe ι z) := rfl

lemma regAt_solEquiv {r : Reg} (p : Sol ι L.R) : RegAt r (L.solEquiv ι) p :=
  regAt_subtype.mpr (Sol.regAt_apply _ _)

lemma regAt_solEquiv_symm {r : Reg} (z : U (L.poles ι)) :
    RegAt r (L.solEquiv ι).symm z :=
  L.regAt_eval_coe _ _

lemma holIsoAt_solEquiv (p : Sol ι L.R) : HolIsoAt (L.solEquiv ι) p :=
  .ofHomeomorph _ (L.regAt_solEquiv ..) (L.regAt_solEquiv_symm ..)

end Line

namespace Cover
variable {L : Line k} (A : Cover L) (ι : k →+* ℂ)

lemma holIsoAt_proj (p : A.Pt ι) : HolIsoAt (A.proj ι) p :=
  (L.holIsoAt_solEquiv ι _).comp (Sol.holIsoAt_restrict L.R p)

lemma holIsoAt_z (p : A.Pt ι) : HolIsoAt A.z p :=
  (HolIsoAt.subtype_val ((isOpen_U _).mem_nhds (A.proj ι p).property)).comp (A.holIsoAt_proj ι p)

lemma isProperMap_proj : IsProperMap (A.proj ι) :=
  (L.solEquiv ι).isProperMap.comp (Sol.isProperMap_restrict L.R)

theorem isCoveringMap : IsCoveringMap (A.proj ι) :=
  (Sol.isCoveringMap_restrict L.R).homeomorph_comp (L.solEquiv ι)

lemma isLocalHomeomorph_z : IsLocalHomeomorph (A.z (ι := ι)) :=
  HolIsoAt.isLocalHomeomorph (A.holIsoAt_z ι)

def chart (x : A.Pt ι) : Chart (A.Pt ι) ℂ :=
  (A.holIsoAt_z ι x).exists_chart.choose

lemma mem_chart_source (x : A.Pt ι) : x ∈ (A.chart ι x).source :=
  (A.holIsoAt_z ι x).exists_chart.choose_spec.1

lemma coe_chart (x : A.Pt ι) : ⇑(A.chart ι x) = A.z :=
  (A.holIsoAt_z ι x).exists_chart.choose_spec.2

lemma chart_apply (x y : A.Pt ι) : A.chart ι x y = A.z y :=
  congrFun (A.coe_chart ι x) y

lemma z_chart_symm (x : A.Pt ι) {w : ℂ} (hw : w ∈ (A.chart ι x).target) :
    A.z ((A.chart ι x).symm w) = w :=
  (A.chart_apply ..).symm.trans ((A.chart ι x).right_inv hw)

lemma z_mem_chart_target (x : A.Pt ι) : A.z x ∈ (A.chart ι x).target := by
  rw [← A.chart_apply ι x x]
  exact (A.chart ι x).map_source (A.mem_chart_source ι x)

lemma chart_symm_z (x : A.Pt ι) : (A.chart ι x).symm (A.z x) = x := by
  rw [← A.chart_apply ι x x]
  exact (A.chart ι x).left_inv (A.mem_chart_source ι x)

variable {ι}

lemma regAt_z_iff {X : Type*} [TopologicalSpace X] [Plots X]
    {s : X → A.Pt ι} {x : X} (hs : ContinuousAt s x) {r : Reg} :
    RegAt r (A.z ∘ s) x ↔ RegAt r s x :=
  (A.holIsoAt_z ι _).holImmersionAt.regAt_comp_iff hs

lemma analyticAt_eval {s : ℂ → A.Pt ι} {x : ℂ} (hs : ContinuousAt s x)
    (hz : AnalyticAt ℂ (A.z ∘ s) x) (a : A) :
    AnalyticAt ℂ (fun w => s w a) x :=
  ((Sol.regAt_apply _ a).comp ((A.regAt_z_iff hs).mp (holAt_iff.mpr hz))).analyticAt

end Cover
end OAI.NumberTheory.Transcendence.Curves

end
end
end
