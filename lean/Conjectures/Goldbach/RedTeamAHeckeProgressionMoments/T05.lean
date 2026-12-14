import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Topology.Separation.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.AlgebraicClosure
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T01

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.WeilDivisor.Basic
section
section
namespace TauCeti
namespace AlgebraicGeometry
abbrev WeilDivisor (X : Type*) : Type _ :=
  X →₀ ℤ
namespace WeilDivisor
variable {X Y Z : Type*}
noncomputable section
def coeff (D : WeilDivisor X) (x : X) : ℤ :=
  D x
@[simp]
lemma coeff_zero (x : X) : coeff (0 : WeilDivisor X) x = 0 :=
  rfl
@[simp]
lemma coeff_add (D E : WeilDivisor X) (x : X) :
    coeff (D + E) x = coeff D x + coeff E x :=
  rfl
@[simp]
lemma coeff_neg (D : WeilDivisor X) (x : X) : coeff (-D) x = -coeff D x :=
  rfl
@[simp]
lemma coeff_sub (D E : WeilDivisor X) (x : X) :
    coeff (D - E) x = coeff D x - coeff E x :=
  rfl
@[simp]
lemma coeff_nsmul (n : ℕ) (D : WeilDivisor X) (x : X) :
    coeff (n • D) x = n * coeff D x := by
  simp [coeff]
@[simp]
lemma coeff_zsmul (n : ℤ) (D : WeilDivisor X) (x : X) :
    coeff (n • D) x = n * coeff D x :=
  rfl
lemma ext {D E : WeilDivisor X} (h : ∀ x, coeff D x = coeff E x) : D = E :=
  Finsupp.ext h
lemma mem_support_iff {D : WeilDivisor X} {x : X} : x ∈ D.support ↔ coeff D x ≠ 0 :=
  Finsupp.mem_support_iff
open scoped Topology in
lemma eventually_eq_zero_nhdsNE [TopologicalSpace X] [T1Space X] (D : WeilDivisor X) (x : X) :
    ∀ᶠ y in 𝓝[≠] x, D y = 0 :=
  (D.support.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite x)).mono
    fun _ hy ↦ Finsupp.notMem_support_iff.1 hy
noncomputable def ofPoint (x : X) : WeilDivisor X :=
  Finsupp.single x 1
@[simp]
lemma coeff_ofPoint_self (x : X) : coeff (ofPoint x) x = 1 :=
  Finsupp.single_eq_same
@[simp]
lemma coeff_ofPoint_of_ne {x y : X} (h : y ≠ x) : coeff (ofPoint x) y = 0 :=
  Finsupp.single_eq_of_ne h
@[simp]
lemma support_ofPoint (x : X) : (ofPoint x).support = {x} :=
  Finsupp.support_single x one_ne_zero
lemma ofPoint_injective : Function.Injective (ofPoint : X → WeilDivisor X) :=
  Finsupp.single_left_injective one_ne_zero
@[simp]
lemma ofPoint_inj {x y : X} : ofPoint x = ofPoint y ↔ x = y :=
  ofPoint_injective.eq_iff
lemma single_eq_zsmul_ofPoint (a : X) (b : ℤ) :
    (Finsupp.single a b : WeilDivisor X) = b • ofPoint a :=
  (Finsupp.smul_single_one a b).symm
@[simp]
lemma coeff_sum_ofPoint [DecidableEq X] (s : Finset X) (x : X) :
    coeff (∑ y ∈ s, ofPoint y) x = if x ∈ s then 1 else 0 := by
  simp [coeff, ofPoint, Finsupp.finsetSum_apply, Finsupp.single_apply]
def IsEffective (D : WeilDivisor X) : Prop :=
  ∀ x, 0 ≤ coeff D x
lemma isEffective_iff (D : WeilDivisor X) : IsEffective D ↔ ∀ x, 0 ≤ coeff D x :=
  Iff.rfl
@[simp]
lemma isEffective_zero : IsEffective (0 : WeilDivisor X) := by
  intro _
  simp
lemma IsEffective.add {D E : WeilDivisor X} (hD : IsEffective D) (hE : IsEffective E) :
    IsEffective (D + E) := by
  intro x
  simpa [IsEffective] using add_nonneg (hD x) (hE x)
lemma IsEffective.nsmul {D : WeilDivisor X} (hD : IsEffective D) (n : ℕ) :
    IsEffective (n • D) := by
  intro x
  simpa [IsEffective, coeff] using nsmul_nonneg (hD x) n
lemma IsEffective.zero_le {D : WeilDivisor X} (hD : IsEffective D) : 0 ≤ D :=
  Finsupp.le_def.mpr fun x ↦ by simpa [coeff] using hD x
lemma IsEffective.zsmul_le_zsmul {D : WeilDivisor X} (hD : IsEffective D) {m n : ℤ} (h : m ≤ n) :
    m • D ≤ n • D :=
  Finsupp.le_def.mpr fun x ↦ by simpa [coeff] using mul_le_mul_of_nonneg_right h (hD x)
lemma IsEffective.exists_pos_coeff_of_ne_zero {D : WeilDivisor X} (hD : IsEffective D)
    (hD0 : D ≠ 0) : ∃ x, 0 < coeff D x := by
  classical
  by_contra h
  push Not at h
  apply hD0
  ext x
  exact le_antisymm (h x) (hD x)
@[simp]
lemma isEffective_ofPoint (x : X) : IsEffective (ofPoint x) := by
  intro y
  by_cases h : y = x
  · subst h
    norm_num [coeff_ofPoint_self]
  · rw [coeff_ofPoint_of_ne h]
def effectiveSubmonoid (X : Type*) : AddSubmonoid (WeilDivisor X) :=
  { carrier := {D | IsEffective D}, add_mem' := by
      intro D E hD hE
      exact IsEffective.add hD hE
    zero_mem' := isEffective_zero
  }
@[simp]
lemma mem_effectiveSubmonoid (D : WeilDivisor X) :
    D ∈ effectiveSubmonoid X ↔ IsEffective D :=
  Iff.rfl
noncomputable def pushforward (f : X → Y) : WeilDivisor X →+ WeilDivisor Y :=
  (Finsupp.lmapDomain ℤ ℤ f).toAddMonoidHom
lemma pushforward_apply (f : X → Y) (D : WeilDivisor X) :
    pushforward f D = D.mapDomain f :=
  rfl
lemma coeff_pushforward [DecidableEq Y] (f : X → Y) (D : WeilDivisor X) (y : Y) :
    coeff (pushforward f D) y = ∑ x ∈ D.support with f x = y, coeff D x := by
  rcases em (y ∈ Set.range f) with ⟨x, rfl⟩ | hy
  · simp [coeff, pushforward_apply, Finsupp.mapDomain_apply_eq_sum]
  · rw [coeff, pushforward_apply, Finsupp.mapDomain_of_notMem_range]
    · refine (Finset.sum_eq_zero fun x hx => ?_).symm
      rw [Finset.mem_filter] at hx
      exact (hy ⟨x, hx.2⟩).elim
    · exact hy
lemma pushforward_zero (f : X → Y) : pushforward f (0 : WeilDivisor X) = 0 :=
  map_zero (pushforward f)
@[simp]
lemma pushforward_add (f : X → Y) (D E : WeilDivisor X) :
    pushforward f (D + E) = pushforward f D + pushforward f E :=
  map_add (pushforward f) D E
@[simp]
lemma pushforward_ofPoint (f : X → Y) (x : X) :
    pushforward f (ofPoint x) = ofPoint (f x) := by
  simp [pushforward, ofPoint, Finsupp.mapDomain_single]
@[simp]
lemma domCongr_ofPoint (e : X ≃ Y) (x : X) :
    Finsupp.domCongr e (ofPoint x) = ofPoint (e x) := by
  simp [ofPoint]
@[simp]
lemma pushforward_id : pushforward (fun x : X => x) = AddMonoidHom.id (WeilDivisor X) := by
  ext D x
  simp [pushforward]
lemma pushforward_comp (g : Y → Z) (f : X → Y) :
    pushforward (g ∘ f) = (pushforward g).comp (pushforward f) := by
  ext D z
  simp [pushforward, Function.comp_def]
lemma IsEffective.pushforward {D : WeilDivisor X} (hD : IsEffective D) (f : X → Y) :
    IsEffective (pushforward f D) := by
  classical
  intro y
  rw [coeff_pushforward]
  exact Finset.sum_nonneg fun x _ => hD x
lemma pushforward_mem_effectiveSubmonoid {D : WeilDivisor X} (hD : D ∈ effectiveSubmonoid X)
    (f : X → Y) : pushforward f D ∈ effectiveSubmonoid Y :=
  hD.pushforward f
noncomputable def pullback {f : X → Y} (hf : Function.Injective f) :
    WeilDivisor Y →+ WeilDivisor X :=
  Finsupp.comapDomain.addMonoidHom hf
@[simp]
lemma coeff_pullback {f : X → Y} (hf : Function.Injective f) (D : WeilDivisor Y) (x : X) :
    coeff (pullback hf D) x = coeff D (f x) :=
  Finsupp.comapDomain_apply f D hf.injOn x
@[simp]
lemma pullback_pushforward {f : X → Y} (hf : Function.Injective f) (D : WeilDivisor X) :
    pullback hf (pushforward f D) = D :=
  ext fun x => by
    rw [coeff_pullback, coeff, coeff, pushforward_apply, Finsupp.mapDomain_apply_of_injective hf]
@[simp]
lemma pullback_ofPoint {f : X → Y} (hf : Function.Injective f) (x : X) :
    pullback hf (ofPoint (f x)) = ofPoint x := by
  rw [← pushforward_ofPoint f x, pullback_pushforward]
lemma pullback_ofPoint_of_notMem_range {f : X → Y} (hf : Function.Injective f) {y : Y}
    (hy : y ∉ Set.range f) : pullback hf (ofPoint y) = 0 :=
  ext fun x => by
    rw [coeff_pullback, coeff_ofPoint_of_ne fun h : f x = y => hy ⟨x, h⟩, coeff_zero]
lemma mem_closure_ofPoint_image_of_support_subset {S : Set X} {D : WeilDivisor X}
    (hD : ↑D.support ⊆ S) : D ∈ AddSubgroup.closure (ofPoint '' S) := by
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  have : D ∈ Finsupp.supported ℤ ℤ S := hD
  rwa [Finsupp.supported_eq_span_single] at this
noncomputable def degree : WeilDivisor X →+ ℤ :=
  Finsupp.degree
lemma degree_apply (D : WeilDivisor X) : degree D = ∑ x ∈ D.support, D x :=
  rfl
@[simp]
lemma degree_zero : degree (0 : WeilDivisor X) = 0 :=
  map_zero degree
@[simp]
lemma degree_add (D E : WeilDivisor X) : degree (D + E) = degree D + degree E :=
  map_add degree D E
@[simp]
lemma degree_neg (D : WeilDivisor X) : degree (-D) = -degree D :=
  map_neg degree D
@[simp]
lemma degree_sub (D E : WeilDivisor X) : degree (D - E) = degree D - degree E :=
  map_sub degree D E
@[simp]
lemma degree_ofPoint (x : X) : degree (ofPoint x) = 1 := by
  simp [degree, ofPoint, Finsupp.degree_single]
@[simp]
lemma degree_pushforward (f : X → Y) (D : WeilDivisor X) :
    degree (pushforward f D) = degree D := by
  simp [degree, pushforward, Finsupp.degree_mapDomain]
lemma degree_surjective [Nonempty X] : Function.Surjective (degree : WeilDivisor X →+ ℤ) := by
  intro n
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨n • ofPoint x, by simp [map_zsmul, degree_ofPoint]⟩
lemma degree_range_eq_top [Nonempty X] : (degree : WeilDivisor X →+ ℤ).range = ⊤ :=
  AddMonoidHom.range_eq_top.mpr degree_surjective
noncomputable def weightedDegree (w : X → ℤ) : WeilDivisor X →+ ℤ :=
  (Finsupp.linearCombination ℤ w).toAddMonoidHom
lemma weightedDegree_apply (w : X → ℤ) (D : WeilDivisor X) :
    weightedDegree w D = D.sum fun x n => n * w x := by
  simp [weightedDegree, Finsupp.linearCombination_apply]
@[simp]
lemma weightedDegree_zero (w : X → ℤ) : weightedDegree w (0 : WeilDivisor X) = 0 :=
  map_zero (weightedDegree w)
@[simp]
lemma weightedDegree_add (w : X → ℤ) (D E : WeilDivisor X) :
    weightedDegree w (D + E) = weightedDegree w D + weightedDegree w E :=
  map_add (weightedDegree w) D E
@[simp]
lemma weightedDegree_neg (w : X → ℤ) (D : WeilDivisor X) :
    weightedDegree w (-D) = -weightedDegree w D :=
  map_neg (weightedDegree w) D
@[simp]
lemma weightedDegree_sub (w : X → ℤ) (D E : WeilDivisor X) :
    weightedDegree w (D - E) = weightedDegree w D - weightedDegree w E :=
  map_sub (weightedDegree w) D E
@[simp]
lemma weightedDegree_ofPoint (w : X → ℤ) (x : X) :
    weightedDegree w (ofPoint x) = w x := by
  simp [weightedDegree, ofPoint, Finsupp.linearCombination_single]
lemma weightedDegree_pushforward (wY : Y → ℤ) (f : X → Y) (D : WeilDivisor X) :
    weightedDegree wY (pushforward f D) = weightedDegree (wY ∘ f) D := by
  simp [weightedDegree, pushforward, Finsupp.linearCombination_mapDomain]
lemma weightedDegree_range (w : X → ℤ) :
    (weightedDegree w : WeilDivisor X →+ ℤ).range = AddSubgroup.closure (Set.range w) := by
  change (Finsupp.linearCombination ℤ w).range.toAddSubgroup =
    AddSubgroup.closure (Set.range w)
  rw [Finsupp.range_linearCombination, Submodule.span_int_eq_addSubgroupClosure]
lemma IsEffective.weightedDegree_nonneg {w : X → ℤ} (hw : ∀ x, 0 ≤ w x)
    {D : WeilDivisor X} (hD : IsEffective D) : 0 ≤ weightedDegree w D := by
  rw [weightedDegree_apply]
  exact Finsupp.sum_nonneg fun x _ => mul_nonneg (hD x) (hw x)
lemma IsEffective.weightedDegree_eq_zero_iff_of_pos_on_support {w : X → ℤ}
    {D : WeilDivisor X} (hD : IsEffective D) (hw : ∀ x ∈ D.support, 0 < w x) :
    weightedDegree w D = 0 ↔ D = 0 := by
  constructor
  · intro hdeg
    by_contra hD0
    obtain ⟨x, hxpos⟩ := hD.exists_pos_coeff_of_ne_zero hD0
    have hxs : x ∈ D.support := Finsupp.mem_support_iff.mpr (ne_of_gt hxpos)
    have hsum_pos : 0 < D.sum fun y n => n * w y := by
      exact Finsupp.sum_pos'
        (fun y hy => mul_nonneg ((isEffective_iff D).mp hD y) (le_of_lt (hw y hy)))
        ⟨x, hxs, mul_pos hxpos (hw x hxs)⟩
    rw [← weightedDegree_apply] at hsum_pos
    exact (ne_of_gt hsum_pos) hdeg
  · intro h
    simp [h]
lemma IsEffective.eq_zero_of_weightedDegree_eq_zero_of_pos_on_support {w : X → ℤ}
    {D : WeilDivisor X} (hD : IsEffective D) (hw : ∀ x ∈ D.support, 0 < w x)
    (hdeg : weightedDegree w D = 0) : D = 0 :=
  (hD.weightedDegree_eq_zero_iff_of_pos_on_support hw).mp hdeg
lemma IsEffective.weightedDegree_eq_zero_iff_of_pos {w : X → ℤ} (hw : ∀ x, 0 < w x)
    {D : WeilDivisor X} (hD : IsEffective D) :
    weightedDegree w D = 0 ↔ D = 0 :=
  hD.weightedDegree_eq_zero_iff_of_pos_on_support fun x _ => hw x
lemma IsEffective.eq_zero_of_weightedDegree_eq_zero_of_pos {w : X → ℤ} (hw : ∀ x, 0 < w x)
    {D : WeilDivisor X} (hD : IsEffective D) (hdeg : weightedDegree w D = 0) : D = 0 :=
  hD.eq_zero_of_weightedDegree_eq_zero_of_pos_on_support (fun x _ => hw x) hdeg
lemma IsEffective.weightedDegree_pos_of_pos {w : X → ℤ} (hw : ∀ x, 0 < w x)
    {D : WeilDivisor X} (hD : IsEffective D) (hD0 : D ≠ 0) :
    0 < weightedDegree w D := by
  exact lt_of_le_of_ne (hD.weightedDegree_nonneg fun x => le_of_lt (hw x)) fun h =>
    hD0 ((hD.weightedDegree_eq_zero_iff_of_pos hw).mp h.symm)
@[simp]
lemma weightedDegree_one_eq_degree (D : WeilDivisor X) :
    weightedDegree (fun _ : X => (1 : ℤ)) D = degree D := by
  rw [weightedDegree_apply, degree_apply]
  simp [Finsupp.sum]
lemma IsEffective.degree_nonneg {D : WeilDivisor X} (hD : IsEffective D) :
    0 ≤ degree D := by
  simpa [weightedDegree_one_eq_degree D] using
    hD.weightedDegree_nonneg (w := fun _ : X => (1 : ℤ)) fun _ => zero_le_one
lemma IsEffective.degree_eq_zero_iff {D : WeilDivisor X} (hD : IsEffective D) :
    degree D = 0 ↔ D = 0 := by
  simpa [weightedDegree_one_eq_degree D] using
    hD.weightedDegree_eq_zero_iff_of_pos (w := fun _ : X => (1 : ℤ)) fun _ => zero_lt_one
lemma IsEffective.eq_zero_of_degree_eq_zero {D : WeilDivisor X} (hD : IsEffective D)
    (hdeg : degree D = 0) : D = 0 :=
  (hD.degree_eq_zero_iff).mp hdeg
lemma IsEffective.degree_pos {D : WeilDivisor X} (hD : IsEffective D) (hD0 : D ≠ 0) :
    0 < degree D := by
  simpa [weightedDegree_one_eq_degree D] using
    hD.weightedDegree_pos_of_pos (w := fun _ : X => (1 : ℤ)) (fun _ => zero_lt_one) hD0
noncomputable def degreeZeroSubgroup (X : Type*) : AddSubgroup (WeilDivisor X) :=
  (degree : WeilDivisor X →+ ℤ).ker
@[simp]
lemma mem_degreeZeroSubgroup (D : WeilDivisor X) :
    D ∈ degreeZeroSubgroup X ↔ degree D = 0 :=
  AddMonoidHom.mem_ker
@[simp]
lemma degree_coe_degreeZeroSubgroup (D : degreeZeroSubgroup X) :
    degree (D : WeilDivisor X) = 0 :=
  D.property
lemma coe_degreeZeroSubgroup_eq_zero_of_isEffective {D : degreeZeroSubgroup X}
    (hD : IsEffective (D : WeilDivisor X)) : (D : WeilDivisor X) = 0 :=
  hD.eq_zero_of_degree_eq_zero (degree_coe_degreeZeroSubgroup D)
noncomputable def pointDifference (x y : X) : WeilDivisor X :=
  ofPoint x - ofPoint y
@[simp]
lemma pointDifference_self (x : X) : pointDifference x x = 0 := by
  simp [pointDifference]
@[simp]
lemma pointDifference_add_pointDifference_cancel (x y z : X) :
    pointDifference x y + pointDifference y z = pointDifference x z := by
  simp [pointDifference, sub_eq_add_neg, add_assoc, add_left_comm]
lemma pointDifference_swap (x y : X) : pointDifference y x = -pointDifference x y := by
  simp [pointDifference, sub_eq_add_neg, add_comm]
@[simp]
lemma coeff_pointDifference_left (x y : X) :
    coeff (pointDifference x y) x = 1 - coeff (ofPoint y) x := by
  simp [pointDifference]
@[simp]
lemma coeff_pointDifference_right (x y : X) :
    coeff (pointDifference x y) y = coeff (ofPoint x) y - 1 := by
  simp [pointDifference]
@[simp]
lemma coeff_pointDifference [DecidableEq X] (x y z : X) :
    coeff (pointDifference x y) z =
      (if z = x then 1 else 0) - (if z = y then 1 else 0) := by
  simp [pointDifference, ofPoint, coeff, Finsupp.single_apply, eq_comm]
lemma support_pointDifference_subset [DecidableEq X] (x y : X) :
    (pointDifference x y).support ⊆ {x, y} := by
  intro z hz
  rw [Finset.mem_insert, Finset.mem_singleton]
  by_contra hzy
  push Not at hzy
  have hx : z ≠ x := hzy.1
  have hy : z ≠ y := hzy.2
  exact (Finsupp.mem_support_iff.mp hz)
    (by simp [pointDifference, ofPoint, Finsupp.single_eq_of_ne hx, Finsupp.single_eq_of_ne hy])
@[simp]
lemma degree_pointDifference (x y : X) : degree (pointDifference x y) = 0 := by
  simp [pointDifference]
@[simp]
lemma weightedDegree_pointDifference (w : X → ℤ) (x y : X) :
    weightedDegree w (pointDifference x y) = w x - w y := by
  simp [pointDifference]
lemma pointDifference_mem_degreeZeroSubgroup (x y : X) :
    pointDifference x y ∈ degreeZeroSubgroup X := by
  simp
@[simp]
lemma pushforward_pointDifference (f : X → Y) (x y : X) :
    pushforward f (pointDifference x y) = pointDifference (f x) (f y) := by
  rw [pointDifference, map_sub, pushforward_ofPoint, pushforward_ofPoint]
  rfl
noncomputable def pushforwardDegreeZero (f : X → Y) :
    degreeZeroSubgroup X →+ degreeZeroSubgroup Y where
  toFun D :=
    ⟨pushforward f D, by
      rw [mem_degreeZeroSubgroup, degree_pushforward, degree_coe_degreeZeroSubgroup]⟩
  map_zero' := by
    apply Subtype.ext
    exact pushforward_zero f
  map_add' D E := by
    apply Subtype.ext
    exact pushforward_add f D E
@[simp]
lemma pushforwardDegreeZero_apply (f : X → Y) (D : degreeZeroSubgroup X) :
    (pushforwardDegreeZero f D : WeilDivisor Y) = pushforward f D :=
  rfl
@[simp]
lemma pushforwardDegreeZero_id :
    pushforwardDegreeZero (fun x : X => x) = AddMonoidHom.id (degreeZeroSubgroup X) := by
  ext D x
  simp
lemma pushforwardDegreeZero_comp (g : Y → Z) (f : X → Y) :
    pushforwardDegreeZero (g ∘ f) =
      (pushforwardDegreeZero g).comp (pushforwardDegreeZero f) := by
  ext D z
  simp [pushforward_comp]
noncomputable def weightedDegreeZeroSubgroup (w : X → ℤ) : AddSubgroup (WeilDivisor X) :=
  (weightedDegree w).ker
@[simp]
lemma mem_weightedDegreeZeroSubgroup (w : X → ℤ) (D : WeilDivisor X) :
    D ∈ weightedDegreeZeroSubgroup w ↔ weightedDegree w D = 0 :=
  AddMonoidHom.mem_ker
@[simp]
lemma weightedDegree_coe_weightedDegreeZeroSubgroup (w : X → ℤ)
    (D : weightedDegreeZeroSubgroup w) : weightedDegree w (D : WeilDivisor X) = 0 :=
  D.property
noncomputable def weightedAbelJacobiDegreeZeroDivisor (w : X → ℤ) {x₀ : X} (hx₀ : w x₀ = 1)
    (D : WeilDivisor X) : weightedDegreeZeroSubgroup w :=
  ⟨D - weightedDegree w D • ofPoint x₀, by
    rw [mem_weightedDegreeZeroSubgroup, map_sub, map_zsmul, weightedDegree_ofPoint, hx₀]
    simp⟩
@[simp]
lemma coe_weightedAbelJacobiDegreeZeroDivisor (w : X → ℤ) {x₀ : X}
    (hx₀ : w x₀ = 1) (D : WeilDivisor X) :
    (weightedAbelJacobiDegreeZeroDivisor w hx₀ D : WeilDivisor X) =
      D - weightedDegree w D • ofPoint x₀ := by
  rfl
lemma coe_weightedDegreeZeroSubgroup_eq_zero_of_isEffective {w : X → ℤ} (hw : ∀ x, 0 < w x)
    {D : weightedDegreeZeroSubgroup w} (hD : IsEffective (D : WeilDivisor X)) :
    (D : WeilDivisor X) = 0 :=
  hD.eq_zero_of_weightedDegree_eq_zero_of_pos hw
    (weightedDegree_coe_weightedDegreeZeroSubgroup w D)
lemma pointDifference_mem_weightedDegreeZeroSubgroup {w : X → ℤ} {x y : X}
    (h : w x = w y) : pointDifference x y ∈ weightedDegreeZeroSubgroup w := by
  simp [h]
noncomputable def weightedPointBaseDifference (w : X → ℤ) (x₀ x : X) : WeilDivisor X :=
  ofPoint x - w x • ofPoint x₀
lemma weightedPointBaseDifference_eq_ofPoint_sub_zsmul (w : X → ℤ) (x₀ x : X) :
    weightedPointBaseDifference w x₀ x = ofPoint x - w x • ofPoint x₀ := by
  rfl
@[simp]
lemma weightedPointBaseDifference_eq_pointDifference_of_weight_eq_one {w : X → ℤ} {x₀ x : X}
    (hx : w x = 1) : weightedPointBaseDifference w x₀ x = pointDifference x x₀ := by
  simp [weightedPointBaseDifference, pointDifference, hx]
@[simp]
lemma coeff_weightedPointBaseDifference [DecidableEq X] (w : X → ℤ) (x₀ x y : X) :
    coeff (weightedPointBaseDifference w x₀ x) y =
      (if y = x then 1 else 0) - if y = x₀ then w x else 0 := by
  simp [weightedPointBaseDifference, ofPoint, coeff, Finsupp.single_apply, eq_comm]
lemma support_weightedPointBaseDifference_subset [DecidableEq X] (w : X → ℤ) (x₀ x : X) :
    (weightedPointBaseDifference w x₀ x).support ⊆ {x, x₀} := by
  intro y hy
  rw [Finset.mem_insert, Finset.mem_singleton]
  by_contra hyx
  push Not at hyx
  exact Finsupp.mem_support_iff.mp hy (by
    simp [weightedPointBaseDifference, ofPoint, hyx.1, hyx.2])
lemma weightedPointBaseDifference_self {w : X → ℤ} {x₀ : X} (hx₀ : w x₀ = 1) :
    weightedPointBaseDifference w x₀ x₀ = 0 := by
  simp [weightedPointBaseDifference, hx₀]
@[simp]
lemma weightedDegree_weightedPointBaseDifference (w : X → ℤ) (x₀ x : X) :
    weightedDegree w (weightedPointBaseDifference w x₀ x) = w x * (1 - w x₀) := by
  simp [weightedPointBaseDifference]
  ring
lemma weightedPointBaseDifference_mem_weightedDegreeZeroSubgroup {w : X → ℤ} {x₀ : X}
    (hx₀ : w x₀ = 1) (x : X) :
    weightedPointBaseDifference w x₀ x ∈ weightedDegreeZeroSubgroup w := by
  simp [hx₀]
lemma weightedPointBaseDifference_change_base (w : X → ℤ) (x₀ y₀ x : X) :
    weightedPointBaseDifference w y₀ x =
      weightedPointBaseDifference w x₀ x + w x • pointDifference x₀ y₀ := by
  simp [weightedPointBaseDifference, pointDifference, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
lemma weightedPointBaseDifference_sub_change_base (w : X → ℤ) (x₀ y₀ x : X) :
    weightedPointBaseDifference w y₀ x - weightedPointBaseDifference w x₀ x =
      w x • pointDifference x₀ y₀ := by
  rw [weightedPointBaseDifference_change_base, add_sub_cancel_left]
lemma weightedPointBaseDifference_sub_same_base (w : X → ℤ) {x₀ x y : X} (hxy : w x = w y) :
    weightedPointBaseDifference w x₀ x - weightedPointBaseDifference w x₀ y =
      pointDifference x y := by
  simp [weightedPointBaseDifference, pointDifference, hxy, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
noncomputable def pushforwardWeightedDegreeZero (wX : X → ℤ) (wY : Y → ℤ) (f : X → Y)
    (hw : ∀ x, wY (f x) = wX x) :
    weightedDegreeZeroSubgroup wX →+ weightedDegreeZeroSubgroup wY where
  toFun D :=
    ⟨pushforward f D, by
      rw [mem_weightedDegreeZeroSubgroup, weightedDegree_pushforward]
      simp [Function.comp_def, hw]⟩
  map_zero' := by
    apply Subtype.ext
    exact pushforward_zero f
  map_add' D E := by
    apply Subtype.ext
    exact pushforward_add f D E
@[simp]
lemma pushforwardWeightedDegreeZero_apply (wX : X → ℤ) (wY : Y → ℤ) (f : X → Y)
    (hw : ∀ x, wY (f x) = wX x) (D : weightedDegreeZeroSubgroup wX) :
    (pushforwardWeightedDegreeZero wX wY f hw D : WeilDivisor Y) = pushforward f D :=
  rfl
@[simp]
lemma pushforwardWeightedDegreeZero_id (w : X → ℤ) :
    pushforwardWeightedDegreeZero w w (fun x : X => x) (fun _ => rfl) =
      AddMonoidHom.id (weightedDegreeZeroSubgroup w) := by
  ext D x
  simp
lemma pushforwardWeightedDegreeZero_comp (wX : X → ℤ) (wY : Y → ℤ) (wZ : Z → ℤ)
    (f : X → Y) (g : Y → Z) (hf : ∀ x, wY (f x) = wX x) (hg : ∀ y, wZ (g y) = wY y) :
    pushforwardWeightedDegreeZero wX wZ (g ∘ f) (fun x => by simp [hg (f x), hf x]) =
      (pushforwardWeightedDegreeZero wY wZ g hg).comp
        (pushforwardWeightedDegreeZero wX wY f hf) := by
  ext D z
  simp [pushforward_comp]
end
end WeilDivisor
end AlgebraicGeometry
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
section
section
namespace TauCeti
namespace AlgebraicGeometry
namespace WeilDivisor
structure OrderSystem (X G : Type*) [AddCommGroup G] where
  ord : X → G →+ ℤ
  finite_support : ∀ g, (Function.support fun x => ord x g).Finite
namespace OrderSystem
variable {X G : Type*} [AddCommGroup G] (S : OrderSystem X G)
noncomputable def principalDivisor (g : G) : WeilDivisor X :=
  Finsupp.ofSupportFinite (fun x => S.ord x g) (S.finite_support g)
@[simp]
lemma coeff_principalDivisor (g : G) (x : X) :
    coeff (S.principalDivisor g) x = S.ord x g := by
  rw [principalDivisor, coeff, Finsupp.ofSupportFinite_coe]
noncomputable def principalHom : G →+ WeilDivisor X where
  toFun := S.principalDivisor
  map_zero' := by apply WeilDivisor.ext; intro x; simp
  map_add' g₁ g₂ := by apply WeilDivisor.ext; intro x; simp
@[simp]
lemma principalHom_apply (g : G) : S.principalHom g = S.principalDivisor g := by
  rw [principalHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
@[simp]
lemma principalDivisor_zero : S.principalDivisor 0 = 0 :=
  map_zero S.principalHom
lemma principalDivisor_add (g₁ g₂ : G) :
    S.principalDivisor (g₁ + g₂) = S.principalDivisor g₁ + S.principalDivisor g₂ :=
  map_add S.principalHom g₁ g₂
@[simp]
lemma principalDivisor_neg (g : G) : S.principalDivisor (-g) = -S.principalDivisor g :=
  map_neg S.principalHom g
lemma principalDivisor_sub (g₁ g₂ : G) :
    S.principalDivisor (g₁ - g₂) = S.principalDivisor g₁ - S.principalDivisor g₂ :=
  map_sub S.principalHom g₁ g₂
noncomputable def principalSubgroup : AddSubgroup (WeilDivisor X) :=
  S.principalHom.range
lemma mem_principalSubgroup {D : WeilDivisor X} :
    D ∈ S.principalSubgroup ↔ ∃ g, S.principalDivisor g = D :=
  AddMonoidHom.mem_range
lemma principalSubgroup_eq_range : S.principalSubgroup = S.principalHom.range := by
  ext D
  rw [mem_principalSubgroup, AddMonoidHom.mem_range]
  simp only [principalHom_apply]
@[simp]
lemma principalDivisor_mem_principalSubgroup (g : G) :
    S.principalDivisor g ∈ S.principalSubgroup :=
  ⟨g, rfl⟩
def LinearlyEquivalent (D E : WeilDivisor X) : Prop :=
  D - E ∈ S.principalSubgroup
lemma linearlyEquivalent_iff {D E : WeilDivisor X} :
    S.LinearlyEquivalent D E ↔ D - E ∈ S.principalSubgroup :=
  Iff.rfl
lemma linearlyEquivalent_iff_exists_principalDivisor {D E : WeilDivisor X} :
    S.LinearlyEquivalent D E ↔ ∃ g, S.principalDivisor g = D - E :=
  S.mem_principalSubgroup
lemma LinearlyEquivalent.refl (D : WeilDivisor X) : S.LinearlyEquivalent D D := by
  simp [LinearlyEquivalent]
variable {S}
lemma LinearlyEquivalent.symm {D E : WeilDivisor X} (h : S.LinearlyEquivalent D E) :
    S.LinearlyEquivalent E D := by
  have := S.principalSubgroup.neg_mem h
  rwa [neg_sub] at this
lemma LinearlyEquivalent.trans {D E F : WeilDivisor X} (h₁ : S.LinearlyEquivalent D E)
    (h₂ : S.LinearlyEquivalent E F) : S.LinearlyEquivalent D F := by
  have := S.principalSubgroup.add_mem h₁ h₂
  rwa [sub_add_sub_cancel] at this
variable (S)
lemma LinearlyEquivalent.add {D D' E E' : WeilDivisor X} (hD : S.LinearlyEquivalent D D')
    (hE : S.LinearlyEquivalent E E') : S.LinearlyEquivalent (D + E) (D' + E') := by
  rw [linearlyEquivalent_iff] at hD hE ⊢
  have hsum := S.principalSubgroup.add_mem hD hE
  convert hsum using 1
  abel
lemma LinearlyEquivalent.add_right {D D' : WeilDivisor X} (hD : S.LinearlyEquivalent D D')
    (E : WeilDivisor X) : S.LinearlyEquivalent (D + E) (D' + E) :=
  LinearlyEquivalent.add S hD (LinearlyEquivalent.refl S E)
lemma LinearlyEquivalent.add_left {E E' : WeilDivisor X} (hE : S.LinearlyEquivalent E E')
    (D : WeilDivisor X) : S.LinearlyEquivalent (D + E) (D + E') :=
  LinearlyEquivalent.add S (LinearlyEquivalent.refl S D) hE
lemma linearlyEquivalent_add_principalDivisor (D : WeilDivisor X) (g : G) :
    S.LinearlyEquivalent (D + S.principalDivisor g) D := by
  rw [linearlyEquivalent_iff]
  convert S.principalDivisor_mem_principalSubgroup g using 1
  abel
lemma linearlyEquivalent_sub_principalDivisor (D : WeilDivisor X) (g : G) :
    S.LinearlyEquivalent (D - S.principalDivisor g) D := by
  rw [linearlyEquivalent_iff]
  convert S.principalDivisor_mem_principalSubgroup (-g) using 1
  rw [S.principalDivisor_neg]
  abel
lemma equivalence_linearlyEquivalent : Equivalence S.LinearlyEquivalent :=
  ⟨LinearlyEquivalent.refl S, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
abbrev ClassGroup : Type _ :=
  WeilDivisor X ⧸ S.principalSubgroup
noncomputable def divisorClass : WeilDivisor X →+ S.ClassGroup :=
  QuotientAddGroup.mk' S.principalSubgroup
lemma divisorClass_eq_mk' (D : WeilDivisor X) :
    S.divisorClass D = QuotientAddGroup.mk' S.principalSubgroup D := by
  unfold OrderSystem.divisorClass
  rfl
lemma divisorClass_surjective : Function.Surjective S.divisorClass :=
  QuotientAddGroup.mk'_surjective S.principalSubgroup
@[simp]
lemma divisorClass_principalDivisor (g : G) :
    S.divisorClass (S.principalDivisor g) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (S.principalDivisor_mem_principalSubgroup g)
lemma divisorClass_eq_iff {D E : WeilDivisor X} :
    S.divisorClass D = S.divisorClass E ↔ S.LinearlyEquivalent D E :=
  QuotientAddGroup.eq_iff_sub_mem
lemma divisorClass_eq_zero_iff {D : WeilDivisor X} :
    S.divisorClass D = 0 ↔ D ∈ S.principalSubgroup :=
  QuotientAddGroup.eq_zero_iff D
noncomputable def ClassGroup.lift {H : Type*} [AddCommGroup H] (φ : WeilDivisor X →+ H)
    (hφ : ∀ g, φ (S.principalDivisor g) = 0) : S.ClassGroup →+ H :=
  QuotientAddGroup.lift S.principalSubgroup φ (by
    rintro _ ⟨g, rfl⟩
    rw [AddMonoidHom.mem_ker]
    exact hφ g)
@[simp]
lemma ClassGroup.lift_divisorClass {H : Type*} [AddCommGroup H] (φ : WeilDivisor X →+ H)
    (hφ : ∀ g, φ (S.principalDivisor g) = 0) (D : WeilDivisor X) :
    ClassGroup.lift S φ hφ (S.divisorClass D) = φ D :=
  QuotientAddGroup.lift_mk' S.principalSubgroup _ D
def IsWeightedDegreeZero (w : X → ℤ) : Prop :=
  ∀ g, weightedDegree w (S.principalDivisor g) = 0
variable {S}
lemma IsWeightedDegreeZero.principalSubgroup_le_weightedDegree_ker {w : X → ℤ}
    (h : S.IsWeightedDegreeZero w) :
    S.principalSubgroup ≤ (weightedDegree w : WeilDivisor X →+ ℤ).ker := by
  rintro D ⟨g, rfl⟩
  rw [AddMonoidHom.mem_ker]
  exact h g
noncomputable def weightedDegreeClass (w : X → ℤ) (h : S.IsWeightedDegreeZero w) :
    S.ClassGroup →+ ℤ :=
  QuotientAddGroup.lift S.principalSubgroup (weightedDegree w)
    h.principalSubgroup_le_weightedDegree_ker
@[simp]
lemma weightedDegreeClass_divisorClass (w : X → ℤ) (h : S.IsWeightedDegreeZero w)
    (D : WeilDivisor X) :
    weightedDegreeClass w h (S.divisorClass D) = weightedDegree w D :=
  QuotientAddGroup.lift_mk' S.principalSubgroup h.principalSubgroup_le_weightedDegree_ker D
lemma weightedDegree_eq_of_linearlyEquivalent (w : X → ℤ) (h : S.IsWeightedDegreeZero w)
    {D E : WeilDivisor X} (hDE : S.LinearlyEquivalent D E) :
    weightedDegree w D = weightedDegree w E := by
  rw [← weightedDegreeClass_divisorClass w h D,
    S.divisorClass_eq_iff.mpr hDE, weightedDegreeClass_divisorClass]
noncomputable def picZero (w : X → ℤ) (h : S.IsWeightedDegreeZero w) :
    AddSubgroup S.ClassGroup :=
  (weightedDegreeClass w h).ker
lemma mem_picZero (w : X → ℤ) (h : S.IsWeightedDegreeZero w) {c : S.ClassGroup} :
    c ∈ picZero w h ↔ weightedDegreeClass w h c = 0 :=
  AddMonoidHom.mem_ker
@[simp]
lemma divisorClass_mem_picZero (w : X → ℤ) (h : S.IsWeightedDegreeZero w) {D : WeilDivisor X} :
    S.divisorClass D ∈ picZero w h ↔ weightedDegree w D = 0 := by
  rw [mem_picZero, weightedDegreeClass_divisorClass]
def IsUnweightedDegreeZero : Prop :=
  S.IsWeightedDegreeZero fun _ => (1 : ℤ)
lemma IsUnweightedDegreeZero.principalSubgroup_le_ker (h : S.IsUnweightedDegreeZero) :
    S.principalSubgroup ≤ (degree : WeilDivisor X →+ ℤ).ker := by
  intro D hD
  rw [AddMonoidHom.mem_ker, ← weightedDegree_one_eq_degree D]
  exact h.principalSubgroup_le_weightedDegree_ker hD
noncomputable def unweightedDegreeClass (h : S.IsUnweightedDegreeZero) : S.ClassGroup →+ ℤ :=
  weightedDegreeClass (fun _ => (1 : ℤ)) h
@[simp]
lemma unweightedDegreeClass_divisorClass (h : S.IsUnweightedDegreeZero) (D : WeilDivisor X) :
    unweightedDegreeClass h (S.divisorClass D) = degree D := by
  exact (weightedDegreeClass_divisorClass (S := S) (fun _ => 1) h D).trans
    (weightedDegree_one_eq_degree D)
end OrderSystem
end WeilDivisor
end AlgebraicGeometry
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.Basic
section
section
namespace TauCeti
namespace AlgebraicGeometry
namespace WeilDivisor
namespace OrderSystem
variable {X G : Type*} [AddCommGroup G] (S : OrderSystem X G)
def completeLinearSystem (D : WeilDivisor X) : Set (WeilDivisor X) :=
  {E | IsEffective E ∧ S.LinearlyEquivalent D E}
@[simp]
lemma mem_completeLinearSystem {D E : WeilDivisor X} :
    E ∈ S.completeLinearSystem D ↔ IsEffective E ∧ S.LinearlyEquivalent D E :=
  Iff.rfl
lemma isEffective_of_mem_completeLinearSystem {D E : WeilDivisor X}
    (hE : E ∈ S.completeLinearSystem D) : IsEffective E :=
  hE.1
lemma linearlyEquivalent_of_mem_completeLinearSystem {D E : WeilDivisor X}
    (hE : E ∈ S.completeLinearSystem D) : S.LinearlyEquivalent D E :=
  hE.2
lemma self_mem_completeLinearSystem {D : WeilDivisor X} (hD : IsEffective D) :
    D ∈ S.completeLinearSystem D :=
  ⟨hD, LinearlyEquivalent.refl S D⟩
lemma mem_completeLinearSystem_iff_divisorClass {D E : WeilDivisor X} :
    E ∈ S.completeLinearSystem D ↔ IsEffective E ∧ S.divisorClass D = S.divisorClass E := by
  rw [mem_completeLinearSystem]
  exact and_congr_right fun _ => S.divisorClass_eq_iff.symm
lemma divisorClass_eq_of_mem_completeLinearSystem {D E : WeilDivisor X}
    (hE : E ∈ S.completeLinearSystem D) : S.divisorClass E = S.divisorClass D :=
  ((S.mem_completeLinearSystem_iff_divisorClass.mp hE).2).symm
lemma mem_completeLinearSystem_iff_exists_principalDivisor {D E : WeilDivisor X} :
    E ∈ S.completeLinearSystem D ↔ IsEffective E ∧ ∃ g, E = D + S.principalDivisor g := by
  rw [mem_completeLinearSystem]
  refine and_congr_right fun _ => ?_
  rw [S.linearlyEquivalent_iff_exists_principalDivisor]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨-g, ?_⟩
    rw [S.principalDivisor_neg, hg, ← sub_eq_add_neg, sub_sub_cancel]
  · rintro ⟨g, hg⟩
    refine ⟨-g, ?_⟩
    rw [S.principalDivisor_neg, hg, sub_add_cancel_left]
lemma completeLinearSystem_eq_of_divisorClass_eq {D D' : WeilDivisor X}
    (h : S.divisorClass D = S.divisorClass D') :
    S.completeLinearSystem D = S.completeLinearSystem D' := by
  ext E
  rw [mem_completeLinearSystem_iff_divisorClass, mem_completeLinearSystem_iff_divisorClass, h]
lemma completeLinearSystem_eq_of_linearlyEquivalent {D D' : WeilDivisor X}
    (h : S.LinearlyEquivalent D D') :
    S.completeLinearSystem D = S.completeLinearSystem D' :=
  S.completeLinearSystem_eq_of_divisorClass_eq (S.divisorClass_eq_iff.mpr h)
lemma mem_completeLinearSystem_zero {E : WeilDivisor X} :
    E ∈ S.completeLinearSystem 0 ↔ IsEffective E ∧ ∃ g, E = S.principalDivisor g := by
  rw [mem_completeLinearSystem_iff_exists_principalDivisor]
  simp
lemma weightedDegree_eq_of_mem_completeLinearSystem {w : X → ℤ} (h : S.IsWeightedDegreeZero w)
    {D E : WeilDivisor X} (hE : E ∈ S.completeLinearSystem D) :
    weightedDegree w E = weightedDegree w D := by
  have hcl : S.divisorClass D = S.divisorClass E :=
    (S.mem_completeLinearSystem_iff_divisorClass.mp hE).2
  rw [← weightedDegreeClass_divisorClass w h E, ← hcl, weightedDegreeClass_divisorClass w h D]
lemma completeLinearSystem_eq_empty_of_weightedDegree_neg {w : X → ℤ} (hw : ∀ x, 0 ≤ w x)
    (h : S.IsWeightedDegreeZero w) {D : WeilDivisor X} (hD : weightedDegree w D < 0) :
    S.completeLinearSystem D = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro E hE
  have hEeff : IsEffective E := (S.mem_completeLinearSystem.mp hE).1
  have hdeg : weightedDegree w E = weightedDegree w D :=
    S.weightedDegree_eq_of_mem_completeLinearSystem h hE
  have hpos : 0 ≤ weightedDegree w E := hEeff.weightedDegree_nonneg hw
  rw [hdeg] at hpos
  exact absurd hD (not_lt.mpr hpos)
lemma eq_zero_of_mem_completeLinearSystem_of_weightedDegree_zero {w : X → ℤ}
    (hw : ∀ x, 0 < w x) (h : S.IsWeightedDegreeZero w) {D E : WeilDivisor X}
    (hE : E ∈ S.completeLinearSystem D) (hD : weightedDegree w D = 0) : E = 0 := by
  have hEeff : IsEffective E := S.isEffective_of_mem_completeLinearSystem hE
  have hdeg : weightedDegree w E = 0 := by
    rw [S.weightedDegree_eq_of_mem_completeLinearSystem h hE, hD]
  exact hEeff.eq_zero_of_weightedDegree_eq_zero_of_pos hw hdeg
lemma mem_completeLinearSystem_iff_eq_zero_and_divisorClass_eq_zero_of_weightedDegree_zero
    {w : X → ℤ} (hw : ∀ x, 0 < w x) (h : S.IsWeightedDegreeZero w)
    {D E : WeilDivisor X} (hD : weightedDegree w D = 0) :
    E ∈ S.completeLinearSystem D ↔ E = 0 ∧ S.divisorClass D = 0 := by
  constructor
  · intro hE
    have hE0 : E = 0 :=
      S.eq_zero_of_mem_completeLinearSystem_of_weightedDegree_zero hw h hE hD
    refine ⟨hE0, ?_⟩
    have hclass := (S.mem_completeLinearSystem_iff_divisorClass.mp hE).2
    simpa [hE0] using hclass
  · rintro ⟨rfl, hclass⟩
    exact S.mem_completeLinearSystem_iff_divisorClass.mpr ⟨isEffective_zero, by simpa using hclass⟩
lemma nonempty_completeLinearSystem_iff_divisorClass_eq_zero_of_weightedDegree_zero
    {w : X → ℤ} (hw : ∀ x, 0 < w x) (h : S.IsWeightedDegreeZero w)
    {D : WeilDivisor X} (hD : weightedDegree w D = 0) :
    (S.completeLinearSystem D).Nonempty ↔ S.divisorClass D = 0 := by
  constructor
  · rintro ⟨E, hE⟩
    exact (S.mem_completeLinearSystem_iff_eq_zero_and_divisorClass_eq_zero_of_weightedDegree_zero
      hw h hD).mp hE |>.2
  · intro hclass
    refine ⟨0, ?_⟩
    exact (S.mem_completeLinearSystem_iff_eq_zero_and_divisorClass_eq_zero_of_weightedDegree_zero
      hw h hD).mpr ⟨rfl, hclass⟩
lemma completeLinearSystem_eq_singleton_zero_iff_divisorClass_eq_zero_of_isWeightedDegreeZero
    {w : X → ℤ} (hw : ∀ x, 0 < w x) (h : S.IsWeightedDegreeZero w) {D : WeilDivisor X} :
    S.completeLinearSystem D = {0} ↔ S.divisorClass D = 0 := by
  constructor
  · intro hset
    have h0 : (0 : WeilDivisor X) ∈ S.completeLinearSystem D := by
      rw [hset]
      simp
    simpa using (S.mem_completeLinearSystem_iff_divisorClass.mp h0).2
  · intro hclass
    have hD : weightedDegree w D = 0 := by
      rw [← weightedDegreeClass_divisorClass w h D, hclass, map_zero]
    apply Set.Subset.antisymm
    · intro E hE
      rw [Set.mem_singleton_iff]
      exact S.eq_zero_of_mem_completeLinearSystem_of_weightedDegree_zero hw h hE hD
    · rw [Set.singleton_subset_iff]
      exact (S.mem_completeLinearSystem_iff_eq_zero_and_divisorClass_eq_zero_of_weightedDegree_zero
        hw h hD).mpr ⟨rfl, hclass⟩
lemma nonempty_completeLinearSystem_iff {D : WeilDivisor X} : (S.completeLinearSystem D).Nonempty ↔
      ∃ E, IsEffective E ∧ S.divisorClass E = S.divisorClass D := by
  constructor
  · rintro ⟨E, hE⟩
    exact ⟨E, hE.1, S.divisorClass_eq_of_mem_completeLinearSystem hE⟩
  · rintro ⟨E, hEeff, hcl⟩
    exact ⟨E, S.mem_completeLinearSystem_iff_divisorClass.mpr ⟨hEeff, hcl.symm⟩⟩
end OrderSystem
end WeilDivisor
end AlgebraicGeometry
end TauCeti
end
end

-- TauCeti.FieldTheory.IntermediateField.Adjoin.Inv
section
section
open scoped IntermediateField
namespace TauCeti.IntermediateField
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
@[simp]
theorem adjoin_simple_inv (x : L) : K⟮x⁻¹⟯ = K⟮x⟯ :=
  le_antisymm
    (IntermediateField.adjoin_simple_le_iff.mpr
      (inv_mem (IntermediateField.mem_adjoin_simple_self K x)))
    (IntermediateField.adjoin_simple_le_iff.mpr
      (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self K x⁻¹)))
end TauCeti.IntermediateField
namespace TauCeti.minpoly
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
theorem natDegree_inv (x : L) : (minpoly K x⁻¹).natDegree = (minpoly K x).natDegree := by
  by_cases hx : IsIntegral K x
  · rw [← IntermediateField.adjoin.finrank hx.inv, ← IntermediateField.adjoin.finrank hx,
      TauCeti.IntermediateField.adjoin_simple_inv]
  · have hx' : ¬IsIntegral K x⁻¹ := fun h ↦ hx (by simpa using h.inv)
    rw [minpoly.eq_zero hx, minpoly.eq_zero hx']
end TauCeti.minpoly
end
end

-- TauCeti.AlgebraicGeometry.WeilDivisor.PicZeroQuotient
section
section
namespace TauCeti
namespace AlgebraicGeometry
namespace WeilDivisor
namespace OrderSystem
variable {X G : Type*} [AddCommGroup G] (S : OrderSystem X G)
noncomputable section
def principalSubgroupOfWeightedDegreeZero (w : X → ℤ) :
    AddSubgroup (weightedDegreeZeroSubgroup w) :=
  S.principalSubgroup.comap (weightedDegreeZeroSubgroup w).subtype
@[simp]
lemma mem_principalSubgroupOfWeightedDegreeZero {w : X → ℤ} {D : weightedDegreeZeroSubgroup w} :
    D ∈ S.principalSubgroupOfWeightedDegreeZero w ↔
      (D : WeilDivisor X) ∈ S.principalSubgroup :=
  Iff.rfl
def weightedDegreeZeroClassHom (w : X → ℤ) (h : S.IsWeightedDegreeZero w) :
    weightedDegreeZeroSubgroup w →+ S.picZero w h where
  toFun D :=
    ⟨S.divisorClass (D : WeilDivisor X), by
      rw [divisorClass_mem_picZero]
      exact weightedDegree_coe_weightedDegreeZeroSubgroup w D⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' D E := by
    apply Subtype.ext
    simp
@[simp]
lemma coe_weightedDegreeZeroClassHom_apply {w : X → ℤ} (h : S.IsWeightedDegreeZero w)
    (D : weightedDegreeZeroSubgroup w) : (S.weightedDegreeZeroClassHom w h D : S.ClassGroup) =
      S.divisorClass (D : WeilDivisor X) :=
  rfl
lemma weightedDegreeZeroClassHom_apply {w : X → ℤ} (h : S.IsWeightedDegreeZero w)
    (D : weightedDegreeZeroSubgroup w) :
    S.weightedDegreeZeroClassHom w h D =
      ⟨S.divisorClass (D : WeilDivisor X), by
        rw [divisorClass_mem_picZero]
        exact weightedDegree_coe_weightedDegreeZeroSubgroup w D⟩ :=
  rfl
lemma weightedDegreeZeroClassHom_surjective {w : X → ℤ} (h : S.IsWeightedDegreeZero w) :
    Function.Surjective (S.weightedDegreeZeroClassHom w h) := by
  rintro ⟨c, hc⟩
  obtain ⟨D, rfl⟩ := S.divisorClass_surjective c
  refine ⟨⟨D, ?_⟩, ?_⟩
  · rw [mem_weightedDegreeZeroSubgroup]
    exact (S.divisorClass_mem_picZero w h).mp hc
  · rfl
@[simp]
lemma weightedDegreeZeroClassHom_eq_zero_iff {w : X → ℤ}
    (h : S.IsWeightedDegreeZero w) {D : weightedDegreeZeroSubgroup w} :
    S.weightedDegreeZeroClassHom w h D = 0 ↔
      (D : WeilDivisor X) ∈ S.principalSubgroup := by
  rw [Subtype.ext_iff]
  exact S.divisorClass_eq_zero_iff
lemma weightedDegreeZeroClassHom_ker {w : X → ℤ} (h : S.IsWeightedDegreeZero w) :
    (S.weightedDegreeZeroClassHom w h).ker =
      S.principalSubgroupOfWeightedDegreeZero w := by
  ext D
  rw [AddMonoidHom.mem_ker, mem_principalSubgroupOfWeightedDegreeZero,
    weightedDegreeZeroClassHom_eq_zero_iff]
def weightedDegreeZeroQuotientEquivPicZero (w : X → ℤ) (h : S.IsWeightedDegreeZero w) :
    weightedDegreeZeroSubgroup w ⧸ S.principalSubgroupOfWeightedDegreeZero w ≃+
      S.picZero w h :=
  (QuotientAddGroup.quotientAddEquivOfEq (S.weightedDegreeZeroClassHom_ker h).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      (φ := S.weightedDegreeZeroClassHom w h)
      (S.weightedDegreeZeroClassHom_surjective h))
@[simp]
lemma weightedDegreeZeroQuotientEquivPicZero_mk {w : X → ℤ}
    (h : S.IsWeightedDegreeZero w) (D : weightedDegreeZeroSubgroup w) :
    S.weightedDegreeZeroQuotientEquivPicZero w h
      (QuotientAddGroup.mk D) = S.weightedDegreeZeroClassHom w h D := by
  simp only [weightedDegreeZeroQuotientEquivPicZero, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk]
  change QuotientAddGroup.kerLift (S.weightedDegreeZeroClassHom w h)
      (QuotientAddGroup.mk D) = S.weightedDegreeZeroClassHom w h D
  rw [QuotientAddGroup.kerLift_mk]
lemma coe_weightedDegreeZeroQuotientEquivPicZero_mk {w : X → ℤ}
    (h : S.IsWeightedDegreeZero w) (D : weightedDegreeZeroSubgroup w) :
    (S.weightedDegreeZeroQuotientEquivPicZero w h (QuotientAddGroup.mk D) : S.ClassGroup) =
      S.divisorClass (D : WeilDivisor X) := by
  simp
end
end OrderSystem
end WeilDivisor
end AlgebraicGeometry
end TauCeti
end
end

-- TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
section
section
namespace TauCeti
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
theorem isIntegrallyClosedIn_iff_forall_isAlgebraic [Nontrivial A] :
    IsIntegrallyClosedIn k A ↔ ∀ x : A, IsAlgebraic k x → ∃ c : k, algebraMap k A c = x := by
  constructor
  · intro h x hx
    exact (isIntegrallyClosedIn_iff.mp h).2 hx.isIntegral
  · intro h
    exact isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k A).injective, fun hx ↦ h _ hx.isAlgebraic⟩
theorem isIntegrallyClosedIn_of_isAlgClosed [IsAlgClosed k] [IsDomain A] :
    IsIntegrallyClosedIn k A :=
  isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k A).injective, fun {z} hz ↦
    minpoly.mem_range_of_degree_eq_one k z
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hz))⟩
end TauCeti
namespace IsIntegrallyClosedIn
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsIntegrallyClosedIn R A]
theorem pow_dvd_pow_iff {n : ℕ} (hn : n ≠ 0) {a b : R} (ha : IsUnit (algebraMap R A a)) :
    a ^ n ∣ b ^ n ↔ a ∣ b := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ pow_dvd_pow_of_dvd h n⟩
  obtain ⟨u, hu⟩ := ha
  have hpow : (algebraMap R A b * ↑u⁻¹) ^ n = algebraMap R A c := by
    rw [mul_pow, ← map_pow, hc]
    simp [← hu, mul_right_comm, ← mul_pow]
  obtain ⟨d, hd⟩ := exists_algebraMap_eq_of_isIntegral_pow (Nat.pos_of_ne_zero hn)
    (hpow ▸ isIntegral_algebraMap)
  refine ⟨d, IsIntegralClosure.algebraMap_injective R R A ?_⟩
  simp [hd, ← hu, mul_left_comm (u : A)]
omit [IsIntegrallyClosedIn R A] in
theorem of_ringEquiv {S B : Type*} [CommRing S] [CommRing B] [Algebra S B]
    (h : IsIntegrallyClosedIn R A) (σ : R ≃+* S) (τ : A ≃+* B)
    (hτ : ∀ r, τ (algebraMap R A r) = algebraMap S B (σ r)) : IsIntegrallyClosedIn S B := by
  obtain ⟨hinj, hint⟩ := isIntegrallyClosedIn_iff.mp h
  have hsymm (s : S) : τ.symm (algebraMap S B s) = algebraMap R A (σ.symm s) :=
    τ.symm_apply_eq.mpr (by rw [hτ, σ.apply_symm_apply])
  refine isIntegrallyClosedIn_iff.mpr ⟨fun s t hst ↦ σ.symm.injective (hinj ?_), fun {x} hx ↦ ?_⟩
  · rw [← hsymm, ← hsymm, hst]
  · obtain ⟨r, hr⟩ := hint (hx.map_of_comp_eq (σ.symm : S →+* R) (τ.symm : B →+* A)
      (RingHom.ext fun s ↦ (hsymm s).symm))
    exact ⟨σ r, by rw [← hτ, hr, RingEquiv.coe_toRingHom, τ.apply_symm_apply]⟩
omit [IsIntegrallyClosedIn R A] in
theorem of_isLocalization_of_le_powers {x : R} (hx : x ∈ nonZeroDivisors R)
    [IsReduced (R ⧸ Ideal.span {x})] (M : Submonoid R) (hM : M ≤ Submonoid.powers x)
    [IsLocalization M A] : IsIntegrallyClosedIn R A := by
  have hM₀ : M ≤ nonZeroDivisors R := hM.trans (Submonoid.powers_le.mpr hx)
  have hinj : Function.Injective (algebraMap R A) := IsLocalization.injective A hM₀
  have hxA : algebraMap R A x ∈ nonZeroDivisors A :=
    IsLocalization.map_nonZeroDivisors_le M A ⟨x, hx, rfl⟩
  have hdvd {w : A} (hw : IsIntegral R w) {a : R} (ha : algebraMap R A x * w = algebraMap R A a) :
      x ∣ a := by
    obtain ⟨p, hp, hpw⟩ := hw
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    refine IsNilpotent.eq_zero ⟨p.natDegree, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact Polynomial.dvd_pow_natDegree_of_eval₂_eq_zero hinj hp x a w hpw ha
  refine isIntegrallyClosedIn_iff.mpr ⟨hinj, fun {z} hz ↦ ?_⟩
  obtain ⟨⟨a, m⟩, ha⟩ := IsLocalization.surj M z
  obtain ⟨n, hn⟩ := hM m.2
  rw [← hn] at ha
  clear hn
  induction n generalizing a with
  | zero => exact ⟨a, by simpa using ha.symm⟩
  | succ n ih =>
    obtain ⟨c, rfl⟩ := hdvd (hz.mul (isIntegral_algebraMap (x := x ^ n)))
      (by rw [← ha]; simp only [map_mul, map_pow, pow_succ]; ring)
    refine ih c ?_
    rw [← mul_cancel_left_mem_nonZeroDivisors hxA, ← map_mul, ← ha]
    simp only [map_mul, map_pow, pow_succ]
    ring
omit [IsIntegrallyClosedIn R A] in
theorem of_isLocalization_away {x : R} (hx : x ∈ nonZeroDivisors R)
    [IsReduced (R ⧸ Ideal.span {x})] [IsLocalization.Away x A] : IsIntegrallyClosedIn R A :=
  of_isLocalization_of_le_powers hx (Submonoid.powers x) le_rfl
end IsIntegrallyClosedIn
namespace Subring
variable {A B : Type*} [CommRing A] [CommRing B]
instance isIntegrallyClosedIn_comap (f : A →+* B) (S : Subring B) [IsIntegrallyClosedIn S B] :
    IsIntegrallyClosedIn (S.comap f) A :=
  Subring.isIntegrallyClosedIn_iff.mpr fun _ hx ↦ (Subring.isIntegrallyClosedIn_iff (S := S)).mp
    inferInstance (hx.map_of_comp_eq (f.restrict _ S fun _ hy ↦ hy) f rfl)
theorem mem_of_pow_mem_of_isIntegrallyClosedIn {S : Subring A} [IsIntegrallyClosedIn S A] {a : A}
    {n : ℕ} (hn : 0 < n) (ha : a ^ n ∈ S) : a ∈ S := by
  have hpow : IsIntegral S (a ^ n) := isIntegral_algebraMap (R := S) (x := (⟨a ^ n, ha⟩ : S))
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow hn hpow
  exact hy ▸ y.2
end Subring
end
end

-- TauCeti.RingTheory.Algebraic.Basic
section
section
open Polynomial
theorem isAlgebraic_of_mem_aroots {R A : Type*} [CommRing R] [CommRing A] [IsDomain A]
    [Algebra R A] {p : R[X]} {x : A} (hx : x ∈ p.aroots A) : IsAlgebraic R x :=
  ⟨p, fun hp ↦ by simp [hp] at hx, (mem_aroots'.1 hx).2⟩
theorem AlgHom.ker_isMaximal_of_isAlgebraic {F A E : Type*} [Field F] [CommRing A] [Algebra F A]
    [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] (ψ : A →ₐ[F] E) :
    (RingHom.ker ψ).IsMaximal := by
  let : Field ψ.range := (Subalgebra.isField_of_algebraic ψ.range).toField
  have hker : RingHom.ker ψ.rangeRestrict = RingHom.ker ψ := by
    ext a
    simp [RingHom.mem_ker, Subtype.ext_iff]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective _ ψ.rangeRestrict_surjective
namespace Submodule
theorem isAlgebraic_of_mem {K B : Type*} [Field K] [Ring B] [Algebra K B] (J : Submodule K B)
    [FiniteDimensional K J] (hJ : ∀ (b : B) {y : B}, y ∈ J → b * y ∈ J) {x : B} (hxJ : x ∈ J) :
    IsAlgebraic K x := by
  let φ : K[X] →ₗ[K] J := LinearMap.codRestrict J
    (LinearMap.mulRight K x ∘ₗ (aeval x).toLinearMap) fun p ↦ hJ _ hxJ
  obtain ⟨p, hp, hp0⟩ : ∃ p, φ p = 0 ∧ p ≠ 0 := by
    by_contra! h
    exact Polynomial.not_finite (Module.Finite.of_injective φ
      ((injective_iff_map_eq_zero φ).2 h))
  have hpx : aeval x p * x = 0 := congrArg Subtype.val hp
  exact ⟨p * X, mul_ne_zero hp0 X_ne_zero, by rw [map_mul, aeval_X, hpx]⟩
end Submodule
namespace Transcendental
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {x : A}
theorem add_algebraMap (hx : Transcendental R x) (c : R) :
    Transcendental R (x + algebraMap R A c) := by
  rw [transcendental_iff] at hx ⊢
  intro p hp
  apply (comp_X_add_C_eq_zero_iff (t := c)).mp
  apply hx
  simpa only [aeval_comp, map_add, aeval_X, aeval_C] using hp
protected theorem algHom {B G : Type*} [Ring B] [Algebra R B] [FunLike G A B] [AlgHomClass G R A B]
    (f : G) (hf : Function.Injective f) (hx : Transcendental R x) : Transcendental R (f x) :=
  (isAlgebraic_algHom_iff (AlgHom.ofClass f) hf).not.mpr hx
theorem algebraMap_of_isAlgebraic {R S A B : Type*}
    [CommRing R] [CommRing S] [NoZeroDivisors S] [CommRing A] [Ring B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
    [IsScalarTower R S B] [IsScalarTower R A B] [Algebra.IsAlgebraic R S]
    [FaithfulSMul A B] {x : A} (hx : Transcendental R x) :
    Transcendental S (algebraMap A B x) :=
  ((transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective A B)).2 hx).extendScalars S
theorem aeval_map [Nontrivial R] {K : Type*} [Field K] [Algebra K R] (hx : Transcendental R x)
    {q : K[X]} (hq : 0 < q.natDegree) :
    Transcendental R (Polynomial.aeval x (q.map (algebraMap K R))) :=
  hx.aeval _ (by rw [natDegree_map]; exact hq.ne') (by
    rw [leadingCoeff_map]
    exact IsUnit.mem_nonZeroDivisors <|
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hq)).isUnit.map _)
end Transcendental
end
end

-- TauCeti.FieldTheory.RatFunc.Automorphism
section
section
namespace RatFunc
section AlgHom
variable {K : Type*} [CommRing K] [IsDomain K] {L : Type*} [Semiring L] [Algebra K L]
theorem algHom_ext {σ τ : RatFunc K →ₐ[K] L} (h : σ X = τ X) : σ = τ :=
  IsLocalization.algHom_ext (nonZeroDivisors (Polynomial K))
    (Polynomial.algHom_ext (by
      simp only [AlgHom.comp_apply]
      exact h))
theorem algEquiv_ext {σ τ : RatFunc K ≃ₐ[K] RatFunc K} (h : σ X = τ X) : σ = τ :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext (by simpa using h))
section Ring
variable {M : Type*} [Ring M] [Algebra K M]
theorem transcendental_apply_X (σ : RatFunc K →ₐ[K] M) (hσ : Function.Injective σ) :
    Transcendental K (σ X) := fun h ↦ transcendental_X ((isAlgebraic_algHom_iff σ hσ).mp h)
end Ring
end AlgHom
variable {K : Type*} [Field K]
theorem adjoin_apply_X_eq_top (σ : RatFunc K ≃ₐ[K] RatFunc K) :
    IntermediateField.adjoin K {σ X} = ⊤ := by
  have hmap : IntermediateField.adjoin K {σ X} =
      (IntermediateField.adjoin K {(X : RatFunc K)}).map (σ : RatFunc K →ₐ[K] RatFunc K) := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  rw [hmap, adjoin_X, ← AlgHom.fieldRange_eq_map, AlgEquiv.fieldRange_eq_top]
end RatFunc
end
end

-- TauCeti.FieldTheory.Separable.SimpleRoot
section
section
open Polynomial
open scoped IntermediateField
namespace TauCeti
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p : K[X]} {y : L}
theorem isSeparable_of_aeval_derivative_ne_zero (hp : aeval y p = 0)
    (hd : aeval y (derivative p) ≠ 0) : IsSeparable K y := by
  have hint : IsIntegral K y :=
    IsAlgebraic.isIntegral ⟨p, fun h0 ↦ hd (by rw [h0, derivative_zero, map_zero]), hp⟩
  rw [IsSeparable, separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro h0
  obtain ⟨r, hr⟩ := minpoly.dvd K y hp
  refine hd ?_
  rw [hr, derivative_mul, h0, map_add, map_mul, map_mul, minpoly.aeval]
  simp
theorem finiteDimensional_and_isSeparable_of_aeval_derivative_ne_zero (hgen : K⟮y⟯ = ⊤)
    (hp : aeval y p = 0) (hd : aeval y (derivative p) ≠ 0) :
    FiniteDimensional K L ∧ Algebra.IsSeparable K L := by
  have hsep := isSeparable_of_aeval_derivative_ne_zero hp hd
  let e : K⟮y⟯ ≃ₐ[K] L := (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).mpr hsep
  have := IntermediateField.adjoin.finiteDimensional hsep.isIntegral
  exact ⟨e.toLinearEquiv.finiteDimensional, AlgEquiv.Algebra.isSeparable e⟩
end TauCeti
end
end

-- TauCeti.FieldTheory.RatFunc.Transcendental
section
section
noncomputable section
section
namespace TauCeti
end TauCeti
open TauCeti
open scoped IntermediateField
open scoped Polynomial
theorem TauCeti.transcendental_ratFunc_X_sub_inv (k : Type*) [Field k] :
    Transcendental k (RatFunc.X - RatFunc.X⁻¹ : RatFunc k) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c, hc⟩
  have he : Polynomial.aeval (RatFunc.X : RatFunc k)
      (Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X - 1) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_mul, map_one]
    rw [RatFunc.algebraMap_eq_C]
    have hx := RatFunc.X_ne_zero (K := k)
    field_simp at hc
    linear_combination hc
  have hp := (transcendental_iff_injective.mp (RatFunc.transcendental_X (K := k)))
    (he.trans (map_zero _).symm)
  have hcoeff := congrArg (fun p : k[X] ↦ p.coeff 2) hp
  norm_num [Polynomial.coeff_one] at hcoeff
variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F}
instance TauCeti.isIntegrallyClosedIn_ratFunc : IsIntegrallyClosedIn k (RatFunc k) :=
  isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k (RatFunc k)).injective, fun {f} hf ↦ by
    obtain ⟨c, rfl⟩ := not_not.mp fun h ↦ RatFunc.transcendental_of_ne_C f h hf.isAlgebraic
    exact ⟨c, DFunLike.congr_fun RatFunc.algebraMap_eq_C c⟩⟩
noncomputable abbrev TauCeti.ratFuncAlgebraOfTranscendental (hx : Transcendental k x) :
    Algebra (RatFunc k) F :=
  (k⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom).toRingHom.toAlgebra
theorem TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_apply (hx : Transcendental k x)
    (r : RatFunc k) :
    letI := ratFuncAlgebraOfTranscendental hx
    algebraMap (RatFunc k) F r = ((RatFunc.algEquivOfTranscendental x hx r : k⟮x⟯) : F) := by
  let _ := ratFuncAlgebraOfTranscendental hx
  rw [RingHom.algebraMap_toAlgebra]
  rfl
@[simp]
theorem TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X (hx : Transcendental k x) :
    letI := ratFuncAlgebraOfTranscendental hx
    algebraMap (RatFunc k) F RatFunc.X = x := by
  let _ := ratFuncAlgebraOfTranscendental hx
  rw [algebraMap_ratFuncAlgebraOfTranscendental_apply,
    RatFunc.algEquivOfTranscendental_X]
theorem TauCeti.map_algebraMap_ratFuncAlgebraOfTranscendental {F' G : Type*} [Field F'] [Algebra k F']
    [FunLike G F F'] [AlgHomClass G k F F'] (f : G) (hf : Function.Injective f)
    (hx : Transcendental k x) (r : RatFunc k) :
    f (letI := ratFuncAlgebraOfTranscendental hx; algebraMap (RatFunc k) F r) =
      letI := ratFuncAlgebraOfTranscendental (hx.algHom f hf)
      algebraMap (RatFunc k) F' r := by
  have hy := hx.algHom f hf
  have h : (AlgHom.ofClass f).comp
        (k⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom) =
      k⟮f x⟯.val.comp (RatFunc.algEquivOfTranscendental (f x) hy).toAlgHom :=
    RatFunc.algHom_ext (by simp [RatFunc.algEquivOfTranscendental_X])
  rw [algebraMap_ratFuncAlgebraOfTranscendental_apply,
    algebraMap_ratFuncAlgebraOfTranscendental_apply]
  exact DFunLike.congr_fun h r
theorem TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental (hx : Transcendental k x) :
    letI := ratFuncAlgebraOfTranscendental hx
    IsScalarTower k (RatFunc k) F := by
  let _ := ratFuncAlgebraOfTranscendental hx
  exact .of_algebraMap_eq fun c ↦
    ((k⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom).commutes c).symm
theorem TauCeti.adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top (hx : Transcendental k x) {z : F}
    (hgen : k⟮z, x⟯ = ⊤) :
    letI := ratFuncAlgebraOfTranscendental hx
    (RatFunc k)⟮z⟯ = ⊤ := by
  let _ := ratFuncAlgebraOfTranscendental hx
  have := isScalarTower_ratFuncAlgebraOfTranscendental hx
  refine top_le_iff.mp ?_
  rw [← IntermediateField.adjoin_eq_top_of_adjoin_eq_top (E := RatFunc k) k hgen,
    IntermediateField.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨IntermediateField.mem_adjoin_simple_self _ _, by
    simpa using IntermediateField.algebraMap_mem (RatFunc k)⟮z⟯ RatFunc.X⟩
theorem TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental_algebraMap {F' : Type*} [Field F']
    [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] (hx : Transcendental k x) :
    letI := ratFuncAlgebraOfTranscendental hx
    letI := ratFuncAlgebraOfTranscendental
      ((transcendental_algebraMap_iff (algebraMap F F').injective).mpr hx)
    IsScalarTower (RatFunc k) F F' := by
  let _ := ratFuncAlgebraOfTranscendental hx
  let _ := ratFuncAlgebraOfTranscendental
    ((transcendental_algebraMap_iff (algebraMap F F').injective).mpr hx)
  exact .of_algebraMap_eq fun r ↦ (map_algebraMap_ratFuncAlgebraOfTranscendental
    (IsScalarTower.toAlgHom k F F') (algebraMap F F').injective hx r).symm
theorem TauCeti.isSeparable_ratFuncAlgebraOfTranscendental (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] :
    letI := ratFuncAlgebraOfTranscendental hx
    Algebra.IsSeparable (RatFunc k) F := by
  let _ := ratFuncAlgebraOfTranscendental hx
  refine Algebra.IsSeparable.of_equiv_equiv
    (RatFunc.algEquivOfTranscendental x hx).symm.toRingEquiv (RingEquiv.refl F) ?_
  ext r
  rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_ratFuncAlgebraOfTranscendental_apply]
  simp
theorem TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental (hx : Transcendental k x)
    [FiniteDimensional k⟮x⟯ F] :
    letI := ratFuncAlgebraOfTranscendental hx
    FiniteDimensional (RatFunc k) F := by
  let _ := ratFuncAlgebraOfTranscendental hx
  refine Module.Finite.of_equiv_equiv
    (RatFunc.algEquivOfTranscendental x hx).symm.toRingEquiv (RingEquiv.refl F) ?_
  ext r
  rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_ratFuncAlgebraOfTranscendental_apply]
  simp
@[simp]
theorem TauCeti.coe_algEquivOfTranscendental_algebraMap_X_apply [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] (r : RatFunc k) :
    ((RatFunc.algEquivOfTranscendental _
      ((transcendental_algebraMap_iff
        (FaithfulSMul.algebraMap_injective (RatFunc k) F)).mpr RatFunc.transcendental_X) r :
        k⟮algebraMap (RatFunc k) F RatFunc.X⟯) : F) =
      algebraMap (RatFunc k) F r := by
  have hp (p : k[X]) : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) =
      Polynomial.aeval (algebraMap (RatFunc k) F RatFunc.X) p := by
    rw [Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
  rw [RatFunc.algEquivOfTranscendental_apply]
  conv_rhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, hp, hp]
theorem TauCeti.finrank_adjoin_algebraMap_X [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] :
    Module.finrank k⟮algebraMap (RatFunc k) F RatFunc.X⟯ F = Module.finrank (RatFunc k) F := by
  have hx : Transcendental k (algebraMap (RatFunc k) F RatFunc.X) := (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective (RatFunc k) F)).mpr RatFunc.transcendental_X
  refine (Algebra.finrank_eq_of_equiv_equiv (RatFunc.algEquivOfTranscendental _ hx).toRingEquiv
    (RingEquiv.refl F) (RingHom.ext fun r ↦ ?_)).symm
  exact coe_algEquivOfTranscendental_algebraMap_X_apply r
theorem TauCeti.isSeparable_adjoin_algebraMap_X_iff [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] :
    Algebra.IsSeparable k⟮algebraMap (RatFunc k) F RatFunc.X⟯ F ↔
      Algebra.IsSeparable (RatFunc k) F := by
  have hx : Transcendental k (algebraMap (RatFunc k) F RatFunc.X) := (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective (RatFunc k) F)).mpr RatFunc.transcendental_X
  exact (Algebra.IsSeparable.iff_of_equiv_equiv (RatFunc.algEquivOfTranscendental _ hx).toRingEquiv
    (RingEquiv.refl F) (RingHom.ext coe_algEquivOfTranscendental_algebraMap_X_apply)).symm
section Polynomial
variable [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] {q : k[X]}
theorem TauCeti.natDegree_pos_of_aeval_eq
    (hq : algebraMap (RatFunc k) F RatFunc.X = Polynomial.aeval x q) : 0 < q.natDegree := by
  refine Nat.pos_of_ne_zero fun h ↦ RatFunc.transcendental_X (K := k) ?_
  rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C,
    IsScalarTower.algebraMap_apply k (RatFunc k) F] at hq
  rw [(algebraMap (RatFunc k) F).injective hq]
  exact isAlgebraic_algebraMap _
theorem TauCeti.transcendental_of_aeval_eq
    (hq : algebraMap (RatFunc k) F RatFunc.X = Polynomial.aeval x q) : Transcendental k x :=
  (transcendental_aeval_iff.mp (hq ▸
    (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).mpr
      RatFunc.transcendental_X)).1
private theorem TauCeti.map_sub_C_ne_zero_and_aeval_eq_zero
    (hq : algebraMap (RatFunc k) F RatFunc.X = Polynomial.aeval x q) :
    q.map (algebraMap k (RatFunc k)) - Polynomial.C RatFunc.X ≠ 0 ∧
      Polynomial.aeval x (q.map (algebraMap k (RatFunc k)) - Polynomial.C RatFunc.X) = 0 := by
  have hdeg := natDegree_pos_of_aeval_eq hq
  refine ⟨fun h ↦ ?_, by
    rw [map_sub, Polynomial.aeval_map_algebraMap, Polynomial.aeval_C, ← hq, sub_self]⟩
  have hlt : (Polynomial.C (RatFunc.X : RatFunc k)).degree <
      (q.map (algebraMap k (RatFunc k))).degree := by
    rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt
      hdeg)]
    exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hdeg)
  have := Polynomial.degree_sub_eq_left_of_degree_lt hlt
  rw [h, Polynomial.degree_zero] at this
  exact (bot_le.trans_lt hlt).ne' this.symm
theorem TauCeti.finiteDimensional_of_aeval_eq (hx : k⟮x⟯ = ⊤)
    (hq : algebraMap (RatFunc k) F RatFunc.X = Polynomial.aeval x q) :
    FiniteDimensional (RatFunc k) F := by
  obtain ⟨h0, hroot⟩ := map_sub_C_ne_zero_and_aeval_eq_zero hq
  have := IntermediateField.adjoin.finiteDimensional (IsAlgebraic.isIntegral ⟨_, h0, hroot⟩)
  rw [IntermediateField.adjoin_eq_top_of_adjoin_eq_top k (E := RatFunc k) hx] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
theorem TauCeti.isSeparable_of_aeval_eq (hx : k⟮x⟯ = ⊤)
    (hq : algebraMap (RatFunc k) F RatFunc.X = Polynomial.aeval x q)
    (hd : Polynomial.derivative q ≠ 0) : Algebra.IsSeparable (RatFunc k) F := by
  have hd' : Polynomial.aeval x (Polynomial.derivative
      (q.map (algebraMap k (RatFunc k)) - Polynomial.C RatFunc.X)) ≠ 0 := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_map,
      Polynomial.aeval_map_algebraMap]
    exact fun h ↦ transcendental_of_aeval_eq hq ⟨_, hd, h⟩
  exact (finiteDimensional_and_isSeparable_of_aeval_derivative_ne_zero
    (IntermediateField.adjoin_eq_top_of_adjoin_eq_top k hx)
    (map_sub_C_ne_zero_and_aeval_eq_zero hq).2 hd').2
end Polynomial
noncomputable def Transcendental.algHomAdjoin (hx : Transcendental k x) {E : Type*}
    [Field E] [Algebra k E] {z : E} (hz : Transcendental k z) : k⟮x⟯ →ₐ[k] E :=
  (IntermediateField.val _).comp ((RatFunc.algEquivOfTranscendental z hz).toAlgHom.comp
    (RatFunc.algEquivOfTranscendental x hx).symm.toAlgHom)
@[simp]
theorem Transcendental.algHomAdjoin_gen (hx : Transcendental k x) {E : Type*} [Field E]
    [Algebra k E] {z : E} (hz : Transcendental k z) :
    hx.algHomAdjoin hz (IntermediateField.AdjoinSimple.gen k x) = z := by
  simp [Transcendental.algHomAdjoin]
theorem Transcendental.isIntegrallyClosedIn_adjoin (hx : Transcendental k x) :
    IsIntegrallyClosedIn k k⟮x⟯ :=
  (RatFunc.algEquivOfTranscendental x hx).isIntegrallyClosedIn.mp isIntegrallyClosedIn_ratFunc
open scoped RatFunc in
theorem TauCeti.ratFuncAlgebraOfTranscendental_eq_liftAlgebra [Algebra k[X] F] [IsScalarTower k k[X] F]
    [FaithfulSMul k[X] F] (hx : Transcendental k x) (hX : algebraMap k[X] F Polynomial.X = x) :
    ratFuncAlgebraOfTranscendental hx = RatFunc.liftAlgebra k F := by
  subst hX
  refine Algebra.algebra_ext _ _ fun r ↦ ?_
  have h := IsLocalization.ringHom_ext (nonZeroDivisors k[X])
    (j := @algebraMap (RatFunc k) F _ _ (ratFuncAlgebraOfTranscendental hx))
    (k := @algebraMap (RatFunc k) F _ _ (RatFunc.liftAlgebra k F)) <| RingHom.ext fun p ↦ by
      simp only [RingHom.comp_apply, algebraMap_ratFuncAlgebraOfTranscendental_apply,
        RatFunc.algEquivOfTranscendental_algebraMap,
        IntermediateField.AdjoinSimple.coe_aeval_gen_apply,
        ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) F]
      rw [← IsScalarTower.coe_toAlgHom' k k[X] F, Polynomial.aeval_algHom_apply,
        Polynomial.aeval_X_left_apply]
  exact congrArg (· r) h
end
end
end
end

-- TauCeti.FieldTheory.FunctionField.ConstantField
section
section
noncomputable section
open IntermediateField Polynomial
namespace TauCeti
open scoped RatFunc
universe u v
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
namespace IsFunctionField
theorem finiteDimensional_of_isAlgebraic (hF : IsFunctionField k F) (E : Type*) [Field E]
    [Algebra k E] [Algebra E F] [IsScalarTower k E F] [Algebra.IsAlgebraic k E] :
    FiniteDimensional k E := by
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  let : Algebra k[X] F := (Polynomial.aeval x).toRingHom.toAlgebra
  have : IsScalarTower k k[X] F := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : FaithfulSMul k[X] F :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 hx)
  let : Algebra E[X] F := (Polynomial.aeval x (R := E)).toRingHom.toAlgebra
  have : FaithfulSMul E[X] F :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (transcendental_iff_injective.1 (hx.extendScalars (S := E)))
  let : Algebra k[X] E[X] := Polynomial.algebra k E
  have : IsScalarTower k[X] E[X] F := .of_algebraMap_eq fun p ↦
    (Polynomial.aeval_map_algebraMap E x p).symm
  have : FunctionField k F := isFunctionField_iff_functionField.1 hF
  exact FunctionField.finiteDimensional_of_constantExtension F
theorem finiteDimensional_algebraicClosure (hF : IsFunctionField k F) :
    FiniteDimensional k (algebraicClosure k F) :=
  hF.finiteDimensional_of_isAlgebraic _
end IsFunctionField
theorem algebraicClosure_eq_bot_iff_isIntegrallyClosedIn :
    algebraicClosure k F = ⊥ ↔ IsIntegrallyClosedIn k F := by
  rw [← IsIntegrallyClosedIn.integralClosure_eq_bot_iff F (algebraMap k F).injective,
    ← algebraicClosure_toSubalgebra, ← IntermediateField.bot_toSubalgebra,
    IntermediateField.toSubalgebra_inj]
theorem isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one :
    IsIntegrallyClosedIn k F ↔ Module.finrank k (algebraicClosure k F) = 1 := by
  rw [IntermediateField.finrank_eq_one_iff, algebraicClosure_eq_bot_iff_isIntegrallyClosedIn]
instance isIntegrallyClosedIn_algebraicClosure :
    IsIntegrallyClosedIn (algebraicClosure k F) F :=
  IsIntegrallyClosedIn.of_isIntegralClosure (R := k)
theorem IsFunctionField.constantClosure (hF : IsFunctionField k F) :
    IsFunctionField (algebraicClosure k F) F :=
  hF.of_isAlgebraic
theorem IsFunctionField.exists_intermediateField_isIntegrallyClosedIn (hF : IsFunctionField k F) :
    ∃ k' : IntermediateField k F,
      FiniteDimensional k k' ∧ IsFunctionField k' F ∧ IsIntegrallyClosedIn k' F :=
  ⟨algebraicClosure k F, hF.finiteDimensional_algebraicClosure, hF.constantClosure,
    inferInstance⟩
section IntermediateBase
variable {k' : Type*} [Field k'] [Algebra k k'] [Algebra k' F] [IsScalarTower k k' F]
theorem IsFunctionField.finiteDimensional_base (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F) : FiniteDimensional k k' :=
  have := hF.isAlgebraic_base hF'
  hF.finiteDimensional_of_isAlgebraic k'
theorem IsFunctionField.algebraicClosure_eq_restrictScalars_bot (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F) :
    algebraicClosure k F = (⊥ : IntermediateField k' F).restrictScalars k := by
  have := hF.isAlgebraic_base hF'
  rw [algebraicClosure.eq_restrictScalars_of_isAlgebraic k k' F,
    algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.2 hex]
theorem IsFunctionField.isAlgebraic_iff_mem_range_algebraMap (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F) {x : F} :
    IsAlgebraic k x ↔ x ∈ Set.range (algebraMap k' F) := by
  rw [← mem_algebraicClosure_iff, hF.algebraicClosure_eq_restrictScalars_bot hF' hex,
    IntermediateField.mem_restrictScalars, IntermediateField.mem_bot]
end IntermediateBase
section Extension
variable {k' F' : Type*} [Field k'] [Field F'] [Algebra k k'] [Algebra k' F'] [Algebra F F']
variable [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
section IsAlgebraic
variable [Algebra.IsAlgebraic F F']
theorem IsFunctionField.isAlgebraic_algebraMap_iff_isAlgebraic (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') {a : F} :
    IsAlgebraic k' (algebraMap F F' a) ↔ IsAlgebraic k a := by
  have := hF.isAlgebraic_baseExtension hF'
  rw [← mem_algebraicClosure_iff, ← IntermediateField.mem_restrictScalars (K := k),
    ← algebraicClosure.eq_restrictScalars_of_isAlgebraic k k' F',
    mem_algebraicClosure_iff]
  exact isAlgebraic_algebraMap_iff (FaithfulSMul.algebraMap_injective F F')
theorem IsFunctionField.algebraMap_mem_range_algebraMap_iff (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (hk : IsIntegrallyClosedIn k F)
    (hk' : IsIntegrallyClosedIn k' F') {a : F} :
    algebraMap F F' a ∈ Set.range (algebraMap k' F') ↔ a ∈ Set.range (algebraMap k F) := by
  rw [← IntermediateField.mem_bot (F := k'), ← IntermediateField.mem_bot (F := k),
    ← algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.2 hk',
    ← algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.2 hk]
  simp only [mem_algebraicClosure_iff]
  exact hF.isAlgebraic_algebraMap_iff_isAlgebraic hF'
end IsAlgebraic
theorem IsFunctionField.finiteDimensional_baseExtension [FiniteDimensional F F']
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') : FiniteDimensional k k' :=
  (hF.finite_extension (E := F')).finiteDimensional_base hF'
end Extension
theorem algebraicClosure_ratFunc (K : Type*) [Field K] :
    algebraicClosure K (RatFunc K) = ⊥ :=
  algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.2 isIntegrallyClosedIn_ratFunc
end TauCeti
end
end
end
