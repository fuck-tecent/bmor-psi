import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Ideal.Span
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Filter.Cofinite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T38

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Copyright (c) 2026 Tau Ceti. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic
section
namespace TauCeti.Isogeny
variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F)
noncomputable def frobeniusPullback : CoordinatePullback W W :=
  letI := Fintype.ofFinite F
  (IsScalarTower.toAlgHom F W.CoordinateRing W.FunctionField).comp
    (FiniteField.frobeniusAlgHom F W.CoordinateRing)
@[simp]
theorem frobeniusPullback_apply (x : W.CoordinateRing) :
    frobeniusPullback W x = algebraMap W.CoordinateRing W.FunctionField (x ^ Nat.card F) := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, frobeniusPullback]
  simp only [AlgHom.comp_apply, FiniteField.coe_frobeniusAlgHom, IsScalarTower.toAlgHom_apply]
theorem mapsInfinity_frobeniusPullback : (frobeniusPullback W).MapsInfinity := by
  refine CoordinatePullback.mapsInfinity_of_pow (F := F) (n := Nat.card F)
    (frobeniusPullback W) Nat.card_pos fun x ↦ ?_
  exact ⟨x, by rw [frobeniusPullback_apply, map_pow]⟩
noncomputable def frobeniusIsogeny : Isogeny W W where
  pullback := frobeniusPullback W
  mapsInfinity := mapsInfinity_frobeniusPullback W
@[simp]
theorem frobeniusIsogeny_pullback : (frobeniusIsogeny W).pullback = frobeniusPullback W := (rfl)
theorem fieldPullback_frobeniusIsogeny :
    letI := Fintype.ofFinite F
    (frobeniusIsogeny W).fieldPullback = FiniteField.frobeniusAlgHom F W.FunctionField := by
  let _ := Fintype.ofFinite F
  refine ((frobeniusIsogeny W).fieldPullback_unique _ fun x ↦ ?_).symm
  simp only [FiniteField.coe_frobeniusAlgHom, frobeniusIsogeny_pullback, frobeniusPullback_apply,
    Nat.card_eq_fintype_card, map_pow]
@[simp]
theorem fieldPullback_frobeniusIsogeny_apply (x : W.FunctionField) :
    (frobeniusIsogeny W).fieldPullback x = x ^ Nat.card F := by
  let _ := Fintype.ofFinite F
  rw [fieldPullback_frobeniusIsogeny W, FiniteField.coe_frobeniusAlgHom,
    Nat.card_eq_fintype_card]
instance isPurelyInseparable_frobeniusIsogeny :
    IsPurelyInseparable (frobeniusIsogeny W).fieldPullback.fieldRange W.FunctionField := by
  let _ := Fintype.ofFinite F
  rw [fieldPullback_frobeniusIsogeny W]
  exact TauCeti.FiniteField.isPurelyInseparable_fieldRange_frobeniusAlgHom
@[simp]
theorem degree_frobeniusIsogeny : (frobeniusIsogeny W).degree = Nat.card F := by
  let _ := Fintype.ofFinite F
  rw [degree_def, fieldPullback_frobeniusIsogeny W]
  exact WeierstrassCurve.Affine.finrank_fieldRange_frobeniusAlgHom W
@[simp]
theorem frobeniusIsogeny_ne_id : frobeniusIsogeny W ≠ id W := fun h ↦ by
  have hdeg := congrArg degree h
  rw [degree_frobeniusIsogeny, degree_id] at hdeg
  exact (Finite.one_lt_card (α := F)).ne' hdeg
theorem separableDegree_frobeniusIsogeny : (frobeniusIsogeny W).separableDegree = 1 :=
  separableDegree_eq_one_of_isPurelyInseparable (frobeniusIsogeny W)
theorem inseparableDegree_frobeniusIsogeny :
    (frobeniusIsogeny W).inseparableDegree = Nat.card F := by
  rw [inseparableDegree_eq_degree_of_isPurelyInseparable, degree_frobeniusIsogeny]
theorem comp_fieldPullback_frobeniusIsogeny {W₁ W₂ : WeierstrassCurve.Affine F}
    (σ : W₁.FunctionField →ₐ[F] W₂.FunctionField) :
    σ.comp (frobeniusIsogeny W₁).fieldPullback = (frobeniusIsogeny W₂).fieldPullback.comp σ :=
  AlgHom.ext fun z ↦ by
    simp only [AlgHom.comp_apply, fieldPullback_frobeniusIsogeny_apply, map_pow]
end TauCeti.Isogeny
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.BaseChange
section
section
open WeierstrassCurve WeierstrassCurve.Affine
namespace TauCeti.Isogeny
variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] (W : WeierstrassCurve.Affine F)
variable (K) in
noncomputable def baseChangeFrobenius : Isogeny (W⁄K).toAffine (W⁄K).toAffine :=
  (frobeniusIsogeny W).map (algebraMap F K)
theorem baseChangeFrobenius_def :
    baseChangeFrobenius K W = (frobeniusIsogeny W).map (algebraMap F K) := (rfl)
@[simp]
theorem baseChangeFrobenius_pullback :
    (baseChangeFrobenius K W).pullback = (frobeniusPullback W).map (algebraMap F K) := by
  rw [baseChangeFrobenius, map_pullback, frobeniusIsogeny_pullback]
theorem fieldPullback_baseChangeFrobenius_map (z : W.FunctionField) :
    (baseChangeFrobenius K W).fieldPullback (FunctionField.map W (algebraMap F K) z) =
      FunctionField.map W (algebraMap F K) z ^ Nat.card F := by
  refine (map_fieldPullback_map (frobeniusIsogeny W) (algebraMap F K) z).trans ?_
  rw [fieldPullback_frobeniusIsogeny_apply, map_pow]
@[simp]
theorem fieldPullback_baseChangeFrobenius_genericX :
    (baseChangeFrobenius K W).fieldPullback (genericX (W⁄K).toAffine) =
      genericX (W⁄K).toAffine ^ Nat.card F :=
  FunctionField.map_genericX W (algebraMap F K) ▸ fieldPullback_baseChangeFrobenius_map W _
@[simp]
theorem fieldPullback_baseChangeFrobenius_genericY :
    (baseChangeFrobenius K W).fieldPullback (genericY (W⁄K).toAffine) =
      genericY (W⁄K).toAffine ^ Nat.card F :=
  FunctionField.map_genericY W (algebraMap F K) ▸ fieldPullback_baseChangeFrobenius_map W _
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Composition
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [Finite F]
  {W : WeierstrassCurve.Affine F} [W.IsElliptic] {W₁ W₂ : WeierstrassCurve.Affine F}
theorem frobeniusIsogeny_comp (φ : Isogeny W₁ W₂) :
    (frobeniusIsogeny W₂).comp φ = φ.comp (frobeniusIsogeny W₁) := by
  apply Isogeny.ext
  apply AlgHom.ext
  intro x
  have h := congrArg
    (fun σ : W₂.FunctionField →ₐ[F] W₁.FunctionField ↦
      σ (algebraMap W₂.CoordinateRing W₂.FunctionField x))
    (comp_fieldPullback_frobeniusIsogeny φ.fieldPullback)
  simpa only [comp_pullback, AlgHom.comp_apply, fieldPullback_algebraMap] using h
namespace Hom
theorem frobenius_comp (f : Hom W₁ W₂) :
    (ofIsogeny (frobeniusIsogeny W₂)).comp f =
      f.comp (ofIsogeny (frobeniusIsogeny W₁)) := by
  rcases f.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
  · simp
  · rw [ofIsogeny_comp_ofIsogeny, ofIsogeny_comp_ofIsogeny, frobeniusIsogeny_comp]
theorem frobenius_pow_comp (f : Hom W₁ W₂) (n : ℕ) :
    (ofIsogeny (frobeniusIsogeny W₂) ^ n).comp f =
      f.comp (ofIsogeny (frobeniusIsogeny W₁) ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_def, one_def, id_comp, comp_id]
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_def, mul_def, comp_assoc, frobenius_comp, ← comp_assoc, ih,
      comp_assoc]
variable [W₂.IsElliptic]
@[simp]
theorem frobenius_comp_add (f g : Hom W₁ W₂) :
    (ofIsogeny (frobeniusIsogeny W₂)).comp (f + g) =
      (ofIsogeny (frobeniusIsogeny W₂)).comp f +
        (ofIsogeny (frobeniusIsogeny W₂)).comp g := by
  rw [frobenius_comp, add_comp, ← frobenius_comp, ← frobenius_comp]
theorem frobenius_comp_injective :
    Function.Injective fun f : Hom W₁ W ↦ (ofIsogeny (frobeniusIsogeny W)).comp f :=
  (injective_iff_map_eq_zero (AddMonoidHom.mk'
    (fun f : Hom W₁ W ↦ (ofIsogeny (frobeniusIsogeny W)).comp f) frobenius_comp_add)).2 fun _ hf ↦
    (comp_eq_zero_iff.1 hf).resolve_left (ofIsogeny_ne_zero _)
@[simp]
theorem frobenius_comp_inj {f g : Hom W₁ W} :
    (ofIsogeny (frobeniusIsogeny W)).comp f = (ofIsogeny (frobeniusIsogeny W)).comp g ↔ f = g :=
  frobenius_comp_injective.eq_iff
end Hom
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Dual
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
theorem fieldRange_mulByIntIsogenyOfNeZero_card_le_fieldRange_frobeniusIsogeny :
    (mulByIntIsogenyOfNeZero W (n := Nat.card F)
        (mod_cast Nat.card_pos.ne')).fieldPullback.fieldRange ≤
      (frobeniusIsogeny W).fieldPullback.fieldRange := by
  let _ := Fintype.ofFinite F
  obtain ⟨f, hp, hq⟩ := FiniteField.card F (ringChar F)
  have := Fact.mk hp
  set p := ringChar F
  rw [← Nat.card_eq_fintype_card] at hq
  have hdvd : p ^ (f : ℕ) ∣ (mulByIntIsogenyOfNeZero W (n := Nat.card F)
      (mod_cast Nat.card_pos.ne')).inseparableDegree := by
    have e : mulByIntIsogenyOfNeZero W (n := Nat.card F) (mod_cast Nat.card_pos.ne') =
        mulByIntIsogenyOfNeZero W (pow_ne_zero (f : ℕ) (Nat.cast_ne_zero.2 hp.ne_zero)) :=
      (mulByIntIsogeny_inj W _ _).2 (by rw [hq, Nat.cast_pow])
    have := ExpChar.prime (R := F) hp
    rw [e]
    exact pow_dvd_inseparableDegree_mulByIntIsogenyOfNeZero_pow W p f
  calc (mulByIntIsogenyOfNeZero W (n := Nat.card F)
        (mod_cast Nat.card_pos.ne')).fieldPullback.fieldRange
      ≤ (iterateRelativeFrobeniusIsogeny p W f).fieldPullback.fieldRange :=
        (fieldRange_le_fieldRange_iterateRelativeFrobeniusIsogeny_iff p _).2 hdvd
    _ ≤ (frobeniusIsogeny W).fieldPullback.fieldRange :=
        (fieldRange_iterateRelativeFrobeniusIsogeny_le_iff p W f).2 fun z ↦
          AlgHom.mem_fieldRange.2 ⟨z, by rw [fieldPullback_frobeniusIsogeny_apply, hq]⟩
theorem existsUnique_comp_frobeniusIsogeny_eq_mulByIntIsogenyOfNeZero :
    ∃! χ : Isogeny W W, χ.comp (frobeniusIsogeny W) =
      mulByIntIsogenyOfNeZero W (n := Nat.card F) (mod_cast Nat.card_pos.ne') :=
  (existsUnique_comp_eq_iff_fieldRange_le _ _).2
    (fieldRange_mulByIntIsogenyOfNeZero_card_le_fieldRange_frobeniusIsogeny W)
noncomputable def dualFrobeniusIsogeny : Isogeny W W :=
  (existsUnique_comp_frobeniusIsogeny_eq_mulByIntIsogenyOfNeZero W).exists.choose
@[simp]
theorem dualFrobeniusIsogeny_comp_frobeniusIsogeny :
    (dualFrobeniusIsogeny W).comp (frobeniusIsogeny W) =
      mulByIntIsogenyOfNeZero W (n := Nat.card F) (mod_cast Nat.card_pos.ne') :=
  (existsUnique_comp_frobeniusIsogeny_eq_mulByIntIsogenyOfNeZero W).exists.choose_spec
theorem eq_dualFrobeniusIsogeny_iff_comp_eq {χ : Isogeny W W} :
    χ = dualFrobeniusIsogeny W ↔ χ.comp (frobeniusIsogeny W) =
      mulByIntIsogenyOfNeZero W (n := Nat.card F) (mod_cast Nat.card_pos.ne') :=
  ⟨fun h ↦ h ▸ dualFrobeniusIsogeny_comp_frobeniusIsogeny W, fun h ↦
    comp_right_injective _ (h.trans (dualFrobeniusIsogeny_comp_frobeniusIsogeny W).symm)⟩
@[simp]
theorem dual_frobeniusIsogeny : (frobeniusIsogeny W).dual = dualFrobeniusIsogeny W :=
  (eq_dualFrobeniusIsogeny_iff_comp_eq W).2 <| by
    rw [dual_comp, mulByIntIsogeny_inj, degree_frobeniusIsogeny]
@[simp]
theorem degree_dualFrobeniusIsogeny : (dualFrobeniusIsogeny W).degree = Nat.card F := by
  rw [← degree_frobeniusIsogeny W]
  refine degree_eq_of_comp_eq_mulByIntIsogenyOfNeZero_degree (hn := ?_) ?_
  · exact_mod_cast (frobeniusIsogeny W).degree_ne_zero
  · simpa only [degree_frobeniusIsogeny] using dualFrobeniusIsogeny_comp_frobeniusIsogeny W
theorem separableDegree_dualFrobeniusIsogeny :
    (dualFrobeniusIsogeny W).separableDegree = (mulByIntIsogenyOfNeZero W (n := Nat.card F)
      (mod_cast Nat.card_pos.ne')).separableDegree := by
  rw [← dualFrobeniusIsogeny_comp_frobeniusIsogeny, separableDegree_comp,
    separableDegree_frobeniusIsogeny, mul_one]
@[simp]
theorem frobeniusIsogeny_comp_dualFrobeniusIsogeny :
    (frobeniusIsogeny W).comp (dualFrobeniusIsogeny W) =
      mulByIntIsogenyOfNeZero W (n := Nat.card F) (mod_cast Nat.card_pos.ne') :=
  comp_right_inj.mp <| by
    rw [comp_assoc, dualFrobeniusIsogeny_comp_frobeniusIsogeny, frobeniusIsogeny_comp]
theorem ofIsogeny_dualFrobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny :
    (Hom.ofIsogeny (dualFrobeniusIsogeny W)).comp (Hom.ofIsogeny (frobeniusIsogeny W)) =
      Nat.card F • Hom.id W := by
  rw [Hom.ofIsogeny_comp_ofIsogeny, dualFrobeniusIsogeny_comp_frobeniusIsogeny,
    ofIsogeny_mulByIntIsogeny, natCast_zsmul]
theorem ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_dualFrobeniusIsogeny :
    (Hom.ofIsogeny (frobeniusIsogeny W)).comp (Hom.ofIsogeny (dualFrobeniusIsogeny W)) =
      Nat.card F • Hom.id W := by
  rw [Hom.ofIsogeny_comp_ofIsogeny, frobeniusIsogeny_comp_dualFrobeniusIsogeny,
    ofIsogeny_mulByIntIsogeny, natCast_zsmul]
@[simp]
theorem pointMap_dualFrobeniusIsogeny_pointMap_frobeniusIsogeny [DecidableEq F] (P : W.Point) :
    (Hom.ofIsogeny (dualFrobeniusIsogeny W)).pointMap
        ((Hom.ofIsogeny (frobeniusIsogeny W)).pointMap P) = Nat.card F • P := by
  rw [← Hom.comp_pointMap, ofIsogeny_dualFrobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny,
    Hom.nsmul_pointMap, Hom.id_pointMap]
@[simp]
theorem pointMap_frobeniusIsogeny_pointMap_dualFrobeniusIsogeny [DecidableEq F] (P : W.Point) :
    (Hom.ofIsogeny (frobeniusIsogeny W)).pointMap
        ((Hom.ofIsogeny (dualFrobeniusIsogeny W)).pointMap P) = Nat.card F • P := by
  rw [← Hom.comp_pointMap, ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_dualFrobeniusIsogeny,
    Hom.nsmul_pointMap, Hom.id_pointMap]
namespace Hom
variable {W} {W₁ : WeierstrassCurve.Affine F}
@[simp]
theorem dualFrobenius_comp_add (f g : Hom W₁ W) :
    (ofIsogeny (dualFrobeniusIsogeny W)).comp (f + g) =
      (ofIsogeny (dualFrobeniusIsogeny W)).comp f +
        (ofIsogeny (dualFrobeniusIsogeny W)).comp g := by
  refine frobenius_comp_injective ?_
  simp only [frobenius_comp_add, ← Hom.comp_assoc,
    ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_dualFrobeniusIsogeny, nsmul_comp, id_comp, smul_add]
@[simp]
theorem dualFrobenius_comp_sub (f g : Hom W₁ W) :
    (ofIsogeny (dualFrobeniusIsogeny W)).comp (f - g) =
      (ofIsogeny (dualFrobeniusIsogeny W)).comp f -
        (ofIsogeny (dualFrobeniusIsogeny W)).comp g :=
  (AddMonoidHom.mk' (fun f : Hom W₁ W ↦ (ofIsogeny (dualFrobeniusIsogeny W)).comp f)
    dualFrobenius_comp_add).map_sub f g
@[simp]
theorem dualFrobenius_comp_zsmul (n : ℤ) (f : Hom W₁ W) :
    (ofIsogeny (dualFrobeniusIsogeny W)).comp (n • f) =
      n • (ofIsogeny (dualFrobeniusIsogeny W)).comp f :=
  (AddMonoidHom.mk' (fun f : Hom W₁ W ↦ (ofIsogeny (dualFrobeniusIsogeny W)).comp f)
    dualFrobenius_comp_add).map_zsmul n f
end Hom
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
section
section
section
namespace TauCeti
end TauCeti
open TauCeti
variable {F : Type*} [Field F] (W : WeierstrassCurve F)
noncomputable def WeierstrassCurve.pointCount : ℕ :=
  Nat.card {p : F × F // W.toAffine.Equation p.1 p.2} + 1
@[simp]
theorem WeierstrassCurve.pointCount_def :
    W.pointCount = Nat.card {p : F × F // W.toAffine.Equation p.1 p.2} + 1 := (rfl)
theorem WeierstrassCurve.pointCount_eq_card_point
    [Finite {p : F × F // W.toAffine.Equation p.1 p.2}] [W.IsElliptic] :
    W.pointCount = Nat.card W.toAffine.Point := by
  rw [WeierstrassCurve.pointCount_def, Nat.card_congr W.toAffine.pointEquiv]
  exact Finite.card_option.symm
noncomputable def WeierstrassCurve.frobeniusTrace [Finite F] : ℤ :=
  have : Fintype F := Fintype.ofFinite F
  (Fintype.card F : ℤ) + 1 - W.pointCount
@[simp]
theorem WeierstrassCurve.frobeniusTrace_def [Finite F] :
    W.frobeniusTrace = (Nat.card F : ℤ) + 1 - W.pointCount := by
  simp only [WeierstrassCurve.frobeniusTrace, @Nat.card_eq_fintype_card F (Fintype.ofFinite F)]
theorem WeierstrassCurve.frobeniusTrace_eq_card_point [Finite F] [W.IsElliptic] :
    W.frobeniusTrace = (Nat.card F : ℤ) + 1 - Nat.card W.toAffine.Point := by
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_eq_card_point]
@[simp]
theorem WeierstrassCurve.variableChange_pointCount (C : WeierstrassCurve.VariableChange F) :
    (C • W).pointCount = W.pointCount := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  let e : F × F ≃ F × F :=
    { toFun p := ((C.u : F) ^ 2 * p.1 + C.r, (C.u : F) ^ 3 * p.2 + (C.u : F) ^ 2 * C.s * p.1 + C.t)
      invFun q := (((C.u : F) ^ 2)⁻¹ * (q.1 - C.r),
        ((C.u : F) ^ 3)⁻¹ * (q.2 - C.s * (q.1 - C.r) - C.t))
      left_inv p := by ext <;> field_simp <;> ring
      right_inv q := by ext <;> field_simp <;> ring }
  rw [WeierstrassCurve.pointCount_def, WeierstrassCurve.pointCount_def,
    Nat.card_congr (e.subtypeEquiv (q := fun p : F × F ↦ W.toAffine.Equation p.1 p.2) fun p ↦
      (WeierstrassCurve.Affine.variableChange_equation W C p.1 p.2).symm)]
@[simp]
theorem WeierstrassCurve.variableChange_frobeniusTrace [Finite F]
    (C : WeierstrassCurve.VariableChange F) :
    (C • W).frobeniusTrace = W.frobeniusTrace := by
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.frobeniusTrace_def,
    WeierstrassCurve.variableChange_pointCount]
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Differential
section
section
open WeierstrassCurve.Affine
namespace TauCeti.Isogeny
variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F)
@[simp]
theorem pullbackDifferential_frobeniusIsogeny : (frobeniusIsogeny W).pullbackDifferential = 0 := by
  have hq : ((Nat.card F : ℕ) : W.FunctionField) = 0 := by
    have := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card, ← map_natCast (algebraMap F W.FunctionField),
      FiniteField.cast_card_eq_zero, map_zero]
  refine LinearMap.ext fun η ↦ ?_
  have hη : η ∈ Submodule.span W.FunctionField
      (Set.range (KaehlerDifferential.D F W.FunctionField)) := by
    rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top
  induction hη using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f, rfl⟩ := h
    rw [pullbackDifferential_D, fieldPullback_frobeniusIsogeny_apply, Derivation.leibniz_pow,
      ← Nat.cast_smul_eq_nsmul W.FunctionField, hq, zero_smul, LinearMap.zero_apply]
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c _ _ h => simp only [pullbackDifferential_smul, h, LinearMap.zero_apply, smul_zero]
variable {K : Type*} [Field K] [Algebra F K]
@[simp]
theorem pullbackDifferential_baseChangeFrobenius_invariantDifferential :
    (baseChangeFrobenius K W).pullbackDifferential
      (invariantDifferential (W⁄K).toAffine) = 0 := by
  rw [baseChangeFrobenius_def]
  change ((frobeniusIsogeny W).map (algebraMap F K)).pullbackDifferential
    (invariantDifferential (W.map (algebraMap F K))) = 0
  simpa only [pullbackDifferential_frobeniusIsogeny, LinearMap.zero_apply, map_zero] using
    (mapDifferential_pullback_invariantDifferential (frobeniusIsogeny W) (algebraMap F K)).symm
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Reduction
section
section
open WeierstrassCurve WeierstrassCurve.Affine
namespace TauCeti.Isogeny
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K] [DecidableEq K]
  (W : WeierstrassCurve.Affine F) [W.IsElliptic]
theorem reductionOfDegreeEqOne_tautologicalPoint_baseChangeFrobenius
    (P : (W⁄K).toAffine.Point) :
    reductionOfDegreeEqOne (W⁄K).toAffine ((W⁄K).toAffine.pointEquivDegreeOnePlace P).2
        (baseChangeFrobenius K W).pullback.tautologicalPoint =
      Point.equivBaseChangeSelf _ (Point.map (FiniteField.frobeniusAlgHom F K) P) := by
  have hq : Nat.card F ≠ 0 := Nat.card_pos.ne'
  rw [reductionOfDegreeEqOne_eq_iff, tautologicalPoint_eq_map_genericPoint, genericPoint_eq_some,
    Point.map_some]
  rcases P with _ | ⟨a, b, h⟩
  · rw [coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def, map_zero, map_zero, map_zero,
      sub_zero, mem_polePoints_iff, Point.xCoord_some]
    refine Or.inr ?_
    rw [fieldPullback_baseChangeFrobenius_genericX, map_pow, Place.valuation_infinity,
      genericX_eq_algebraMap]
    exact one_lt_pow₀ (one_lt_infinityPlace_X _) hq
  · have hQ : (W⁄K).toAffine.Nonsingular (FiniteField.frobeniusAlgHom F K a)
        (FiniteField.frobeniusAlgHom F K b) :=
      (W.baseChange_nonsingular (FiniteField.frobeniusAlgHom F K).injective a b).mpr h
    have hc (c : K) :
        algebraMap K (W⁄K).toAffine.FunctionField (FiniteField.frobeniusAlgHom F K c) =
          algebraMap K _ c ^ Nat.card F := by
      rw [FiniteField.coe_frobeniusAlgHom, map_pow, Nat.card_eq_fintype_card]
    let _ : Algebra F (W⁄K).toAffine.FunctionField :=
      ((algebraMap K (W⁄K).toAffine.FunctionField).comp (algebraMap F K)).toAlgebra
    have hsub := TauCeti.FiniteField.sub_pow_natCard F (W⁄K).toAffine.FunctionField
    rw [Point.map_some, Point.equivBaseChangeSelf_some _ hQ,
      some_sub_baseChange_mem_polePoints_iff, coe_pointEquivDegreeOnePlace_some,
      fieldPullback_baseChangeFrobenius_genericX, fieldPullback_baseChangeFrobenius_genericY, hc,
      hc, ← hsub, ← hsub, map_pow, map_pow]
    exact ⟨pow_lt_one₀ zero_le (valuation_pointPlace_genericX_sub_lt_one _ h.1) hq,
      pow_lt_one₀ zero_le (valuation_pointPlace_genericY_sub_lt_one _ h.1) hq⟩
end TauCeti.Isogeny
end
end

-- TauCeti.Data.ZMod.Torsion
section
section
theorem ZMod.cast_eq_zero_of_natCast_mul_eq_zero {p : ℕ} [NeZero p] {u : ZMod (p ^ 2)}
    (hu : (p : ZMod (p ^ 2)) * u = 0) : (ZMod.cast u : ZMod p) = 0 := by
  rw [← ZMod.natCast_zmod_val u, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hu
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (NeZero.ne p))).mp (by rwa [← sq])
theorem ZMod.exists_eq_pow_mul_of_zsmul_eq_zero {p n : ℕ} [NeZero p] {x : ZMod (p ^ (n + 1))}
    (hx : (p : ℤ) • x = 0) : ∃ t : ℤ, x = (((p : ℤ) ^ n * t : ℤ) : ZMod (p ^ (n + 1))) := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
  rw [zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, pow_succ,
    mul_comm ((p : ℤ) ^ n)] at hx
  obtain ⟨t, rfl⟩ := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast NeZero.ne p) hx
  exact ⟨t, rfl⟩
namespace TauCeti
private def zmodTorsionByEquivHom (p k : ℕ) :
    ZMod p →+ AddSubgroup.torsionBy (ZMod (p ^ (k + 1))) (p : ℤ) := by
  let P : AddSubgroup.torsionBy (ZMod (p ^ (k + 1))) (p : ℤ) :=
    ⟨(p ^ k : ZMod (p ^ (k + 1))), AddSubgroup.torsionBy.nsmul_iff.2 (by
      simp only [nsmul_eq_mul]
      rw [mul_comm, ← pow_succ, ← Nat.cast_pow, ZMod.natCast_self])⟩
  exact ZMod.lift p ⟨zmultiplesHom _ P, by
    exact (zmultiplesHom_apply _ P (p : ℤ)).trans <|
      (natCast_zsmul P p).trans (AddSubgroup.torsionBy.nsmul P)⟩
private theorem zmodTorsionByEquivHom_apply_coe (p k : ℕ) [NeZero p] (x : ZMod p) :
    ((zmodTorsionByEquivHom p k x :
      AddSubgroup.torsionBy (ZMod (p ^ (k + 1))) (p : ℤ)) : ZMod (p ^ (k + 1))) =
      (x.val * p ^ k : ℕ) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  unfold zmodTorsionByEquivHom
  dsimp only
  conv_lhs => rw [← Int.cast_natCast x.val]
  rw [ZMod.lift_coe]
  simp [zmultiplesHom_apply]
private theorem natCast_val_div_pow_mul_pow (p k : ℕ) [NeZero p]
    (y : AddSubgroup.torsionBy (ZMod (p ^ (k + 1))) (p : ℤ)) :
    (((((y.1.val / p ^ k : ℕ) : ZMod p).val * p ^ k : ℕ)) : ZMod (p ^ (k + 1))) = y.1 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hy : ((p : ℤ) : ZMod (p ^ (k + 1))) * y.1 = 0 := by
    simpa only [Int.cast_smul_eq_zsmul, zsmul_eq_mul] using
      (Submodule.mem_torsionBy_iff _ _).mp y.2
  rw [← ZMod.natCast_zmod_val y.1] at hy
  simp only [Int.cast_natCast] at hy
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hy
  have hy' : p * p ^ k ∣ p * y.1.val := by
    simpa only [pow_succ, mul_comm (p ^ k)] using hy
  have hdiv : p ^ k ∣ y.1.val := (Nat.mul_dvd_mul_iff_left hp).mp hy'
  have hlt : y.1.val / p ^ k < p := by
    apply (Nat.div_lt_iff_lt_mul (pow_pos hp k)).2
    simpa only [pow_succ, mul_comm] using y.1.val_lt
  rw [ZMod.val_natCast_of_lt hlt, Nat.div_mul_cancel hdiv, ZMod.natCast_zmod_val]
noncomputable def zmodTorsionByEquiv (p k : ℕ) [NeZero p] :
    ZMod p ≃+ AddSubgroup.torsionBy (ZMod (p ^ (k + 1))) (p : ℤ) := by
  let f := zmodTorsionByEquivHom p k
  have hf_inj : Function.Injective f := by
    dsimp only [f, zmodTorsionByEquivHom]
    rw [ZMod.lift_injective]
    intro m hm
    have hm' : ((m * (p : ℤ) ^ k : ℤ) : ZMod (p ^ (k + 1))) = 0 := by
      simpa [zmodTorsionByEquivHom, ZMod.lift_coe, zmultiplesHom_apply, mul_comm] using
        congrArg Subtype.val hm
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hm'
    have hp0 : (p : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne p)
    have hm'' : (p : ℤ) ^ k * p ∣ (p : ℤ) ^ k * m := by
      simpa [pow_succ, mul_comm] using hm'
    have hpm : (p : ℤ) ∣ m := by
      exact (mul_dvd_mul_iff_left hp0).mp hm''
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).2 hpm
  have hf_surj : Function.Surjective f := by
    intro x
    refine ⟨(((x.1.val / p ^ k : ℕ) : ℤ) : ZMod p), Subtype.ext ?_⟩
    dsimp only [f]
    simp only [Int.cast_natCast]
    rw [zmodTorsionByEquivHom_apply_coe, natCast_val_div_pow_mul_pow]
  exact AddEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
@[simp]
theorem zmodTorsionByEquiv_apply_coe (p k : ℕ) [NeZero p] (x : ZMod p) :
    ((zmodTorsionByEquiv p k x : ZMod (p ^ (k + 1))) : ZMod (p ^ (k + 1))) =
      (x.val * p ^ k : ℕ) :=
  zmodTorsionByEquivHom_apply_coe p k x
@[simp]
theorem zmodTorsionByEquiv_symm_apply (p k : ℕ) [NeZero p]
    (y : AddSubgroup.torsionBy (ZMod (p ^ (k + 1))) (p : ℤ)) :
    (zmodTorsionByEquiv p k).symm y = ((y.1.val / p ^ k : ℕ) : ZMod p) := by
  apply (zmodTorsionByEquiv p k).injective
  rw [(zmodTorsionByEquiv p k).apply_symm_apply]
  apply Subtype.ext
  symm
  rw [zmodTorsionByEquiv_apply_coe, natCast_val_div_pow_mul_pow]
theorem zmodTorsionByEquiv_apply_eq_iff (p k : ℕ) [NeZero p] (x : ZMod p)
    (y : AddSubgroup.torsionBy (ZMod (p ^ (k + 1))) (p : ℤ)) :
    zmodTorsionByEquiv p k x = y ↔
      (x.val * p ^ k : ℕ) = (y.1 : ZMod (p ^ (k + 1))) := by
  rw [← zmodTorsionByEquiv_apply_coe]
  constructor
  · intro h
    rw [h]
  · intro h
    exact Subtype.ext h
theorem zmodTorsionByEquiv_symm_apply_eq_iff (p k : ℕ) [NeZero p]
    (y : AddSubgroup.torsionBy (ZMod (p ^ (k + 1))) (p : ℤ)) (x : ZMod p) :
    (zmodTorsionByEquiv p k).symm y = x ↔
      (x.val * p ^ k : ℕ) = (y.1 : ZMod (p ^ (k + 1))) := by
  constructor
  · intro h
    apply (zmodTorsionByEquiv_apply_eq_iff p k x y).mp
    rw [← h]
    exact (zmodTorsionByEquiv p k).apply_symm_apply y
  · intro h
    rw [← (zmodTorsionByEquiv_apply_eq_iff p k x y)] at h
    rw [← h]
    exact (zmodTorsionByEquiv p k).symm_apply_apply x
end TauCeti
end
end

-- TauCeti.GroupTheory.FiniteAbelian.RankTwo
section
section
namespace TauCeti.AddCommGroup
open scoped DirectSum
variable {G : Type*} [AddCommGroup G]
theorem nonempty_addEquiv_prod_zmod_primePow {p k : ℕ} (hp : p.Prime)
    (hpow : ∀ x : G, p ^ k • x = 0)
    (hcard : Nat.card G = p ^ (2 * k))
    (hcardp : Nat.card (AddSubgroup.torsionBy G (p : ℤ)) = p ^ 2) :
    Nonempty (G ≃+ ZMod (p ^ k) × ZMod (p ^ k)) := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp.ne_zero)
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let E : G ≃+ (∀ i : ι, ZMod (n i)) := e.trans (DirectSum.addEquivProd _)
  have hn_dvd (i : ι) : n i ∣ p ^ k := by
    let x : (j : ι) → ZMod (n j) := Function.update 0 i 1
    have hx : p ^ k • x = 0 := by
      simpa using congrArg E (hpow (E.symm x))
    have hxi := congrFun hx i
    have hxi' : ((p ^ k : ℕ) : ZMod (n i)) = 0 := by
      simpa [x, nsmul_eq_mul] using hxi
    exact (ZMod.natCast_eq_zero_iff (p ^ k) (n i)).mp hxi'
  choose a ha_le ha using fun i ↦ (Nat.dvd_prime_pow hp).mp (hn_dvd i)
  have ha_pos (i : ι) : 0 < a i := by
    rw [Nat.pos_iff_ne_zero]
    intro hai
    simpa [ha i, hai] using hn i
  have hcard_prod : ∏ i, n i = p ^ (2 * k) := by
    rw [← hcard, Nat.card_congr E.toEquiv, Nat.card_pi]
    simp only [Nat.card_zmod]
  have hcard_torsion_pi :
      Nat.card (AddSubgroup.torsionBy (∀ i : ι, ZMod (n i)) (p : ℤ)) = p ^ Fintype.card ι := by
    rw [Nat.card_congr (TauCeti.AddSubgroup.torsionByPiEquiv (fun i ↦ ZMod (n i)) (p : ℤ)).toEquiv,
      Nat.card_pi]
    let : NeZero p := ⟨hp.ne_zero⟩
    calc
      ∏ i, Nat.card (AddSubgroup.torsionBy (ZMod (n i)) (p : ℤ)) = ∏ _i : ι, p := by
        apply Finset.prod_congr rfl
        intro i _hi
        rw [ha i]
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (ha_pos i).ne'
        rw [hj]
        simpa only [Nat.card_zmod] using
          Nat.card_congr (TauCeti.zmodTorsionByEquiv p j).symm.toEquiv
      _ = p ^ Fintype.card ι := by simp
  have hιcard : Fintype.card ι = 2 := by
    have ht : p ^ Fintype.card ι = p ^ 2 := by
      rw [← hcard_torsion_pi, ← hcardp]
      exact Nat.card_congr (AddEquiv.torsionByCongr E (p : ℤ)).symm.toEquiv
    exact Nat.pow_right_injective hp.two_le ht
  have hsum : ∑ i, a i = 2 * k := by
    apply Nat.pow_right_injective hp.two_le
    dsimp only
    rw [← Finset.prod_pow_eq_pow_sum Finset.univ a p]
    simp only [← ha, hcard_prod]
  have ha_eq (i : ι) : a i = k := by
    apply le_antisymm (ha_le i)
    by_contra hki
    have hai : a i < k := Nat.lt_of_not_ge hki
    have hlt : ∑ j, a j < ∑ _j : ι, k :=
      Finset.sum_lt_sum (fun j _ ↦ ha_le j) ⟨i, Finset.mem_univ i, hai⟩
    simp only [Finset.sum_const, Finset.card_univ, hιcard, nsmul_eq_mul] at hlt
    omega
  let r : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hιcard
  refine ⟨E |>.trans (AddEquiv.piCongrRight fun i ↦
      (ZMod.ringEquivCongr (by rw [ha i, ha_eq i])).toAddEquiv) |>.trans
      (AddEquiv.arrowCongr r (AddEquiv.refl (ZMod (p ^ k)))) |>.trans
      (LinearEquiv.finTwoArrow ℕ (ZMod (p ^ k))).toAddEquiv⟩
end TauCeti.AddCommGroup
end
end

-- TauCeti.Algebra.Group.Equiv.Pi
section
section
section
namespace TauCeti
end TauCeti
open TauCeti
variable {ι : Type*}
@[simp]
theorem AddEquiv.arrowCongr_symm {ι κ A B : Type*} [Add A] [Add B]
    (e : ι ≃ κ) (f : A ≃+ B) :
    (AddEquiv.arrowCongr e f).symm = AddEquiv.arrowCongr e.symm f.symm := (rfl)
namespace TauCeti.AddEquiv
def arrowProdEquivProdArrow {ι : Type*} (B C : ι → Type*)
    [∀ i, Add (B i)] [∀ i, Add (C i)] :
    (∀ i, B i × C i) ≃+ (∀ i, B i) × (∀ i, C i) :=
  { Equiv.arrowProdEquivProdArrow ι B C with map_add' := fun _ _ ↦ rfl }
@[simp]
theorem arrowProdEquivProdArrow_apply (B C : ι → Type*) [∀ i, Add (B i)] [∀ i, Add (C i)]
    (f : ∀ i, B i × C i) : arrowProdEquivProdArrow B C f = (fun i ↦ (f i).1, fun i ↦ (f i).2) :=
  Equiv.arrowProdEquivProdArrow_apply ι B C f
@[simp]
theorem arrowProdEquivProdArrow_symm_apply (B C : ι → Type*) [∀ i, Add (B i)] [∀ i, Add (C i)]
    (f : (∀ i, B i) × (∀ i, C i)) :
    (arrowProdEquivProdArrow B C).symm f = fun i ↦ (f.1 i, f.2 i) :=
  by
    apply funext
    intro i
    exact Equiv.arrowProdEquivProdArrow_symm_apply ι B C f i
end TauCeti.AddEquiv
end
end
end

-- TauCeti.Algebra.Module.Torsion.Decomposition
section
section
namespace TauCeti
namespace Submodule
theorem torsionBy_primeFactors_isInternal {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {N : ℕ} (hN : N ≠ 0) (hM : Module.IsTorsionBy R M (N : R)) :
    DirectSum.IsInternal fun p : N.primeFactors ↦
      Submodule.torsionBy R M ((p ^ N.factorization p : ℕ) : R) := by
  refine Submodule.torsionBy_isInternal
    (q := fun p ↦ ((p ^ N.factorization p : ℕ) : R)) (fun p hp r hr hpr ↦ ?_) ?_
  · exact Nat.Coprime.cast <| N.pairwise_coprime_pow_primeFactors_factorization
      (i := ⟨p, hp⟩) (j := ⟨r, hr⟩) (Subtype.coe_ne_coe.mp hpr)
  · rwa [← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hN]
end Submodule
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
section
section
namespace TauCeti.Isogeny
noncomputable instance pointTorsionModule {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) (N : ℕ) :
    Module (ZMod N) (AddSubgroup.torsionBy W.Point (N : ℤ)) :=
  AddSubgroup.torsionBy.zmodModule
end TauCeti.Isogeny
namespace WeierstrassCurve
open scoped DirectSum
variable {K : Type*} [Field K] [IsSepClosed K]
open scoped Classical in
private noncomputable def primePowerComponentEquiv (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) (p : N.primeFactors) :
    let q := (p : ℕ) ^ N.factorization p
    Submodule.torsionBy ℤ (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) (q : ℤ) ≃+
      ZMod q × ZMod q := by
  let G := AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)
  let q := (p : ℕ) ^ N.factorization p
  have hN0 : N ≠ 0 := NeZero.ne N
  have hq_dvd : q ∣ N :=
    (Nat.prime_of_mem_primeFactors p.2).pow_dvd_iff_le_factorization hN0 |>.2 le_rfl
  have hp_dvd_q : (p : ℕ) ∣ q := by
    apply dvd_pow_self
    exact (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors p.2) hN0
      (Nat.dvd_of_mem_primeFactors p.2)).ne'
  let : Finite G := W.finite_torsionBy (by exact_mod_cast hN0)
  let e : Submodule.torsionBy ℤ G (q : ℤ) ≃+
      AddSubgroup.torsionBy W.toAffine.Point (q : ℤ) :=
        TauCeti.AddSubgroup.torsionByTorsionByEquiv (by exact_mod_cast hq_dvd)
  have hpow (x : Submodule.torsionBy ℤ G (q : ℤ)) : q • x = 0 :=
    AddSubgroup.torsionBy.nsmul x
  have hcardq : Nat.card (Submodule.torsionBy ℤ G (q : ℤ)) = q ^ 2 := by
    rw [Nat.card_congr e.toEquiv]
    simpa only [Int.natAbs_natCast] using
      W.natCard_torsionBy (n := (q : ℤ)) (by
        exact_mod_cast ne_zero_of_dvd_ne_zero hN (Nat.cast_dvd_cast hq_dvd))
  have hcardp : Nat.card
      (AddSubgroup.torsionBy (Submodule.torsionBy ℤ G (q : ℤ)) (p : ℤ)) = p ^ 2 := by
    let ep := (AddEquiv.torsionByCongr e p).trans
      (TauCeti.AddSubgroup.torsionByTorsionByEquiv (by exact_mod_cast hp_dvd_q))
    rw [Nat.card_congr ep.toEquiv]
    simpa only [Int.natAbs_natCast] using
      W.natCard_torsionBy (n := (p : ℤ)) (by
        exact_mod_cast ne_zero_of_dvd_ne_zero hN
          (Nat.cast_dvd_cast (Nat.dvd_of_mem_primeFactors p.2)))
  have hcardq' : Nat.card (Submodule.torsionBy ℤ G (q : ℤ)) =
      p ^ (2 * N.factorization p) := by
    dsimp only [q] at hcardq ⊢
    convert hcardq using 1
    rw [← pow_mul, mul_comm]
  exact (TauCeti.AddCommGroup.nonempty_addEquiv_prod_zmod_primePow
    (Nat.prime_of_mem_primeFactors p.2) hpow hcardq' hcardp).some
open scoped Classical in
private noncomputable def primaryDecompositionEquiv (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) :
    AddSubgroup.torsionBy W.toAffine.Point (N : ℤ) ≃+
      (∀ p : N.primeFactors,
        ZMod ((p : ℕ) ^ N.factorization p) × ZMod ((p : ℕ) ^ N.factorization p)) := by
  let G := AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)
  let q : ℕ → ℕ := fun p ↦ p ^ N.factorization p
  let componentEquiv (p : N.primeFactors) :
      Submodule.torsionBy ℤ G (q p : ℤ) ≃+ ZMod (q p) × ZMod (q p) :=
    primePowerComponentEquiv W N hN p
  have hinternal : DirectSum.IsInternal fun p : N.primeFactors ↦
      Submodule.torsionBy ℤ G (q p : ℤ) :=
    TauCeti.Submodule.torsionBy_primeFactors_isInternal (NeZero.ne N)
      (Submodule.torsionBy_isTorsionBy (N : ℤ))
  letI := hinternal.chooseDecomposition
  exact (DirectSum.decomposeAddEquiv fun p : N.primeFactors ↦
    Submodule.torsionBy ℤ G (q p : ℤ)).trans <|
    (DFinsupp.mapRange.addEquiv componentEquiv).trans (DirectSum.addEquivProd _)
open scoped Classical in
theorem torsion_addEquiv_prod (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) [NeZero N]
    (hN : (N : K) ≠ 0) :
    Nonempty (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ) ≃+ ZMod N × ZMod N) := by
  classical
  let q : ℕ → ℕ := fun p ↦ p ^ N.factorization p
  have hN0 : N ≠ 0 := NeZero.ne N
  let primary := primaryDecompositionEquiv W N hN
  let crt : (∀ p : N.primeFactors, ZMod (q p)) ≃+ ZMod N :=
    (ZMod.equivPi (n := N) hN0).symm.toAddEquiv
  exact ⟨primary |>.trans (TauCeti.AddEquiv.arrowProdEquivProdArrow _ _) |>.trans
    (crt.prodCongr crt)⟩
theorem nonempty_basis_torsionBy [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    [NeZero N] (hN : (N : K) ≠ 0) :
    Nonempty (Module.Basis (Fin 2) (ZMod N) (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ))) := by
  obtain ⟨e⟩ : Nonempty (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ) ≃+ ZMod N × ZMod N) := by
    convert W.torsion_addEquiv_prod N hN
  exact ⟨(Module.Basis.finTwoProd (ZMod N)).map
    ({ e with map_smul' := ZMod.map_smul e } :
      AddSubgroup.torsionBy W.toAffine.Point (N : ℤ) ≃ₗ[ZMod N] ZMod N × ZMod N).symm⟩
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Torsion
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F]
namespace Hom
variable {W₁ W₂ W₃ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
noncomputable def torsionLinearMap (f : Hom W₁ W₂) (N : ℕ) :
    AddSubgroup.torsionBy W₁.Point (N : ℤ) →ₗ[ZMod N]
      AddSubgroup.torsionBy W₂.Point (N : ℤ) :=
  AddMonoidHom.toZModLinearMap N (M := AddSubgroup.torsionBy W₁.Point (N : ℤ))
    (M₁ := AddSubgroup.torsionBy W₂.Point (N : ℤ))
    (torsionByMap (N : ℤ) f.pointMapHom.toIntLinearMap).toAddMonoidHom
@[simp]
theorem torsionLinearMap_apply (f : Hom W₁ W₂) (N : ℕ)
    (P : AddSubgroup.torsionBy W₁.Point (N : ℤ)) :
    (f.torsionLinearMap N P : W₂.Point) = f.pointMap P :=
  (coe_torsionByMap_apply (N : ℤ) f.pointMapHom.toIntLinearMap P).trans (f.pointMapHom_apply _)
@[simp]
theorem torsionLinearMap_zero (N : ℕ) :
    (0 : Hom W₁ W₂).torsionLinearMap N = 0 := by
  ext P
  simp
@[simp]
theorem torsionLinearMap_id (N : ℕ) :
    (id W₁).torsionLinearMap N = LinearMap.id := by
  ext P
  simp
@[simp]
theorem torsionLinearMap_add (f g : Hom W₁ W₂) (N : ℕ) :
    (f + g).torsionLinearMap N = f.torsionLinearMap N + g.torsionLinearMap N := by
  ext P
  simp
@[simp]
theorem torsionLinearMap_neg (f : Hom W₁ W₂) (N : ℕ) :
    (-f).torsionLinearMap N = -f.torsionLinearMap N := by
  ext P
  simp
@[simp]
theorem torsionLinearMap_sub (f g : Hom W₁ W₂) (N : ℕ) :
    (f - g).torsionLinearMap N = f.torsionLinearMap N - g.torsionLinearMap N := by
  rw [sub_eq_add_neg, torsionLinearMap_add, torsionLinearMap_neg, sub_eq_add_neg]
@[simp]
theorem torsionLinearMap_zsmul (f : Hom W₁ W₂) (N : ℕ) (n : ℤ) :
    (n • f).torsionLinearMap N = n • f.torsionLinearMap N := by
  ext P
  simp
@[simp]
theorem torsionLinearMap_nsmul (f : Hom W₁ W₂) (N n : ℕ) :
    (n • f).torsionLinearMap N = n • f.torsionLinearMap N := by
  ext P
  simp
@[simp]
theorem torsionLinearMap_comp [W₃.IsElliptic] (g : Hom W₂ W₃) (f : Hom W₁ W₂) (N : ℕ) :
    (g.comp f).torsionLinearMap N = (g.torsionLinearMap N).comp (f.torsionLinearMap N) := by
  ext P
  simp
noncomputable def torsionRepresentation (W : WeierstrassCurve.Affine F) [W.IsElliptic] (N : ℕ) :
    Hom W W →+* Module.End (ZMod N) (AddSubgroup.torsionBy W.Point (N : ℤ)) where
  toFun f := f.torsionLinearMap N
  map_zero' := torsionLinearMap_zero N
  map_one' := by rw [one_def, torsionLinearMap_id, Module.End.one_eq_id]
  map_add' f g := torsionLinearMap_add f g N
  map_mul' f g := by rw [mul_def, Module.End.mul_eq_comp, torsionLinearMap_comp]
@[simp]
theorem torsionRepresentation_apply (W : WeierstrassCurve.Affine F) [W.IsElliptic] (N : ℕ)
    (f : Hom W W) : torsionRepresentation W N f = f.torsionLinearMap N :=
  (rfl)
end Hom
end TauCeti.Isogeny
end
end

-- TauCeti.RingTheory.RootsOfUnity.ZMod
section
section
namespace TauCeti
variable {M : Type*} [CommMonoid M] (k : ℕ)
@[simp]
theorem nsmul_additive_rootsOfUnity_eq_zero (x : Additive (rootsOfUnity k M)) : k • x = 0 :=
  Additive.toMul.injective <| Subtype.ext <| by
    simpa [toMul_nsmul] using (mem_rootsOfUnity k _).1 x.toMul.2
instance instModuleZModAdditiveRootsOfUnity : Module (ZMod k) (Additive (rootsOfUnity k M)) :=
  AddCommGroup.zmodModule (nsmul_additive_rootsOfUnity_eq_zero k)
namespace ZMod
theorem isPrimitiveRoot_ofAdd_one (n : ℕ) :
    IsPrimitiveRoot (Multiplicative.ofAdd (1 : ZMod n)) n := by
  have := IsPrimitiveRoot.orderOf (Multiplicative.ofAdd (1 : ZMod n))
  rwa [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at this
end ZMod
instance instHasEnoughRootsOfUnityMultiplicativeZMod (n : ℕ) :
    HasEnoughRootsOfUnity (Multiplicative (ZMod n)) n where
  prim := ⟨_, ZMod.isPrimitiveRoot_ofAdd_one n⟩
  cyc := by
    have : IsCyclic (Multiplicative (ZMod n))ˣ :=
      isCyclic_of_surjective toUnits toUnits.surjective
    infer_instance
theorem hasEnoughRootsOfUnity_multiplicative_zmod_exponent {n : ℕ} [NeZero n] {M : Type*}
    [AddMonoid M] (hM : ∀ x : M, n • x = 0) :
    HasEnoughRootsOfUnity (Multiplicative (ZMod n)) (Monoid.exponent (Multiplicative M)) :=
  HasEnoughRootsOfUnity.of_dvd _ (Monoid.exponent_dvd_of_forall_pow_eq_one fun g => by
    rw [← ofAdd_toAdd g, ← ofAdd_nsmul, hM, ofAdd_zero])
end TauCeti
namespace IsPrimitiveRoot
variable {R : Type*} [CommRing R] [IsDomain R] {k : ℕ} [NeZero k] {ζ : Rˣ}
noncomputable def zmodEquivRootsOfUnity (h : IsPrimitiveRoot ζ k) :
    ZMod k ≃+ Additive (rootsOfUnity k R) :=
  h.zmodEquivZPowers.trans (MulEquiv.toAdditive (MulEquiv.subgroupCongr h.zpowers_eq))
@[simp]
theorem coe_zmodEquivRootsOfUnity_apply_intCast (h : IsPrimitiveRoot ζ k) (i : ℤ) :
    ((h.zmodEquivRootsOfUnity (i : ZMod k)).toMul : Rˣ) = ζ ^ i := by
  simp [zmodEquivRootsOfUnity]
@[simp]
theorem coe_zmodEquivRootsOfUnity_apply_natCast (h : IsPrimitiveRoot ζ k) (i : ℕ) :
    ((h.zmodEquivRootsOfUnity (i : ZMod k)).toMul : Rˣ) = ζ ^ i := by
  simpa using coe_zmodEquivRootsOfUnity_apply_intCast h i
@[simp]
theorem zmodEquivRootsOfUnity_symm_apply_zpow (h : IsPrimitiveRoot ζ k) (i : ℤ)
    (hi : ζ ^ i ∈ rootsOfUnity k R) :
    h.zmodEquivRootsOfUnity.symm (Additive.ofMul ⟨ζ ^ i, hi⟩) = (i : ZMod k) :=
  (AddEquiv.symm_apply_eq _).2 (Additive.toMul.injective (Subtype.ext
    (coe_zmodEquivRootsOfUnity_apply_intCast h i).symm))
@[simp]
theorem zmodEquivRootsOfUnity_symm_apply_pow (h : IsPrimitiveRoot ζ k) (i : ℕ)
    (hi : ζ ^ i ∈ rootsOfUnity k R) :
    h.zmodEquivRootsOfUnity.symm (Additive.ofMul ⟨ζ ^ i, hi⟩) = (i : ZMod k) :=
  (AddEquiv.symm_apply_eq _).2 (Additive.toMul.injective (Subtype.ext
    (coe_zmodEquivRootsOfUnity_apply_natCast h i).symm))
end IsPrimitiveRoot
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
section
section
open WeierstrassCurve
namespace TauCeti.Isogeny
variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic] (N : ℕ) [NeZero N] (hN : (N : F) ≠ 0)
theorem weilPairing_zmod_smul_left (c : ZMod N)
    (S T : AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) :
    weilPairing W N hN (c • S) T = c • weilPairing W N hN S T := by
  rw [← AddMonoidHom.flip_apply, ZMod.map_smul (M := AddSubgroup.torsionBy W.toAffine.Point _),
    AddMonoidHom.flip_apply]
theorem weilPairing_zmod_smul_right (c : ZMod N)
    (S T : AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) :
    weilPairing W N hN S (c • T) = c • weilPairing W N hN S T :=
  ZMod.map_smul (M := AddSubgroup.torsionBy W.toAffine.Point _) _ c T
noncomputable def weilPairingBilin :
    AddSubgroup.torsionBy W.toAffine.Point (N : ℤ) →ₗ[ZMod N]
      AddSubgroup.torsionBy W.toAffine.Point (N : ℤ) →ₗ[ZMod N] Additive (rootsOfUnity N F) :=
  LinearMap.mk₂ (ZMod N) (fun S T ↦ weilPairing W N hN S T) (fun _ _ _ ↦ by simp)
    (weilPairing_zmod_smul_left W N hN) (fun _ _ _ ↦ map_add _ _ _)
    (weilPairing_zmod_smul_right W N hN)
@[simp]
theorem weilPairingBilin_apply (S T : AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) :
    weilPairingBilin W N hN S T = weilPairing W N hN S T := by
  rw [weilPairingBilin, LinearMap.mk₂_apply]
theorem isAlt_weilPairingBilin : (weilPairingBilin W N hN).IsAlt :=
  weilPairing_self W N hN
theorem separatingLeft_weilPairingBilin : (weilPairingBilin W N hN).SeparatingLeft :=
  fun _ hS ↦ weilPairing_nondegenerate W N hN hS
end TauCeti.Isogeny
end
end

-- TauCeti.LinearAlgebra.Determinant.Prod
section
section
namespace LinearMap
variable {R : Type*} [CommRing R]
theorem det_finTwoProd (A : (R × R) →ₗ[R] R × R) :
    LinearMap.det A = (A (1, 0)).1 * (A (0, 1)).2 - (A (1, 0)).2 * (A (0, 1)).1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd R), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  ring
theorem det_mul_wedge_finTwoProd (A : (R × R) →ₗ[R] R × R) (κ α : (R × R) →ₗ[R] R) :
    LinearMap.det A * (κ (1, 0) * α (0, 1) - κ (0, 1) * α (1, 0)) =
      κ (A (1, 0)) * α (A (0, 1)) - κ (A (0, 1)) * α (A (1, 0)) := by
  have h (φ : (R × R) →ₗ[R] R) (e : R × R) : φ e = e.1 * φ (1, 0) + e.2 * φ (0, 1) := by
    have he : e = e.1 • ((1, 0) : R × R) + e.2 • ((0, 1) : R × R) := by ext <;> simp
    conv_lhs => rw [he]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [det_finTwoProd, h κ (A (1, 0)), h κ (A (0, 1)), h α (A (1, 0)), h α (A (0, 1))]
  ring
end LinearMap
end
end

-- TauCeti.LinearAlgebra.BilinearForm.Basic
section
section
namespace LinearMap.IsAlt
theorem eq_zero_of_smul_apply_basis_eq_zero {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (b : Module.Basis (Fin 2) R M) {ω : M →ₗ[R] M →ₗ[R] N} (halt : ω.IsAlt)
    (hω : ω.SeparatingLeft) {r : R} (hr : r • ω (b 0) (b 1) = 0) : r = 0 := by
  have hb : r • b 0 = 0 := hω _ fun y ↦ by
    conv_lhs => rw [← b.sum_repr y]
    simp only [Fin.sum_univ_two, map_add, map_smul, LinearMap.smul_apply, halt (b 0), hr, smul_zero, add_zero]
  simpa using congr(b.repr $hb 0)
theorem apply_smul_add_smul {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ω : M →ₗ[R] M →ₗ[R] N} (halt : ω.IsAlt) (v w : M)
    (a b c d : R) :
    ω (a • v + b • w) (c • v + d • w) = (a * d - b * c) • ω v w := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, halt.self_eq_zero,
    smul_zero, zero_add, add_zero, ← halt.neg v w, smul_neg, sub_smul, mul_smul]
  rw [smul_comm d a, smul_comm c b, add_comm, ← sub_eq_add_neg]
theorem apply_smul_add_smul_det {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ω : M →ₗ[R] M →ₗ[R] N} (halt : ω.IsAlt)
    (B : (R × R) →ₗ[R] R × R) (v w : M) :
    ω ((B (1, 0)).1 • v + (B (1, 0)).2 • w) ((B (0, 1)).1 • v + (B (0, 1)).2 • w) =
      LinearMap.det B • ω v w := by
  rw [halt.apply_smul_add_smul, LinearMap.det_finTwoProd]
end LinearMap.IsAlt
namespace LinearMap.BilinForm
@[simp]
theorem restrict_smul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (r : R) (B : LinearMap.BilinForm R M) (N : Submodule R M) :
    (r • B).restrict N = r • B.restrict N := by
  ext x y
  simp
end LinearMap.BilinForm
namespace LinearMap.BilinForm.IsSymm
theorem apply_add_self {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {B : LinearMap.BilinForm R M} (hB : B.IsSymm) (x y : M) :
    B (x + y) (x + y) = B x x + B y y + 2 * B x y := by
  simp only [map_add, LinearMap.add_apply, hB.eq y x]
  ring
end LinearMap.BilinForm.IsSymm
namespace LinearMap
variable {R M N P : Type*} [CommSemiring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [IsAddTorsionFree P] [Module R M] [Module R N] [Module R P] (B : M →ₗ[R] N →ₗ[R] P)
theorem apply_eq_apply_of_isOfFinAddOrder_sub_left {x x' : M} (h : IsOfFinAddOrder (x - x'))
    (y : N) : B x y = B x' y := by
  have := ((B.flip y).toAddMonoidHom.isOfFinAddOrder h).eq_zero'
  simpa [sub_eq_zero] using this
theorem apply_eq_apply_of_isOfFinAddOrder_sub_right {y y' : N} (h : IsOfFinAddOrder (y - y'))
    (x : M) : B x y = B x y' := by
  have := ((B x).toAddMonoidHom.isOfFinAddOrder h).eq_zero'
  simpa [sub_eq_zero] using this
end LinearMap
namespace LinearMap.BilinForm
variable {H : Type*} [AddCommGroup H] {B : LinearMap.BilinForm ℤ H} {v t x : H} {a c : ℤ}
theorem apply_self_eq_two_mul_mul_of_isOfFinAddOrder_sub (hv : B v v = 0) (ht : B t t = 0)
    (hvt : B v t = 1) (htv : B t v = 1) (hx : IsOfFinAddOrder (x - (a • v + c • t))) :
    B x x = 2 * a * c := by
  rw [B.apply_eq_apply_of_isOfFinAddOrder_sub_left hx,
    B.apply_eq_apply_of_isOfFinAddOrder_sub_right hx]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hv, ht,
    hvt, htv]
  ring
theorem even_apply_self_of_isOfFinAddOrder_span (hv : B v v = 0) (ht : B t t = 0)
    (hvt : B v t = 1) (htv : B t v = 1)
    (hspan : ∀ x : H, ∃ a c : ℤ, IsOfFinAddOrder (x - (a • v + c • t))) (x : H) :
    Even (B x x) := by
  obtain ⟨a, c, hx⟩ := hspan x
  rw [apply_self_eq_two_mul_mul_of_isOfFinAddOrder_sub hv ht hvt htv hx, mul_assoc]
  exact even_two_mul _
end LinearMap.BilinForm
namespace TauCeti
open LinearMap (BilinForm)
namespace BilinForm
theorem eq_zero_of_isSymm_of_isAlt {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (h2 : IsLeftRegular (2 : R)) {B : BilinForm R M} (hsymm : B.IsSymm)
    (halt : B.IsAlt) : B = 0 := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have hzero : (2 : R) * B x y = 2 * 0 := by
    rw [mul_zero]
    linear_combination hsymm.eq x y - halt.neg_eq x y
  simpa using h2 hzero
@[simp]
theorem nondegenerate_smul_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {B : BilinForm R M} {c : R} (hc : IsRegular c) :
    (c • B).Nondegenerate ↔ B.Nondegenerate := by
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨fun x hx ↦ hl x fun y ↦ ?_, fun y hy ↦ hr y fun x ↦ ?_⟩
    · specialize hx y
      simp only [LinearMap.smul_apply, smul_eq_mul, hx, mul_zero]
    · specialize hy x
      simp only [LinearMap.smul_apply, smul_eq_mul, hy, mul_zero]
  · rintro ⟨hl, hr⟩
    refine ⟨fun x hx ↦ hl x fun y ↦ ?_, fun y hy ↦ hr y fun x ↦ ?_⟩
    · specialize hx y
      simp only [LinearMap.smul_apply, smul_eq_mul, hc.left.mul_left_eq_zero_iff] at hx
      exact hx
    · specialize hy x
      simp only [LinearMap.smul_apply, smul_eq_mul, hc.left.mul_left_eq_zero_iff] at hy
      exact hy
@[simp]
theorem nondegenerate_neg_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {B : BilinForm R M} :
    (-B).Nondegenerate ↔ B.Nondegenerate := by
  rw [← neg_one_smul R B]
  exact nondegenerate_smul_iff (isUnit_neg_one : IsUnit (-1 : R)).isRegular
end BilinForm
end TauCeti
namespace Module.Basis
@[simp]
theorem dualBasis_smul_apply {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Finite ι] [DecidableEq ι] (b : Module.Basis ι K V)
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (c : K) (hc : c ≠ 0) (i : ι) :
    LinearMap.BilinForm.dualBasis (c • B)
        ((TauCeti.BilinForm.nondegenerate_smul_iff (IsRegular.of_ne_zero hc)).mpr hB) b i =
      c⁻¹ • LinearMap.BilinForm.dualBasis B hB b i := by
  let hBc : (c • B).Nondegenerate :=
    (TauCeti.BilinForm.nondegenerate_smul_iff (IsRegular.of_ne_zero hc)).mpr hB
  apply LinearMap.ker_eq_bot.mp hBc.ker_eq_bot
  apply b.ext
  intro j
  simp only [map_smul]
  rw [LinearMap.BilinForm.apply_dualBasis_left]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [LinearMap.BilinForm.apply_dualBasis_left]
  split_ifs
  · simp only [mul_one, inv_mul_cancel₀ hc]
  · simp only [mul_zero]
end Module.Basis
end
end

-- TauCeti.LinearAlgebra.Multilinear.Span
section
section
namespace MultilinearMap
variable {R ι N : Type*} {M : ι → Type*} [Semiring R] [Finite ι]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommMonoid N] [Module R N]
theorem map_mem_span_image_pi (f : MultilinearMap (RingHom.id R) M N) (s : ∀ i, Set (M i)) {m : ∀
    i, M i}
    (hm : ∀ i, m i ∈ Submodule.span R (s i)) :
    f m ∈ Submodule.span R (f '' Set.univ.pi s) := by
  classical
  cases nonempty_fintype ι
  suffices key : ∀ t : Finset ι, ∀ m : ∀ i, M i, (∀ i, m i ∈ Submodule.span R (s i)) →
      (∀ i ∉ t, m i ∈ s i) → f m ∈ Submodule.span R (f '' Set.univ.pi s) from
    key Finset.univ m hm (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun m _ h ↦ Submodule.subset_span ⟨m, fun i _ ↦ h i (by simp), rfl⟩
  | insert a t ha ih =>
    intro m hm h
    have hupdate : ∀ x ∈ Submodule.span R (s a),
        f (Function.update m a x) ∈ Submodule.span R (f '' Set.univ.pi s) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        refine ih _ (fun i ↦ ?_) (fun i hi ↦ ?_)
        · rcases eq_or_ne i a with rfl | hia
          · simpa using Submodule.subset_span hx
          · simpa [hia] using hm i
        · rcases eq_or_ne i a with rfl | hia
          · simpa using hx
          · simpa [hia] using h i (by simp [hia, hi])
      | zero => simp
      | add x y _ _ hx hy => rw [f.map_update_add]; exact add_mem hx hy
      | smul c x _ hx => rw [f.map_update_smul]; exact Submodule.smul_mem _ c hx
    simpa using hupdate (m a) (hm a)
end MultilinearMap
namespace AlternatingMap
variable {ι R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]
theorem map_eq_zero_of_mem_span [Finite ι] (f : M [⋀^ι]→ₗ[R] N) {v : ι → M} {t : Finset ι}
    {k : ℕ} (c : Fin k → M) (ht : k < t.card)
    (hv : ∀ i ∈ t, v i ∈ Submodule.span R (Set.range c)) : f v = 0 := by
  classical
  cases nonempty_fintype ι
  let s : ι → Set M := fun i ↦ if i ∈ t then Set.range c else {v i}
  have hs (i : ι) : v i ∈ Submodule.span R (s i) := by
    by_cases hi : i ∈ t
    · simpa [s, hi] using hv i hi
    · simp [s, hi]
  refine (Submodule.mem_bot R).1 <| Submodule.span_le.2 ?_ <|
    f.toMultilinearMap.map_mem_span_image_pi s hs
  rintro _ ⟨w, hw, rfl⟩
  have hwc (i : t) : w i ∈ Set.range c := by simpa [s, i.2] using hw i trivial
  choose g hg using hwc
  obtain ⟨i, j, hij, hgij⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa using ht)
  simpa using f.map_eq_zero_of_eq w (by rw [← hg i, ← hg j, hgij]) (Subtype.coe_ne_coe.2 hij)
end AlternatingMap
end
end

-- TauCeti.LinearAlgebra.BilinearMap.Multilinear
section
section
variable {R V N : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid N] [Module R N]
namespace LinearMap
namespace IsAlt
def toAlternatingMap {ω : V →ₗ[R] V →ₗ[R] N} (hω : LinearMap.IsAlt ω) :
    V [⋀^Fin 2]→ₗ[R] N where
  toFun v := ω (v 0) (v 1)
  map_update_add' v i x y := by fin_cases i <;> simp
  map_update_smul' v i c x := by fin_cases i <;> simp
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j <;> simp_all [hω.self_eq_zero]
@[simp]
theorem toAlternatingMap_apply {ω : V →ₗ[R] V →ₗ[R] N} (hω : LinearMap.IsAlt ω)
    (v : Fin 2 → V) : hω.toAlternatingMap v = ω (v 0) (v 1) :=
  (rfl)
end IsAlt
end LinearMap
namespace MultilinearMap
def toBilinMap (m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 => V)
    N) : LinearMap.BilinMap R V N :=
  LinearMap.mk₂ R (fun x y => m ![x, y])
    (fun x x' y => m.cons_add ![y] x x')
    (fun c x y => m.cons_smul ![y] c x)
    (fun x y y' => by simpa using m.snoc_add ![x] y y')
    (fun c x y => by simpa using m.snoc_smul ![x] c y)
@[simp]
theorem toBilinMap_apply (m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 => V) N) (x y : V) :
    m.toBilinMap x y = m ![x, y] :=
  (rfl)
theorem isSymm_toBilinMap {m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 => V) R}
    (h : ∀ x y : V, m ![y, x] = m ![x, y]) : LinearMap.BilinForm.IsSymm m.toBilinMap :=
  ⟨fun x y => (h x y).symm⟩
theorem isAlt_toBilinMap {m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 => V) N}
    (h : ∀ x : V, m ![x, x] = 0) : m.toBilinMap.IsAlt :=
  fun x => (toBilinMap_apply m x x).trans (h x)
theorem toBilinMap_injective :
    Function.Injective (toBilinMap : MultilinearMap (RingHom.id R) (fun _ : Fin 2 => V) N → _) := by
  intro m n h
  ext f
  rw [← FinVec.etaExpand_eq f]
  exact congr($h (f 0) (f 1))
end MultilinearMap
namespace AlternatingMap
theorem isAlt_toBilinMap (A : V [⋀^Fin 2]→ₗ[R] N) : A.toMultilinearMap.toBilinMap.IsAlt :=
  MultilinearMap.isAlt_toBilinMap fun x =>
    A.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
@[simp]
theorem toAlternatingMap_isAlt_toBilinMap (A : V [⋀^Fin 2]→ₗ[R] N) :
    A.isAlt_toBilinMap.toAlternatingMap = A := by
  ext v
  rw [← FinVec.etaExpand_eq v]
  rfl
end AlternatingMap
namespace LinearMap.IsAlt
@[simp]
theorem toBilinMap_toAlternatingMap {B : V →ₗ[R] V →ₗ[R] N} (hB : B.IsAlt) :
    hB.toAlternatingMap.toMultilinearMap.toBilinMap = B :=
  (rfl)
end LinearMap.IsAlt
end
end

-- TauCeti.LinearAlgebra.Determinant.Basic
section
section
open Module
namespace AlternatingMap
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]
theorem eq_basis_det_smulRight [Fintype ι] [DecidableEq ι] (b : Basis ι R M)
    (ω : M [⋀^ι]→ₗ[R] N) : ω = b.det.smulRight (ω ⇑b) := by
  refine Module.Basis.ext_alternating b fun i h => ?_
  let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
  change ω (⇑b ∘ σ) = (b.det.smulRight (ω ⇑b)) (⇑b ∘ σ)
  simp [map_perm, Basis.det_self]
theorem compLinearMap_eq_det_smul [Finite ι] (b : Basis ι R M) (ω : M [⋀^ι]→ₗ[R] N)
    (φ : M →ₗ[R] M) : ω.compLinearMap φ = LinearMap.det φ • ω := by
  cases nonempty_fintype ι
  classical
  rw [eq_basis_det_smulRight b ω]
  ext v
  simp [← Function.comp_def, mul_smul]
end AlternatingMap
namespace Module.Basis
variable {ι ι' R M M' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
theorem prod_det_sumElim (b : Basis ι R M) (b' : Basis ι' R M') (v : ι → M) (v' : ι' → M') :
    (b.prod b').det (Sum.elim (LinearMap.inl R M M' ∘ v) (LinearMap.inr R M M' ∘ v')) =
      b.det v * b'.det v' := by
  have h : (b.prod b').toMatrix (Sum.elim (LinearMap.inl R M M' ∘ v)
      (LinearMap.inr R M M' ∘ v')) = Matrix.fromBlocks (b.toMatrix v) 0 0 (b'.toMatrix v') := by
    ext (i | i) (j | j) <;> simp [Basis.toMatrix_apply]
  rw [det_apply, h, Matrix.det_fromBlocks_zero₂₁, det_apply, det_apply]
theorem exists_prod_det_eq_sign_smul_mul (b : Basis ι R M) (b' : Basis ι' R M')
    (w : ι ⊕ ι' → M × M') (P : ι ⊕ ι' → Prop) [DecidablePred P]
    (hcard : Fintype.card {i // P i} = Fintype.card ι) (h₁ : ∀ i, P i → (w i).2 = 0)
    (h₂ : ∀ i, ¬P i → (w i).1 = 0) :
    ∃ σ : Equiv.Perm (ι ⊕ ι'), (b.prod b').det w = Equiv.Perm.sign σ •
      (b.det (fun k ↦ (w (σ (.inl k))).1) * b'.det (fun l ↦ (w (σ (.inr l))).2)) := by
  let e₁ : ι ≃ {i // P i} := (Fintype.equivOfCardEq hcard).symm
  let e₂ : ι' ≃ {i // ¬P i} := (Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, hcard, Fintype.card_sum, Nat.add_sub_cancel_left])).symm
  let σ : Equiv.Perm (ι ⊕ ι') := (e₁.sumCongr e₂).trans (Equiv.sumCompl P)
  have hσ : w ∘ σ = Sum.elim (LinearMap.inl R M M' ∘ fun k ↦ (w (σ (.inl k))).1)
      (LinearMap.inr R M M' ∘ fun l ↦ (w (σ (.inr l))).2) := by
    ext1 (k | l)
    · exact Prod.ext (by simp) (by simpa using h₁ _ (by simpa [σ] using (e₁ k).2))
    · exact Prod.ext (by simpa using h₂ _ (by simpa [σ] using (e₂ l).2)) (by simp)
  refine ⟨σ, ?_⟩
  have h := (b.prod b').det.map_perm w σ
  rw [hσ, prod_det_sumElim] at h
  rw [h, smul_smul, Int.units_mul_self, one_smul]
theorem det_equivFun_symm_trans_equivFun (b b' : Basis ι R M) :
    (LinearEquiv.det (b.equivFun.symm.trans b'.equivFun) : R) = b'.det b := by
  have h : b.equivFun.symm.trans b'.equivFun =
      (b'.equivFun.symm.trans (b'.equiv b (Equiv.refl ι))).trans b'.equivFun := by
    ext x : 1
    simp [map_sum, map_smul]
  rw [h, LinearEquiv.det_conj, LinearEquiv.coe_det, det_basis]
theorem det_map_eq_det_toMatrix (b : Basis ι R M) (b' : Basis ι R M') (e : M ≃ₗ[R] M') :
    b'.det (b.map e) = (LinearMap.toMatrix b b' (e : M →ₗ[R] M')).det := by
  rw [det_apply, coe_map, ← LinearEquiv.coe_toLinearMap, ← LinearMap.toMatrix_eq_basisToMatrix]
end Module.Basis
namespace LinearMap
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]
theorem det_eq_of_compLinearMap_eq_smul [Finite ι] [IsCancelMulZero R] [Module.IsTorsionFree R N]
    (b : Basis ι R M) {ω : M [⋀^ι]→ₗ[R] N} (hω : ω ≠ 0) {φ : M →ₗ[R] M} {d : R}
    (h : ω.compLinearMap φ = d • ω) : LinearMap.det φ = d :=
  smul_left_injective R hω <| (AlternatingMap.compLinearMap_eq_det_smul b ω φ).symm.trans h
theorem IsAlt.compl₁₂_self_eq_det_smul (b : Basis (Fin 2) R M) {ω : M →ₗ[R] M →ₗ[R] N}
    (halt : ω.IsAlt) (φ : M →ₗ[R] M) : ω.compl₁₂ φ φ = LinearMap.det φ • ω := by
  ext x y
  have h := DFunLike.congr_fun (AlternatingMap.compLinearMap_eq_det_smul b halt.toAlternatingMap φ) ![x, y]
  simpa [AlternatingMap.compLinearMap_apply, IsAlt.toAlternatingMap_apply,
    smul_apply] using h
theorem det_eq_of_compl₁₂_self_eq_smul [IsCancelMulZero R] [Module.IsTorsionFree R N]
    (b : Basis (Fin 2) R M) {ω : M →ₗ[R] M →ₗ[R] N} (halt : ω.IsAlt) (hω : ω ≠ 0)
    {φ : M →ₗ[R] M} {d : R} (h : ω.compl₁₂ φ φ = d • ω) : LinearMap.det φ = d :=
  smul_left_injective R hω <| (halt.compl₁₂_self_eq_det_smul b φ).symm.trans h
theorem det_eq_of_compl₁₂_self_eq_smul_of_separatingLeft (b : Basis (Fin 2) R M)
    {ω : M →ₗ[R] M →ₗ[R] N} (halt : ω.IsAlt) (hω : ω.SeparatingLeft) {φ : M →ₗ[R] M} {d : R}
    (h : ω.compl₁₂ φ φ = d • ω) : LinearMap.det φ = d := by
  have hd : LinearMap.det φ • ω = d • ω := (halt.compl₁₂_self_eq_det_smul b φ).symm.trans h
  refine sub_eq_zero.1 <| halt.eq_zero_of_smul_apply_basis_eq_zero b hω ?_
  rw [sub_smul, sub_eq_zero]
  simpa using congr($hd (b 0) (b 1))
theorem det_one_add_comp_comm {F F' : Type*} [AddCommGroup F] [Module R F] [Module.Free R F]
    [Module.Finite R F] [AddCommGroup F'] [Module R F'] [Module.Free R F'] [Module.Finite R F']
    (X : F' →ₗ[R] F) (Y : F →ₗ[R] F') :
    LinearMap.det (1 + X ∘ₗ Y) = LinearMap.det (1 + Y ∘ₗ X) := by
  classical
  let b := Free.chooseBasis R F
  let b' := Free.chooseBasis R F'
  rw [← det_toMatrix b, ← det_toMatrix b', map_add, map_add, toMatrix_one, toMatrix_one,
    toMatrix_comp b b' b, toMatrix_comp b' b b']
  exact Matrix.det_one_add_mul_comm _ _
theorem det_smul_mem_range {F : Type*} [AddCommGroup F] [Module R F] [Module.Free R F]
    [Module.Finite R F] (φ : F →ₗ[R] F) (x : F) : LinearMap.det φ • x ∈ range φ := by
  classical
  let b := Free.chooseBasis R F
  refine ⟨Matrix.toLin b b (toMatrix b b φ).adjugate x, ?_⟩
  have h := congrArg (fun M => Matrix.toLin b b M x) (toMatrix b b φ).mul_adjugate
  rw [Matrix.toLin_mul b b b, Matrix.toLin_toMatrix, map_smul, Matrix.toLin_one,
    det_toMatrix] at h
  simpa using h
end LinearMap
namespace LinearEquiv
@[simp]
theorem det_ker_eq_bot_of_finrank_le_one {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Module.Free R V] [Module.Finite R V] (hV : Module.finrank R V ≤ 1) :
    (LinearEquiv.det (R := R) (M := V)).ker = ⊥ := by
  nontriviality R
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hV with hV | hV
  · have := (Module.finrank_eq_zero_iff_of_free R V).mp hV
    exact Subsingleton.elim _ _
  · have := SpecialLinearGroup.subsingleton_of_finrank_eq_one (R := R) (V := V) hV
    exact congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : SpecialLinearGroup R V) 1)
end LinearEquiv
namespace Matrix
@[simp]
theorem detRowAlternating_pi_apply {ι R F : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] [AddCommGroup F] [Module R F]
    (f : ι → Module.Dual R F) (v : ι → F) :
    detRowAlternating (fun i => LinearMap.pi f (v i)) =
      (Matrix.of fun i j => f j (v i)).det := by
  have hmatrix : (fun i => LinearMap.pi f (v i)) = Matrix.of (fun i j => f j (v i)) := by
    ext i j
    simp only [LinearMap.pi_apply, Matrix.of_apply]
  simpa only [Matrix.det] using congrArg Matrix.det hmatrix
theorem detRowAlternating_compLinearMap_pi_apply {ι R F : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] [AddCommGroup F] [Module R F]
    (f : ι → Module.Dual R F) (v : ι → F) :
    (detRowAlternating.compLinearMap (LinearMap.pi f)).toMultilinearMap v =
      (Matrix.of fun i j => f j (v i)).det := by
  rw [AlternatingMap.coe_multilinearMap, AlternatingMap.compLinearMap_apply,
    detRowAlternating_pi_apply]
end Matrix
namespace TauCeti
theorem det_mem_of_mem_span {ι R F : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [AddCommGroup F] [Module R F] {s : Set F} {I : Ideal R} (f : ι → Dual R F) {v : ι → F}
    (hv : ∀ i, v i ∈ Submodule.span R s)
    (h : ∀ w : ι → F, (∀ i, w i ∈ s) → (Matrix.of fun i j ↦ f j (w i)).det ∈ I) :
    (Matrix.of fun i j ↦ f j (v i)).det ∈ I := by
  rw [← Matrix.detRowAlternating_compLinearMap_pi_apply]
  refine Submodule.span_le.2 ?_ <|
    MultilinearMap.map_mem_span_image_pi
      (Matrix.detRowAlternating.compLinearMap (LinearMap.pi f)).toMultilinearMap (fun _ ↦ s) hv
  rintro _ ⟨w, hw, rfl⟩
  rw [Matrix.detRowAlternating_compLinearMap_pi_apply]
  exact h w fun i ↦ hw i trivial
end TauCeti
namespace Matrix
@[simp]
theorem detRowAlternating_mulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (v : ι → ι → R) :
    detRowAlternating (fun i => M *ᵥ v i) = M.det * detRowAlternating v := by
  simpa only [Pi.basisFun_det, Function.comp_def, toLin'_apply, LinearMap.det_toLin'] using
    (Pi.basisFun R ι).det_comp (toLin' M) v
theorem sum_det_updateRow_mul_row {ι : Type*} [DecidableEq ι] [Fintype ι] {R : Type*} [CommRing R]
    (A : Matrix ι ι R) (d : ι → R) :
    (∑ k, (A.updateRow k fun j => d j * A k j).det) = (∑ j, d j) * A.det := by
  have key (k : ι) : (A.updateRow k fun j => d j * A k j).det
      = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : R) * (d (σ⁻¹ k) * ∏ i, A (σ i) i) := by
    rw [det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hterm (i : ι) : (A.updateRow k fun j => d j * A k j) (σ i) i
        = (if i = σ⁻¹ k then d i else 1) * A (σ i) i := by
      rcases eq_or_ne i (σ⁻¹ k) with rfl | h
      · simp [updateRow_apply]
      · have hk : σ i ≠ k := fun hc => h (by rw [← hc]; simp)
        rw [updateRow_apply, ite_eq_right hk, ite_eq_right h, one_mul]
    rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ (σ⁻¹ k) d]
    simp
  rw [Finset.sum_congr rfl fun k _ => key k, Finset.sum_comm, det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, Equiv.sum_comp (σ⁻¹ : Equiv.Perm ι) d]
  ring
theorem det_mul_column_intCast {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (d : n → R) (M : Matrix n n ℤ) :
    (of fun i j ↦ d i * (M i j : R)).det = (∏ i, d i) * (M.det : R) := by
  simpa [Int.cast_det] using det_mul_column d (M.map ((↑) : ℤ → R))
end Matrix
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Determinant
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F]
  {W : WeierstrassCurve.Affine F} [W.IsElliptic] {N : ℕ} [NeZero N] (hN : (N : F) ≠ 0)
theorem det_eq_of_weilPairing_eq_smul
    {f : Module.End (ZMod N) (AddSubgroup.torsionBy W.Point (N : ℤ))} {d : ZMod N}
    (hf : ∀ S T, weilPairing W N hN (f S) (f T) = d • weilPairing W N hN S T) :
    LinearMap.det f = d := by
  obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy W N hN
  refine LinearMap.det_eq_of_compl₁₂_self_eq_smul_of_separatingLeft b
    (isAlt_weilPairingBilin W N hN) (separatingLeft_weilPairingBilin W N hN)
    (LinearMap.ext₂ fun S T ↦ ?_)
  simp [hf]
namespace Hom
include hN in
theorem det_torsionLinearMap_ofIsogeny (φ : Isogeny W W) :
    LinearMap.det ((ofIsogeny φ).torsionLinearMap N) = φ.degree :=
  det_eq_of_weilPairing_eq_smul hN fun _ _ ↦ (φ.weilPairing_eq_degree_nsmul_weilPairing N hN
    (torsionLinearMap_apply _ N _).symm (torsionLinearMap_apply _ N _).symm).trans
      (Nat.cast_smul_eq_nsmul _ _ _).symm
include hN in
theorem det_torsionLinearMap (f : Hom W W) :
    LinearMap.det (f.torsionLinearMap N) = f.degree := by
  rcases eq_or_ne f 0 with rfl | h
  · obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy W N hN
    rw [torsionLinearMap_zero, LinearMap.det_zero' b, degree_zero, Nat.cast_zero]
  · simpa only [ofIsogeny_toIsogeny, ← degree_ofIsogeny] using
      det_torsionLinearMap_ofIsogeny hN (toIsogeny h)
end Hom
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Torsion
section
section
open WeierstrassCurve WeierstrassCurve.Affine
namespace TauCeti.Isogeny.Hom
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
  (W : WeierstrassCurve.Affine F) [W.IsElliptic]
section Fintype
variable [Fintype F]
@[simp]
theorem pointMap_ofIsogeny_baseChangeFrobenius (P : (W⁄K).toAffine.Point) :
    (ofIsogeny (baseChangeFrobenius K W)).pointMap P =
      Point.map (FiniteField.frobeniusAlgHom F K) P := by
  rw [pointMap_eq_iff, tautologicalPoint_ofIsogeny,
    ← reductionOfDegreeEqOne_eq_iff _ (pointEquivDegreeOnePlace _ P).2,
    reductionOfDegreeEqOne_tautologicalPoint_baseChangeFrobenius]
variable [Algebra.IsAlgebraic F K]
@[simp]
theorem torsionLinearMap_ofIsogeny_baseChangeFrobenius_apply (N : ℕ)
    (P : AddSubgroup.torsionBy (W⁄K).toAffine.Point (N : ℤ)) :
    (ofIsogeny (baseChangeFrobenius K W)).torsionLinearMap N P =
      Multiplicative.toAdd
        (torsionGaloisAction W N (FiniteField.frobeniusAlgEquivOfAlgebraic F K)) P :=
  Subtype.ext <| by
    rw [torsionLinearMap_apply, torsionGaloisAction_apply_coe, pointGaloisAction_apply,
      pointMap_ofIsogeny_baseChangeFrobenius]
    exact congrArg (Point.map · _) (AlgHom.ext fun x ↦ by simp)
end Fintype
variable [Finite F] [IsSepClosed K] {N : ℕ} [NeZero N]
theorem det_torsionLinearMap_ofIsogeny_baseChangeFrobenius (hN : (N : K) ≠ 0) :
    LinearMap.det ((ofIsogeny (baseChangeFrobenius K W)).torsionLinearMap N) = Nat.card F := by
  rw [det_torsionLinearMap_ofIsogeny hN, baseChangeFrobenius_def]
  exact congrArg Nat.cast ((Isogeny.degree_map _ _).trans (degree_frobeniusIsogeny W))
end TauCeti.Isogeny.Hom
end
end

-- TauCeti.Data.Int.CongrAllPrimes
section
section
namespace Int
theorem eq_zero_of_eventually_prime_dvd {D : ℤ}
    (h : ∀ᶠ ℓ : ℕ in Filter.cofinite, ℓ.Prime → (ℓ : ℤ) ∣ D) : D = 0 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Nat.cofinite_eq_atTop ▸ h)
  obtain ⟨ℓ, hℓN, hℓ⟩ := Nat.exists_infinite_primes (max N (D.natAbs + 1))
  exact eq_zero_of_dvd_of_natAbs_lt_natAbs (hN ℓ (by omega) hℓ) (by rw [natAbs_natCast]; omega)
theorem eq_of_eventually_prime_intCast_eq {A B : ℤ}
    (h : ∀ᶠ ℓ : ℕ in Filter.cofinite, ℓ.Prime → (A : ZMod ℓ) = (B : ZMod ℓ)) : A = B :=
  (sub_eq_zero.mp <| eq_zero_of_eventually_prime_dvd <| h.mono fun ℓ hℓ hp ↦
    (ZMod.intCast_eq_intCast_iff_dvd_sub A B ℓ).mp (hℓ hp)).symm
end Int
end
end

-- TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
section
section
open Matrix
namespace TauCeti.Matrix
theorem det_smul_sub_smul_one_fin_two {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (r s : R) :
    (r • M - s • (1 : Matrix (Fin 2) (Fin 2) R)).det
      = M.det * r ^ 2 - M.trace * (r * s) + s ^ 2 := by
  have hlit : r • M - s • (1 : Matrix (Fin 2) (Fin 2) R)
      = !![r * M 0 0 - s, r * M 0 1; r * M 1 0, r * M 1 1 - s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hlit, det_fin_two_of, det_fin_two M, trace_fin_two M]
  ring
theorem det_smul_sub_smul_one_of_card_eq_two {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (M : Matrix n n R) (hn : Fintype.card n = 2) (r s : R) :
    (r • M - s • (1 : Matrix n n R)).det = M.det * r ^ 2 - M.trace * (r * s) + s ^ 2 := by
  let e : n ≃ Fin 2 := Fintype.equivFinOfCardEq hn
  have hsub : (r • M - s • (1 : Matrix n n R)).submatrix e.symm e.symm
      = r • M.submatrix e.symm e.symm - s • (1 : Matrix (Fin 2) (Fin 2) R) := by
    simp [Matrix.submatrix_sub, Matrix.submatrix_smul]
  have htr : (M.submatrix e.symm e.symm).trace = M.trace :=
    Equiv.sum_comp e.symm fun j => M j j
  rw [← det_submatrix_equiv_self e.symm, hsub, det_smul_sub_smul_one_fin_two,
    det_submatrix_equiv_self e.symm, htr]
end TauCeti.Matrix
namespace Matrix
theorem det_one_sub_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    (1 - M).det = 1 - M.trace + M.det := by
  have h := TauCeti.Matrix.det_smul_sub_smul_one_fin_two M (-1) (-1)
  simp only [neg_smul, one_smul, sub_neg_eq_add, neg_add_eq_sub] at h
  rw [h]
  ring
theorem det_one_add_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    (1 + M).det = 1 + M.trace + M.det := by
  have h := TauCeti.Matrix.det_smul_sub_smul_one_fin_two M 1 (-1)
  simp only [one_smul, neg_smul, sub_neg_eq_add, add_comm M] at h
  rw [h]
  ring
end Matrix
end
end
