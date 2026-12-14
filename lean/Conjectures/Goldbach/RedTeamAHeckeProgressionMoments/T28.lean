import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Formula
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T27

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
section
section
namespace WeierstrassCurve.Affine
open Point
variable {F : Type*} [Field F] [DecidableEq F] {W : Affine F} {e t x y : F}
theorem Point.some_add_self_eq_zero_iff (h : W.Nonsingular x y) :
    some x y h + some x y h = 0 ↔ W.polynomialY.evalEval x y = 0 := by
  refine ⟨fun hS ↦ by_contra fun hy ↦ ?_, fun hy ↦ add_self_of_Y_eq (evalEval_polynomialY_eq_zero_iff.1 hy)⟩
  rw [add_self_of_Y_ne (mt evalEval_polynomialY_eq_zero_iff.2 hy)] at hS
  exact some_ne_zero _ hS
theorem Point.some_mem_torsionBy_two (h : W.Nonsingular x y)
    (hy : W.polynomialY.evalEval x y = 0) : some x y h ∈ AddSubgroup.torsionBy W.Point (2 : ℕ) := by
  rw [AddSubgroup.torsionBy.nsmul_iff, two_nsmul, (some_add_self_eq_zero_iff h).2 hy]
theorem Point.eq_zero_or_eq_or_exists_of_add_self_eq_zero (hT : W.Nonsingular e t)
    (hψ : W.polynomialY.evalEval e t = 0) {S : W.Point} (hS : S + S = 0) :
    S = 0 ∨ S = some e t hT ∨ ∃ (e₀ t₀ : F) (hT₀ : W.Nonsingular e₀ t₀),
      W.polynomialY.evalEval e₀ t₀ = 0 ∧ e₀ ≠ e ∧ S = some e₀ t₀ hT₀ := by
  rcases S with _ | ⟨e₀, t₀, hT₀⟩
  · exact Or.inl rfl
  have hψ₀ := (some_add_self_eq_zero_iff hT₀).1 hS
  by_cases he : e₀ = e
  · subst he
    obtain rfl := Y_eq_of_evalEval_polynomialY_eq_zero hT.1 hψ hT₀.1
    exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨e₀, t₀, hT₀, hψ₀, he, rfl⟩)
theorem Point.xCoord_add_sub_mul_sub (hT : W.Nonsingular e t) (hψ : W.polynomialY.evalEval e t = 0)
    (h : W.Nonsingular x y) (hx : x ≠ e) :
    ((some x y h + some e t hT).xCoord - e) * (x - e) = -W.polynomialX.evalEval e t := by
  have key : (y - t) / (x - e) * (x - e) = y - t := div_mul_cancel₀ _ (sub_ne_zero.2 hx)
  have h₁ := (equation_iff ..).1 h.1
  have h₂ := (equation_iff ..).1 hT.1
  rw [evalEval_polynomialY] at hψ
  rw [add_of_X_ne hx, xCoord_some, slope_of_X_ne hx, evalEval_polynomialX]
  set ℓ := (y - t) / (x - e)
  apply mul_left_cancel₀ (sub_ne_zero.2 hx)
  simp only [addX]
  linear_combination h₁ - h₂ + (ℓ * (x - e) + (y - t) + W.a₁ * (x - e)) * key - (y - t) * hψ
theorem Point.evalEval_polynomialY_add_mul_sub (hT : W.Nonsingular e t)
    (hψ : W.polynomialY.evalEval e t = 0) (h : W.Nonsingular x y) (hx : x ≠ e) :
    W.polynomialY.evalEval (some x y h + some e t hT).xCoord (some x y h + some e t hT).yCoord *
        (x - e) =
      -W.polynomialY.evalEval x y * ((some x y h + some e t hT).xCoord - e) := by
  have key : (y - t) / (x - e) * (x - e) = y - t := div_mul_cancel₀ _ (sub_ne_zero.2 hx)
  rw [evalEval_polynomialY] at hψ
  rw [add_of_X_ne hx, xCoord_some, yCoord_some, slope_of_X_ne hx, evalEval_polynomialY,
    evalEval_polynomialY]
  set ℓ := (y - t) / (x - e)
  simp only [addY, addX, negAddY, negY]
  linear_combination (ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x - e - x) * hψ -
    2 * (ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x - e - x) * key
theorem Point.xCoord_add_self_sub_mul_sq (hT : W.Equation e t) (hψ : W.polynomialY.evalEval e t = 0)
    (h : W.Nonsingular x y) (hy : W.polynomialY.evalEval x y ≠ 0) :
    ((some x y h + some x y h).xCoord - e) * W.polynomialY.evalEval x y ^ 2 =
      ((x - e) ^ 2 + W.polynomialX.evalEval e t) ^ 2 := by
  have hne : y ≠ W.negY x y := mt evalEval_polynomialY_eq_zero_iff.2 hy
  have h₁ := (equation_iff ..).1 h.1
  have h₂ := (equation_iff ..).1 hT
  rw [evalEval_polynomialY] at hψ hy
  rw [add_self_of_Y_ne hne, xCoord_some, slope_of_Y_ne rfl hne, sub_negY, evalEval_polynomialY,
    evalEval_polynomialX]
  have key : (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃) *
      (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y :=
    div_mul_cancel₀ _ hy
  set ℓ := (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃)
  set ψ := 2 * y + W.a₁ * x + W.a₃
  set N := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
  simp only [addX]
  linear_combination (ℓ * ψ + N + W.a₁ * ψ) * key -
    (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x + 4 * e) * h₁ + (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x + 4 * e) * h₂ +
    (-(2 * x + e + W.a₂) * (2 * t + W.a₁ * e + W.a₃) -
      W.a₁ * ((x - e) ^ 2 - (3 * e ^ 2 + 2 * W.a₂ * e + W.a₄ - W.a₁ * t))) * hψ
theorem Point.evalEval_polynomialY_add_ne_zero (h : W.Nonsingular x y)
    (hy : W.polynomialY.evalEval x y ≠ 0) {S : W.Point} (hS : S + S = 0) :
    W.polynomialY.evalEval (some x y h + S).xCoord (some x y h + S).yCoord ≠ 0 := by
  rcases S with _ | ⟨e₀, t₀, hT₀⟩
  · rwa [← zero_def, add_zero, xCoord_some, yCoord_some]
  have hψ₀ := (some_add_self_eq_zero_iff hT₀).1 hS
  have hx := X_ne_of_evalEval_polynomialY_ne_zero hT₀.1 hψ₀ h.1 hy
  have hA := xCoord_add_sub_mul_sub hT₀ hψ₀ h hx
  have hB := evalEval_polynomialY_add_mul_sub hT₀ hψ₀ h hx
  have hc : W.polynomialX.evalEval e₀ t₀ ≠ 0 := hT₀.2.resolve_right (not_not.2 hψ₀)
  intro h0
  rw [h0, zero_mul, neg_mul, zero_eq_neg, mul_eq_zero] at hB
  refine hB.elim hy fun hx' ↦ hc ?_
  rw [hx', zero_mul, zero_eq_neg] at hA
  exact hA
theorem Point.sq_xCoord_add_sub_add_evalEval_polynomialX_div (hT : W.Nonsingular e t)
    (hψ : W.polynomialY.evalEval e t = 0) (h : W.Nonsingular x y)
    (hy : W.polynomialY.evalEval x y ≠ 0) {S : W.Point} (hS : S + S = 0) :
    (((some x y h + S).xCoord - e) ^ 2 + W.polynomialX.evalEval e t) /
        W.polynomialY.evalEval (some x y h + S).xCoord (some x y h + S).yCoord =
      (if S = 0 ∨ S = some e t hT then 1 else -1) *
        (((x - e) ^ 2 + W.polynomialX.evalEval e t) / W.polynomialY.evalEval x y) := by
  have hy' := evalEval_polynomialY_add_ne_zero h hy hS
  rcases eq_zero_or_eq_or_exists_of_add_self_eq_zero hT hψ hS with
    rfl | rfl | ⟨e₀, t₀, hT₀, hψ₀, he, rfl⟩
  · simp
  · rw [ite_eq_left (Or.inr rfl), one_mul, div_eq_div_iff hy' hy]
    have hx := X_ne_of_evalEval_polynomialY_ne_zero hT.1 hψ h.1 hy
    have hA := xCoord_add_sub_mul_sub hT hψ h hx
    have hB := evalEval_polynomialY_add_mul_sub hT hψ h hx
    set x' := (some x y h + some e t hT).xCoord
    set ψ := W.polynomialY.evalEval x y
    set c := W.polynomialX.evalEval e t
    apply mul_left_cancel₀ (sub_ne_zero.2 hx)
    linear_combination -((x - e) ^ 2 + c) * hB + ψ * ((x - e) + (x' - e)) * hA
  · rw [ite_eq_right (by simp [he]), neg_one_mul, ← neg_div, div_eq_div_iff hy' hy]
    have hx := X_ne_of_evalEval_polynomialY_ne_zero hT₀.1 hψ₀ h.1 hy
    have hA := xCoord_add_sub_mul_sub hT₀ hψ₀ h hx
    have hB := evalEval_polynomialY_add_mul_sub hT₀ hψ₀ h hx
    have hC := evalEval_polynomialX_add_evalEval_polynomialX hT.1 hψ hT₀.1 hψ₀ he
    set x' := (some x y h + some e₀ t₀ hT₀).xCoord
    set ψ := W.polynomialY.evalEval x y
    set c := W.polynomialX.evalEval e t
    apply mul_left_cancel₀ (sub_ne_zero.2 hx)
    linear_combination ((x - e) ^ 2 + c) * hB + ψ * ((x - e₀) - (x' - e₀)) * hC -
      ψ * ((x - e₀) - (x' - e₀)) * hA
theorem Point.xCoord_add_sub (hT : W.Nonsingular e t) (hψ : W.polynomialY.evalEval e t = 0)
    (h : W.Nonsingular x y) (hy : W.polynomialY.evalEval x y ≠ 0)
    (hx2 : (x - e) ^ 2 + W.polynomialX.evalEval e t = 0) {S : W.Point} (hS : S + S = 0) :
    (some x y h + S).xCoord - e = (if S = 0 ∨ S = some e t hT then 1 else -1) * (x - e) := by
  rcases eq_zero_or_eq_or_exists_of_add_self_eq_zero hT hψ hS with
    rfl | rfl | ⟨e₀, t₀, hT₀, hψ₀, he, rfl⟩
  · simp
  · rw [ite_eq_left (Or.inr rfl), one_mul]
    have hx := X_ne_of_evalEval_polynomialY_ne_zero hT.1 hψ h.1 hy
    have hA := xCoord_add_sub_mul_sub hT hψ h hx
    apply mul_right_cancel₀ (sub_ne_zero.2 hx)
    linear_combination hA - hx2
  · rw [ite_eq_right (by simp [he]), neg_one_mul]
    have hx := X_ne_of_evalEval_polynomialY_ne_zero hT₀.1 hψ₀ h.1 hy
    have hA := xCoord_add_sub_mul_sub hT₀ hψ₀ h hx
    have hC := evalEval_polynomialX_add_evalEval_polynomialX hT.1 hψ hT₀.1 hψ₀ he
    apply mul_right_cancel₀ (sub_ne_zero.2 hx)
    linear_combination hA - hC + hx2
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
section
section
noncomputable section
open Polynomial
open scoped Polynomial.Bivariate
namespace WeierstrassCurve.Universal.Affine
variable {m n : ℤ}
def smulX (n : ℤ) : Universal.Field :=
  polyToField (curve.φ n) / polyToField (curve.ψ n) ^ 2
def smulY (n : ℤ) : Universal.Field :=
  polyToField (curve.ω n) / polyToField (curve.ψ n) ^ 3
theorem smulX_def (n : ℤ) : smulX n = polyToField (curve.φ n) / polyToField (curve.ψ n) ^ 2 := (rfl)
theorem smulY_def (n : ℤ) : smulY n = polyToField (curve.ω n) / polyToField (curve.ψ n) ^ 3 := (rfl)
@[simp] lemma smulX_zero : smulX 0 = 0 := by simp [smulX_def]
@[simp] lemma smulY_zero : smulY 0 = 0 := by simp [smulY_def]
@[simp] lemma smulX_one : smulX 1 = polyToField (C X) := by simp [smulX_def]
@[simp] lemma smulY_one : smulY 1 = polyToField Y := by simp [smulY_def]
lemma smulX_eq (hn : n ≠ 0) :
    smulX n = smulX 1 - polyToField (curve.ψ (n + 1)) * polyToField (curve.ψ (n - 1)) /
      polyToField (curve.ψ n) ^ 2 := by
  have hψ : polyToField (curve.ψ n) ≠ 0 := polyToField_ψ_ne_zero hn
  have h : curve.φ n + curve.ψ (n + 1) * curve.ψ (n - 1) = C X * curve.ψ n ^ 2 := by
    rw [WeierstrassCurve.φ]
    ring
  have hF := congrArg polyToField h
  simp only [map_add polyToField, map_mul polyToField, map_pow polyToField] at hF
  rw [smulX_def, smulX_one]
  field_simp
  linear_combination hF
lemma smulX_two : smulX 2 = smulX 1 - polyToField (curve.ψ 3) / polyToField (curve.ψ 2) ^ 2 := by
  simp [smulX_eq two_ne_zero]
lemma smulX_sub_smulX (hm : m ≠ 0) (hn : n ≠ 0) :
    smulX m - smulX n = polyToField (curve.ψ (n + m)) * polyToField (curve.ψ (n - m)) /
      (polyToField (curve.ψ n) * polyToField (curve.ψ m)) ^ 2 := by
  have key := isEllipticNet_polyToField_ψ n m 1 0
  simp only [IsEllipticNet.rel, add_zero, ψ_one, map_one] at key
  rw [smulX_eq hm, smulX_eq hn, sub_sub_sub_cancel_left,
    div_sub_div _ _ (pow_ne_zero 2 (polyToField_ψ_ne_zero hn))
      (pow_ne_zero 2 (polyToField_ψ_ne_zero hm)), mul_pow]
  congr 1
  linear_combination -key
@[simp] lemma smulX_neg : smulX (-n) = smulX n := by simp [smulX_def]
@[simp] lemma smulY_neg (h0 : n ≠ 0) :
    smulY (-n) = pointedCurve.toAffine.negY (smulX n) (smulY n) := by
  have key := WeierstrassCurve.Jacobian.negY_of_Z_ne_zero (W := pointedCurve)
    (P := ![polyToField (curve.φ n), polyToField (curve.ω n), polyToField (curve.ψ n)])
    (by simpa using polyToField_ψ_ne_zero h0)
  simp only [WeierstrassCurve.Jacobian.negY_eq, pointedCurve_a₁, pointedCurve_a₃, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at key
  refine .trans ?_ key
  rw [smulY_def, ψ_neg, ω_neg]
  simp only [map_add polyToField, map_mul polyToField, map_pow polyToField, map_neg polyToField]
  ring
@[simp] lemma smulX_ne_zero (h0 : n ≠ 0) : smulX n ≠ 0 :=
  div_ne_zero polyToField_φ_ne_zero (pow_ne_zero _ <| polyToField_ψ_ne_zero h0)
lemma smulX_ne_smulX (ne : m ≠ n) (ne_neg : m ≠ -n) : smulX m ≠ smulX n := by
  obtain rfl | hm := eq_or_ne m 0
  · simpa using (smulX_ne_zero ne.symm).symm
  obtain rfl | hn := eq_or_ne n 0
  · simpa using smulX_ne_zero ne
  rw [← sub_ne_zero, smulX_sub_smulX hm hn]
  refine div_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ <| mul_ne_zero ?_ ?_) <;>
    apply polyToField_ψ_ne_zero <;> omega
@[simp] lemma smulX_eq_smulX_iff : smulX m = smulX n ↔ m = n ∨ m = -n := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · contrapose! h
    exact smulX_ne_smulX h.1 h.2
  · rintro (rfl | rfl)
    exacts [rfl, smulX_neg]
lemma smulY_sub_negY (h0 : n ≠ 0) :
    smulY n - pointedCurve.toAffine.negY (smulX n) (smulY n) =
      polyToField (curve.ψ (2 * n)) / polyToField (curve.ψ n) ^ 4 := by
  have hψ : polyToField (curve.ψ n) ≠ 0 := polyToField_ψ_ne_zero h0
  have h : curve.ψ n * (2 * curve.ω n + CC curve.a₁ * curve.φ n * curve.ψ n
      + CC curve.a₃ * curve.ψ n ^ 3) = curve.ψ (2 * n) := by rw [ω_spec, ψ_mul_ψc]
  have hF := congrArg polyToField h
  simp only [map_mul polyToField, map_add polyToField, map_pow polyToField, map_ofNat] at hF
  rw [← smulY_neg h0, smulY_def, smulY_def, ψ_neg, ω_neg]
  simp only [map_add polyToField, map_mul polyToField, map_pow polyToField, map_neg polyToField]
  field_simp
  linear_combination hF
lemma smulY_ne_negY (h0 : n ≠ 0) :
    smulY n ≠ pointedCurve.toAffine.negY (smulX n) (smulY n) := by
  rw [← sub_ne_zero, smulY_sub_negY h0]
  exact div_ne_zero (polyToField_ψ_ne_zero (by omega))
    (pow_ne_zero _ (polyToField_ψ_ne_zero h0))
def slopeOne : Universal.Field :=
  pointedCurve.toAffine.slope (smulX 1) (smulX 1) (smulY 1) (smulY 1)
theorem slopeOne_def :
    slopeOne = pointedCurve.toAffine.slope (smulX 1) (smulX 1) (smulY 1) (smulY 1) := (rfl)
lemma slopeOne_eq_neg_div :
    slopeOne = -polyToField curve.polynomialX / polyToField (curve.ψ 2) := by
  have h : curve.polynomialX
      = CC curve.a₁ * Y - (3 * C X ^ 2 + 2 * CC curve.a₂ * C X + CC curve.a₄) := by
    simp_rw [Affine.polynomialX, CC]
    simp only [map_ofNat, C_add, C_mul, C_pow]
  have hgap : smulY 1 - pointedCurve.toAffine.negY (smulX 1) (smulY 1) =
      polyToField (curve.ψ 2) := by
    rw [smulY_sub_negY one_ne_zero, mul_one, ψ_one, map_one, one_pow, div_one]
  rw [slopeOne_def, Affine.slope_of_Y_ne rfl (smulY_ne_negY one_ne_zero), hgap, h,
    smulX_one, smulY_one, pointedCurve_a₁, pointedCurve_a₂, pointedCurve_a₄]
  simp only [map_add polyToField, map_sub polyToField, map_mul polyToField,
    map_pow polyToField, map_ofNat]
  ring
lemma addX_smul_one_smul_one :
    pointedCurve.toAffine.addX (smulX 1) (smulX 1) slopeOne = smulX 2 := by
  have hψ₂ : polyToField (curve.ψ 2) ≠ 0 := polyToField_ψ_ne_zero two_ne_zero
  have hF := congrArg polyToField (C_Ψ₃ curve)
  simp only [map_sub polyToField, map_add polyToField, map_mul polyToField, map_pow polyToField,
    map_ofNat, polyToField_Ψ₂Sq, polyToField_polynomial, ← ψ_three, ← ψ_two] at hF
  rw [Affine.addX, slopeOne_eq_neg_div, smulX_two, smulX_one, pointedCurve_a₁, pointedCurve_a₂]
  field_simp
  linear_combination hF
lemma addY_smul_one_smul_one :
    pointedCurve.toAffine.addY (smulX 1) (smulX 1) (smulY 1) slopeOne = smulY 2 := by
  have hψ₂ : polyToField (curve.ψ 2) ≠ 0 := polyToField_ψ_ne_zero two_ne_zero
  have hY : Affine.polynomialY curve = curve.ψ 2 := by rw [ψ_two, ψ₂]
  have hneg : Affine.negPolynomial curve
      = -(Y : Poly) - (CC curve.a₁ * C X + CC curve.a₃) := by
    rw [Affine.negPolynomial]
    simp only [C_add, C_mul]
  have hF := congrArg polyToField (ω_def curve 2)
  simp only [reducedInvarDenom_two, complEDS₂Aux_two, one_mul, sub_zero, hY, hneg, ← ψ_three,
    map_add polyToField, map_sub polyToField, map_mul polyToField, map_pow polyToField,
    map_neg polyToField, polyToField_polynomial, mul_zero] at hF
  rw [Affine.addY, Affine.negAddY, addX_smul_one_smul_one, smulY_one, smulX_two, smulX_one,
    slopeOne_eq_neg_div, Affine.negY, pointedCurve_a₁, pointedCurve_a₃, smulY_def 2, hF]
  field_simp
  ring
lemma smulX_sub_sub_smulX_add (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    smulX (n - m) - smulX (n + m) =
      polyToField (curve.ψ (2 * n)) * polyToField (curve.ψ (2 * m)) /
        (polyToField (curve.ψ (n + m)) * polyToField (curve.ψ (n - m))) ^ 2 := by
  rw [smulX_sub_smulX sub_ne add_ne]
  simp only [show n + m + (n - m) = 2 * n by ring, show n + m - (n - m) = 2 * m by ring]
lemma smulX_add (hm : m ≠ 0) (hn : n ≠ 0) (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    smulX (n + m) = smulX (n - m) -
      (smulY n - pointedCurve.toAffine.negY (smulX n) (smulY n)) *
        (smulY m - pointedCurve.toAffine.negY (smulX m) (smulY m)) / (smulX m - smulX n) ^ 2 := by
  have hψm : polyToField (curve.ψ m) ≠ 0 := polyToField_ψ_ne_zero hm
  have hψn : polyToField (curve.ψ n) ≠ 0 := polyToField_ψ_ne_zero hn
  have hψa : polyToField (curve.ψ (n + m)) ≠ 0 := polyToField_ψ_ne_zero add_ne
  have hψs : polyToField (curve.ψ (n - m)) ≠ 0 := polyToField_ψ_ne_zero sub_ne
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', smulY_sub_negY hm, smulY_sub_negY hn,
    smulX_sub_smulX hm hn, smulX_sub_sub_smulX_add add_ne sub_ne]
  field_simp
lemma smulY_add_sub_negY (hm : m ≠ 0) (hn : n ≠ 0) (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    smulY (n + m) - pointedCurve.toAffine.negY (smulX (n + m)) (smulY (n + m)) =
      ((smulY m - pointedCurve.toAffine.negY (smulX m) (smulY m)) * (smulX n - smulX (n + m)) -
        (smulY n - pointedCurve.toAffine.negY (smulX n) (smulY n)) * (smulX m - smulX (n + m))) /
          (smulX m - smulX n) := by
  have hψm : polyToField (curve.ψ m) ≠ 0 := polyToField_ψ_ne_zero hm
  have hψn : polyToField (curve.ψ n) ≠ 0 := polyToField_ψ_ne_zero hn
  have hψa : polyToField (curve.ψ (n + m)) ≠ 0 := polyToField_ψ_ne_zero add_ne
  have hψs : polyToField (curve.ψ (n - m)) ≠ 0 := polyToField_ψ_ne_zero sub_ne
  have hnet := isEllipticNet_polyToField_ψ (n + m) n (n - m) m
  simp only [IsEllipticNet.rel] at hnet
  have key : polyToField (curve.ψ (2 * (n + m))) * polyToField (curve.ψ (n - m)) *
        polyToField (curve.ψ n) * polyToField (curve.ψ m) =
      (polyToField (curve.ψ (2 * n + m)) * polyToField (curve.ψ (2 * m)) *
          polyToField (curve.ψ n) -
        polyToField (curve.ψ (n + 2 * m)) * polyToField (curve.ψ (2 * n)) *
          polyToField (curve.ψ m)) * polyToField (curve.ψ (n + m)) := by
    linear_combination (norm := ring_nf) hnet
  simp_rw [smulY_sub_negY add_ne, smulY_sub_negY hm, smulY_sub_negY hn, smulX_sub_smulX hn add_ne,
    smulX_sub_smulX hm add_ne, smulX_sub_smulX hm hn, add_sub_cancel_left, add_sub_cancel_right]
  field_simp
  linear_combination (norm := ring_nf) key
private lemma eq_of_sub_negY_eq {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (W : WeierstrassCurve.Affine F) {x z₁ z₂ : F}
    (h : z₁ - W.negY x z₁ = z₂ - W.negY x z₂) : z₁ = z₂ := by
  simp only [Affine.negY] at h
  have h2z : (2 : F) * z₁ = 2 * z₂ := by linear_combination h
  exact mul_left_cancel₀ h2 h2z
theorem zsmul_point_eq_smulX_smulY : n ≠ 0 →
    ∃ h : Affine.Nonsingular pointedCurve.toAffine (smulX n) (smulY n),
      n • point = .some _ _ h := by
  induction n using Int.negInduction with
  | nat n =>
    refine n.strong_induction_on fun n ih h0 ↦ ?_
    obtain _ | _ | _ | n := n
    · exact (h0 rfl).elim
    · simp_rw [zero_add, Nat.cast_one, one_zsmul, smulX_one, smulY_one]
      exact ⟨Affine.equation_iff_nonsingular.mp equation_point, Affine.point_def⟩
    all_goals obtain ⟨ns, eq⟩ :
        ∃ h : Affine.Nonsingular pointedCurve.toAffine (smulX 1) (smulY 1),
          (1 : ℤ) • point = .some _ _ h := ih 1 (by omega) one_ne_zero
    · rw [show ((0 + 1 + 1 : ℕ) : ℤ) = 2 by norm_num, ← addX_smul_one_smul_one,
        ← addY_smul_one_smul_one, show (2 : ℤ) = 1 + 1 by norm_num, add_zsmul, eq]
      exact ⟨Affine.nonsingular_add ns ns fun h ↦ smulY_ne_negY one_ne_zero h.2,
        Affine.Point.add_self_of_Y_ne (smulY_ne_negY one_ne_zero)⟩
    set n2 := n + 1 + 1
    obtain ⟨ns2, eq2⟩ := ih n2 (by omega) (by omega)
    have ne : smulX n2 ≠ smulX 1 := smulX_ne_smulX (by omega) (by omega)
    obtain ⟨ns1, eq1⟩ := ih (n + 1) (by omega) (by omega)
    simp_rw [show ((n + 1 : ℕ) : ℤ) = (n2 : ℤ) + (-1 : ℤ) by omega, add_zsmul, neg_smul] at eq1
    rw [eq2, eq, Affine.Point.neg_some, Affine.Point.add_of_X_ne ne,
      Affine.Point.some.injEq] at eq1
    let _U := pointedCurve.toAffine
    let L := _U.slope (smulX n2) (smulX 1) (smulY n2) (smulY 1)
    have X_eq : smulX ((n2 : ℤ) + 1) = _U.addX (smulX n2) (smulX 1) L := by
      rw [smulX_add one_ne_zero (by omega) (by omega) (by omega),
        Affine.addX_eq_addX_negY_sub _ _ ne, sub_eq_add_neg (n2 : ℤ), ← eq1.1]
    have hfact₁ :=
      smulY_add_sub_negY (n := n2) (m := 1) one_ne_zero (by omega) (by omega) (by omega)
    have hfact₂ := _U.addY_sub_negY_addY (x₁ := smulX n2) (x₂ := smulX 1) (smulY n2) (smulY 1) ne
    have Y_eq : smulY ((n2 : ℤ) + 1) = _U.addY (smulX n2) (smulX 1) (smulY n2) L :=
      eq_of_sub_negY_eq two_ne_zero _U (x := _U.addX (smulX n2) (smulX 1) L) <| by
        simp only at hfact₂
        rw [X_eq] at hfact₁
        rw [hfact₁, hfact₂]
    rw [show ((n + 1 + 1 + 1 : ℕ) : ℤ) = (n2 : ℤ) + 1 by omega, X_eq, Y_eq, add_zsmul, eq, eq2]
    exact ⟨Affine.nonsingular_add ns2 ns fun h ↦ ne h.1, Affine.Point.add_of_X_ne ne⟩
  | neg ih n =>
    rw [neg_ne_zero]
    intro h0
    obtain ⟨ns, eq⟩ := ih n h0
    simp_rw [smulX_neg, smulY_neg h0, neg_smul, eq, Affine.Point.neg_some]
    exact ⟨(Affine.nonsingular_neg ..).mpr ns, trivial⟩
lemma zsmul_point_ne_zero (h0 : n ≠ 0) : n • point ≠ 0 := by
  obtain ⟨ns, eq⟩ := zsmul_point_eq_smulX_smulY h0
  rw [eq]
  exact Affine.Point.some_ne_zero ns
end WeierstrassCurve.Universal.Affine
namespace WeierstrassCurve.Universal.Jacobian
open WeierstrassCurve.Jacobian
variable {m n : ℤ}
lemma zsmul_point_ne_zero (h0 : n ≠ 0) : n • Jacobian.point ≠ 0 := by
  rw [Jacobian.point_def, ← Point.toAffineAddEquiv_symm_apply,
    ← map_zsmul (Point.toAffineAddEquiv _).symm, Ne,
    map_eq_zero_iff _ (Point.toAffineAddEquiv _).symm.injective]
  exact Universal.Affine.zsmul_point_ne_zero h0
lemma zsmul_point_injective : Function.Injective fun n : ℤ ↦ n • Jacobian.point :=
  injective_zsmul_iff_not_isOfFinAddOrder.mpr fun h ↦
    let ⟨_k, hk, hz⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp h
    zsmul_point_ne_zero hk hz
abbrev smulPoly (n : ℤ) : Fin 3 → Poly := ![curve.φ n, curve.ω n, curve.ψ n]
abbrev smulRing (n : ℤ) : Fin 3 → Universal.Ring := AdjoinRoot.mk _ ∘ smulPoly n
abbrev smulField (n : ℤ) : Fin 3 → Universal.Field := polyToField ∘ smulPoly n
lemma smulField_Z (n : ℤ) : smulField n (2 : Fin 3) = polyToField (curve.ψ n) := by
  rw [smulField, comp_fin3]
  exact (fin3_def_ext ..).2.2
@[simp]
lemma algebraMap_comp_smulRing (n : ℤ) : algebraMap _ _ ∘ smulRing n = smulField n := by
  ext i
  fin_cases i <;> simp [polyToField_apply]
theorem zsmul_point_eq_smulField : (n • Jacobian.point).point = ⟦smulField n⟧ := by
  rw [← fin3_def (smulField n)]
  simp_rw [smulField, smulPoly, Function.comp_def, fin3_def_ext]
  obtain rfl | hn := eq_or_ne n 0
  · simp_rw [zero_zsmul, φ_zero, ω_zero, ψ_zero, map_zero, map_one]
    rfl
  obtain ⟨ns, eq⟩ := Universal.Affine.zsmul_point_eq_smulX_smulY hn
  rw [Jacobian.point_def, ← Point.toAffineAddEquiv_symm_apply,
    ← map_zsmul (Point.toAffineAddEquiv _).symm, eq]
  have hψ : polyToField (curve.ψ n) ≠ 0 := polyToField_ψ_ne_zero hn
  refine Quotient.sound ⟨.mk0 _ (inv_ne_zero hψ), ?_⟩
  simp_rw [Units.smul_def, smul_fin3]
  ext i
  fin_cases i <;>
    simp [-polyToField_apply, Universal.Affine.smulX_def, Universal.Affine.smulY_def, hψ,
      inv_mul_eq_div]
@[simp] lemma smulPoly_zero : smulPoly 0 = ![1, 1, 0] := by simp [smulPoly]
@[simp] lemma smulRing_zero : smulRing 0 = ![1, 1, 0] := by
  simp [smulRing, comp_fin3]
@[simp] lemma smulField_zero : smulField 0 = ![1, 1, 0] := by
  simp [smulField, comp_fin3]
lemma dblZ_smulPoly : dblZ curvePoly (smulPoly n) = curve.ψ (2 * n) := by
  have key : 2 * curve.ω n + curvePoly.a₁ * curve.φ n * curve.ψ n
      + curvePoly.a₃ * curve.ψ n ^ 3 = curve.ψc n := curve.ω_spec n
  rw [← ψ_mul_ψc, ← key]
  simp only [dblZ, smulPoly, negY_eq, fin3_def_ext]
  ring
lemma nonsingular_smulField : Nonsingular pointedCurve (smulField n) := by
  rw [← nonsingularLift_iff]
  simpa only [zsmul_point_eq_smulField] using (n • Jacobian.point).nonsingular
lemma dblXYZ_smulField : dblXYZ pointedCurve (smulField n) = smulField (2 * n) := by
  obtain rfl | hn := eq_or_ne n 0
  · rw [mul_zero, dblXYZ_of_Z_eq_zero nonsingular_smulField.1 (by simp), smulField_zero]
    simp
  refine (equiv_iff_eq_of_Z_eq ?_ (polyToField_ψ_ne_zero (mul_ne_zero two_ne_zero hn))).mp
    (Quotient.exact ?_)
  · rw [dblXYZ_Z, smulField_Z, ← dblZ_smulPoly, ← map_dblZ polyToField (smulPoly n)]
    simp only [map_polyToField]
  · have h2 : ((2 : ℤ) • (n • Jacobian.point)).point = ⟦dblXYZ pointedCurve (smulField n)⟧ := by
      rw [two_zsmul, Point.add_point, zsmul_point_eq_smulField, addMap_eq, add_self]
    exact h2.symm.trans <|
      (congrArg Point.point (mul_zsmul Jacobian.point 2 n).symm).trans zsmul_point_eq_smulField
lemma dblXYZ_smulRing : dblXYZ curveRing (smulRing n) = smulRing (2 * n) := by
  refine (IsFractionRing.injective Universal.Ring Universal.Field).comp_left ?_
  beta_reduce
  rw [← map_dblXYZ]
  simp only [algebraMap_comp_smulRing]
  exact dblXYZ_smulField
lemma addZ_smulPoly : addZ (smulPoly m) (smulPoly n) = curve.ψ (n + m) * curve.ψ (n - m) := by
  have key := curve.isEllipticNet_ψ.isEllipticSequence n m 1
  simp only [IsEllipticNet.rel, add_zero, ψ_one] at key
  symm
  rw [← sub_eq_zero, ← key, addZ]
  simp only [smulPoly, fin3_def_ext, WeierstrassCurve.φ]
  ring
@[simp] lemma smulPoly_neg : smulPoly (-n) = (-1 : Poly) • neg curvePoly (smulPoly n) := by
  funext i
  fin_cases i <;> simp [smulPoly, smul_fin3, neg, negY] <;> ring
@[simp] lemma smulRing_neg :
    smulRing (-n) = (-1 : Universal.Ring) • neg curveRing (smulRing n) := by
  simp_rw [smulRing, smulPoly_neg, comp_smul, ← WeierstrassCurve.Jacobian.map_neg, map_neg,
    map_one]
  rfl
@[simp] lemma smulField_neg :
    smulField (-n) = (-1 : Universal.Field) • neg pointedCurve (smulField n) := by
  rw [← algebraMap_comp_smulRing, smulRing_neg, comp_smul, ← WeierstrassCurve.Jacobian.map_neg,
    algebraMap_comp_smulRing, map_neg, map_one]
  rfl
lemma addXYZ_smulField :
    addXYZ pointedCurve (smulField m) (smulField n) =
      polyToField (curve.ψ (n - m)) • smulField (n + m) := by
  obtain rfl | h := eq_or_ne m n
  · rw [sub_self, ψ_zero, map_zero, addXYZ_self nonsingular_smulField.1, smul_fin3]
    simp
  obtain rfl | ne_neg := eq_or_ne n (-m)
  · rw [← one_smul Universal.Field (smulField m), smulField_neg, neg_add_cancel, addXYZ_smul,
      one_mul, neg_one_sq, addXYZ_neg nonsingular_smulField.1, one_smul,
      show (-m - m : ℤ) = -(2 * m) by ring, ψ_neg, map_neg polyToField, ← dblZ_smulPoly,
      ← map_dblZ polyToField (smulPoly m), smulField_zero]
    simp only [map_polyToField]
  refine (equiv_iff_eq_of_Z_eq ?_ ?_).mp (Quotient.exact ?_)
  · rw [addXYZ_Z,
      (smul_fin3_ext (smulField (n + m)) (polyToField (curve.ψ (n - m)))).2.2, smulField_Z]
    have hF := congrArg polyToField (addZ_smulPoly (m := m) (n := n))
    simp only [addZ, smulPoly, smulField, Function.comp_def, map_sub polyToField,
      map_mul polyToField, map_pow polyToField] at hF ⊢
    linear_combination hF
  · rw [(smul_fin3_ext (smulField (n + m)) (polyToField (curve.ψ (n - m)))).2.2, smulField_Z]
    exact mul_ne_zero (polyToField_ψ_ne_zero (by omega)) (polyToField_ψ_ne_zero (by omega))
  · have hne : ¬ smulField m ≈ smulField n := fun hequiv ↦ h <| zsmul_point_injective <|
      Point.ext_iff.mpr <| by
        rw [zsmul_point_eq_smulField, zsmul_point_eq_smulField]
        exact Quotient.sound hequiv
    have hadd : (m • Jacobian.point + n • Jacobian.point).point
        = ⟦addXYZ pointedCurve (smulField m) (smulField n)⟧ := by
      rw [Point.add_point, zsmul_point_eq_smulField, zsmul_point_eq_smulField, addMap_eq, add_of_not_equiv hne]
    rw [smul_eq _ (polyToField_ψ_ne_zero (sub_ne_zero_of_ne h.symm)).isUnit,
      ← zsmul_point_eq_smulField, add_comm, add_zsmul, hadd]
lemma addXYZ_smulRing :
    addXYZ curveRing (smulRing m) (smulRing n) =
      AdjoinRoot.mk curve.polynomial (curve.ψ (n - m)) • smulRing (n + m) := by
  refine (IsFractionRing.injective Universal.Ring Universal.Field).comp_left ?_
  beta_reduce
  rw [← map_addXYZ, comp_smul, ← polyToField_apply]
  simp only [algebraMap_comp_smulRing]
  exact addXYZ_smulField
end WeierstrassCurve.Universal.Jacobian
namespace WeierstrassCurve
open Universal WeierstrassCurve.Jacobian
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) {x y : R}
variable (x y) in
abbrev smulEval (n : ℤ) : Fin 3 → R := evalEval x y ∘ ![W.φ n, W.ω n, W.ψ n]
@[simp] lemma smulEval_zero : smulEval W x y 0 = ![1, 1, 0] := by
  simp [smulEval, comp_fin3, evalEval]
@[simp] lemma smulEval_one : smulEval W x y 1 = ![x, y, 1] := by
  simp [smulEval, comp_fin3, evalEval]
variable {W} (eqn : Affine.Equation W x y)
namespace Universal
@[simp] lemma ringEval_comp_smulRing (n : ℤ) :
    ringEval eqn ∘ Jacobian.smulRing n = smulEval W x y n := by
  funext i
  fin_cases i <;> simp [Jacobian.smulRing, smulEval, evalEval_φ, evalEval_ω, evalEval_ψ]
end Universal
@[simp] lemma smulEval_neg (n : ℤ) :
    smulEval W x y (-n) = (-1 : R) • Jacobian.neg W (smulEval W x y n) := by
  funext i
  fin_cases i <;> simp [smulEval, smul_fin3, Jacobian.neg, Jacobian.negY]; ring
include eqn in
lemma dblXYZ_smulEval (n : ℤ) : dblXYZ W (smulEval W x y n) = smulEval W x y (2 * n) := by
  simp_rw [← Universal.ringEval_comp_smulRing eqn, ← Jacobian.dblXYZ_smulRing, ← map_dblXYZ,
    map_ringEval]
include eqn in
lemma addXYZ_smulEval (m n : ℤ) :
    addXYZ W (smulEval W x y m) (smulEval W x y n) =
      evalEval x y (W.ψ (n - m)) • smulEval W x y (n + m) := by
  have hψ : ∀ k : ℤ, Universal.ringEval eqn (AdjoinRoot.mk _ (curve.ψ k)) = evalEval x y (W.ψ k) :=
    fun k ↦ congr_fun (Universal.ringEval_comp_smulRing eqn k) 2
  simp_rw [← Universal.ringEval_comp_smulRing eqn, ← hψ]
  rw [← comp_smul, ← Jacobian.addXYZ_smulRing, ← map_addXYZ]
  simp_rw [map_ringEval]
end WeierstrassCurve
namespace WeierstrassCurve
open Universal WeierstrassCurve.Jacobian
variable {F : Type*} [Field F] (W : WeierstrassCurve F)
theorem zsmul_point_eq_smulEval {x y : F} (h : Affine.Nonsingular W x y) (n : ℤ) :
    (n • Point.fromAffine (Affine.Point.some _ _ h)).point = ⟦smulEval W x y n⟧ := by
  induction n using Int.negInduction with
  | nat n =>
    refine n.strong_induction_on fun n ih ↦ ?_
    obtain _ | _ | n := n
    · rw [Nat.cast_zero, zero_smul, smulEval_zero]
      rfl
    · rw [Nat.cast_one, one_smul, smulEval_one]
      rfl
    obtain ⟨n, rfl | rfl⟩ := n.even_or_odd'
    · rw [show (2 * n + 1 + 1 : ℕ) = 2 * (n + 1) by omega, Nat.cast_mul, mul_smul, natCast_zsmul,
        two_nsmul, Point.add_point, ih _ (by omega), addMap_eq, add_self, dblXYZ_smulEval h.1]
      rfl
    · rw [show 2 * n + 1 + 1 + 1 = (n + 1) + (n + 1 + 1) by omega, Nat.cast_add, add_smul]
      have hne : (↑(n + 1) : ℤ) • Point.fromAffine (Affine.Point.some _ _ h) ≠
          (↑(n + 1 + 1) : ℤ) • Point.fromAffine (Affine.Point.some _ _ h) := by
        rw [ne_comm, ← sub_ne_zero, ← sub_smul]
        push_cast
        simp only [add_sub_cancel_left, one_smul]
        exact Point.fromAffine_some_ne_zero h
      have hnequiv : ¬ (smulEval W x y ↑(n + 1) ≈ smulEval W x y ↑(n + 1 + 1)) := by
        intro hequiv
        refine hne (Point.ext_iff.mpr ?_)
        rw [ih (n + 1) (by omega), ih (n + 1 + 1) (by omega)]
        exact Quotient.sound hequiv
      have hcast : ((n + 1 + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [Point.add_point, ih (n + 1) (by omega), ih (n + 1 + 1) (by omega), addMap_eq, add_of_not_equiv hnequiv, hcast, addXYZ_smulEval h.1, add_sub_cancel_left,
        WeierstrassCurve.ψ_one, Polynomial.evalEval_one, one_smul]
      congrm(⟦W.smulEval x y ?_⟧)
      ring
  | neg ih n =>
    simp_rw [neg_smul, Point.neg_point, ih n, eq_comm]
    refine Quotient.sound ⟨-1, ?_⟩
    simp_rw [smulEval_neg]
    rfl
theorem nonsingular_smulEval {x y : F} (h : Affine.Nonsingular W x y) (n : ℤ) :
    Jacobian.Nonsingular W.toAffine.toJacobian (smulEval W x y n) := by
  rw [← Jacobian.nonsingularLift_iff, ← zsmul_point_eq_smulEval W h n]
  exact (n • Jacobian.Point.fromAffine (Affine.Point.some _ _ h)).nonsingular
theorem zsmul_eq_zero_of_evalEval_ψ_eq_zero {x y : F}
    (hns : W.toAffine.Nonsingular x y) (n : ℤ) (hψ : (W.ψ n).evalEval x y = 0) :
    n • (Jacobian.Point.fromAffine (Affine.Point.some _ _ hns)) = 0 := by
  have heval := zsmul_point_eq_smulEval W hns n
  rw [Jacobian.Point.ext_iff, heval, Jacobian.Point.zero_point]
  exact Quotient.sound (Jacobian.equiv_zero_of_Z_eq_zero (nonsingular_smulEval W hns n) hψ)
theorem evalEval_ψ_eq_zero_of_zsmul_eq_zero {x y : F}
    (hns : W.toAffine.Nonsingular x y) (n : ℤ)
    (htors : n • (Jacobian.Point.fromAffine (Affine.Point.some _ _ hns)) = 0) :
    (W.ψ n).evalEval x y = 0 := by
  have heval := zsmul_point_eq_smulEval W hns n
  have hzero := Jacobian.Point.zero_point (W' := W.toJacobian)
  rw [Jacobian.Point.ext_iff] at htors
  rw [heval, hzero] at htors
  exact (Jacobian.Z_eq_zero_of_equiv (Quotient.exact htors)).mpr rfl
theorem eval_ΨSq_eq_zero_iff_zsmul_eq_zero {x y : F} (hns : W.toAffine.Nonsingular x y) (n : ℤ) :
    (W.ΨSq n).eval x = 0 ↔ n • (Jacobian.Point.fromAffine (Affine.Point.some _ _ hns)) = 0 := by
  rw [← evalEval_Ψ_sq_eq_eval_ΨSq W hns.left n, ← evalEval_ψ_eq_evalEval_Ψ W hns.left n,
    pow_eq_zero_iff two_ne_zero]
  exact ⟨zsmul_eq_zero_of_evalEval_ψ_eq_zero W hns n,
    evalEval_ψ_eq_zero_of_zsmul_eq_zero W hns n⟩
lemma zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero [DecidableEq F] {E : WeierstrassCurve F}
    {P : Affine.Point E.toAffine} {n : ℤ} :
    n • Jacobian.Point.fromAffine P = 0 ↔ n • P = 0 := by
  rw [← Jacobian.Point.toAffineAddEquiv_symm_apply,
    ← map_zsmul (Jacobian.Point.toAffineAddEquiv E).symm, AddEquiv.map_eq_zero_iff]
lemma zsmul_fromAffine_eq_zero_iff [DecidableEq F] {E : WeierstrassCurve F}
    {P : Affine.Point E.toAffine} {n : ℕ} :
    (n : ℤ) • Jacobian.Point.fromAffine P = 0 ↔ n • P = 0 := by
  rw [zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul]
theorem addOrderOf_eq_two_iff_evalEval_ψ₂_eq_zero [DecidableEq F] {x y : F}
    (hns : W.toAffine.Nonsingular x y) :
    addOrderOf (Affine.Point.some _ _ hns) = 2 ↔ W.ψ₂.evalEval x y = 0 := by
  rw [ψ₂, ← Affine.Point.some_add_self_eq_zero_iff hns, ← two_nsmul]
  exact ⟨fun h ↦ h ▸ addOrderOf_nsmul_eq_zero _,
    fun h ↦ addOrderOf_eq_prime h (Affine.Point.some_ne_zero hns)⟩
end WeierstrassCurve
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
section
section
open Polynomial
namespace WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
theorem Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃ : W.Φ 2 = X * W.Ψ₂Sq - W.Ψ₃ := by
  rw [WeierstrassCurve.Φ, ΨSq_two]
  simp only [Int.reduceAdd, preΨ_three, Int.reduceSub, preΨ_one, mul_one, even_two, ↓reduceIte]
theorem eval_Ψ₃_eq_sub_mul_eval_Ψ₂Sq {x x' : R} (h : x' * (W.ΨSq 2).eval x = (W.Φ 2).eval x) :
    (W.Ψ₃).eval x = (x - x') * (W.Ψ₂Sq).eval x := by
  rw [ΨSq_two, W.Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃, eval_sub, eval_mul, eval_X] at h
  linear_combination h
@[simp] lemma evalEval_ψ₂_of_isCharNeTwoNF {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    [W.IsCharNeTwoNF] (x y : R) : W.ψ₂.evalEval x y = 2 * y := by
  simp [WeierstrassCurve.ψ₂, Affine.polynomialY, evalEval]
theorem eval_Ψ₃ (x : R) :
    W.Ψ₃.eval x = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ := by
  simp [Ψ₃]
theorem variableChange_b₈_eq_eval_Ψ₃ (C : VariableChange R) :
    (C • W).b₈ = C.u⁻¹ ^ 8 * W.Ψ₃.eval C.r := by
  rw [variableChange_b₈, eval_Ψ₃]
  ring
theorem a₂_mul_ψ₂_sq_eq_eval_Ψ₃ {W : WeierstrassCurve R} {x y : R} (h : W.toAffine.Equation x y)
    {s : R} (hs : s * (2 * y + W.a₁ * x + W.a₃) = W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2) :
    (W.a₂ - s * W.a₁ + 3 * x - s ^ 2) * (2 * y + W.a₁ * x + W.a₃) ^ 2 = W.Ψ₃.eval x := by
  rw [Affine.equation_iff] at h
  rw [eval_Ψ₃, b₂, b₄, b₆, b₈]
  linear_combination (-W.a₁ * (2 * y + W.a₁ * x + W.a₃) - (s * (2 * y + W.a₁ * x + W.a₃) +
    (W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2))) * hs + (W.a₁ ^ 2 + 4 * W.a₂ + 12 * x) * h
theorem Projective.dblXYZ_some {W : WeierstrassCurve R} {x y : R} (h : W.toAffine.Equation x y) :
    W.toProjective.dblXYZ ![x, y, 1] =
      W.ψ₂.evalEval x y ^ 3 • ![x, W.toAffine.negY x y, 1] +
        (-W.Ψ₃.eval x) • ![W.ψ₂.evalEval x y,
          W.toAffine.polynomialX.evalEval x y - W.a₁ * W.ψ₂.evalEval x y, 0] := by
  have hE : W.toProjective.Equation ![x, y, 1] := (Projective.equation_some _ _).mpr h
  have hX := Projective.dblX_eq' hE
  have hY := Projective.negDblY_eq' hE
  have h' := (Affine.equation_iff' x y).mp h
  simp only [Projective.eval_polynomialX, Projective.negY, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hX hY
  simp only [ψ₂, Affine.evalEval_polynomialY, Affine.evalEval_polynomialX, eval_Ψ₃, b₂, b₄, b₆, b₈]
  ext i
  fin_cases i
  · simp [Projective.dblXYZ]
    linear_combination hX + (2 * y + W.a₁ * x + W.a₃) * ((-(W.a₁ ^ 2 + 4 * W.a₂) - 12 * x) * h')
  · simp [Projective.dblXYZ, Projective.dblY, Projective.dblZ, Projective.negY]
    linear_combination -hY - W.a₁ * hX + (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) -
      W.a₁ * (2 * y + W.a₁ * x + W.a₃)) * ((-(W.a₁ ^ 2 + 4 * W.a₂) - 12 * x) * h')
  · simp [Projective.dblXYZ, Projective.dblZ, Projective.negY]
    ring
private theorem VariableChange.eq_inv_sq_mul (C : VariableChange R) (x : R) :
    x = ((C.u⁻¹ : Rˣ) : R) ^ 2 * (C.u ^ 2 * x) := by
  linear_combination (-(x * ((C.u⁻¹ : Rˣ) : R) * C.u) - x) * C.u.inv_mul
theorem eval_variableChange_Ψ₂Sq (C : VariableChange R) (x : R) :
    (C • W).Ψ₂Sq.eval x = C.u⁻¹ ^ 6 * W.Ψ₂Sq.eval (C.u ^ 2 * x + C.r) := by
  conv_lhs => rw [VariableChange.eq_inv_sq_mul C x]
  simp only [Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_C, eval_X, variableChange_b₂,
    variableChange_b₄, variableChange_b₆]
  ring
theorem eval_variableChange_Ψ₃ (C : VariableChange R) (x : R) :
    (C • W).Ψ₃.eval x = C.u⁻¹ ^ 8 * W.Ψ₃.eval (C.u ^ 2 * x + C.r) := by
  conv_lhs => rw [VariableChange.eq_inv_sq_mul C x]
  simp only [eval_Ψ₃, variableChange_b₂, variableChange_b₄, variableChange_b₆, variableChange_b₈]
  ring
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
section
section
open Polynomial
open scoped Polynomial.Bivariate
section
namespace TauCeti
end TauCeti
open TauCeti
section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) {x y : R}
@[simp]
theorem WeierstrassCurve.evalEval_ψ₂_sq (h : W.toAffine.Equation x y) :
    W.ψ₂.evalEval x y ^ 2 = (W.Ψ₂Sq).eval x := by
  have hsq := congrArg (Polynomial.evalEval x y) W.ψ₂_sq
  rw [WeierstrassCurve.Affine.Equation] at h
  simpa [h, evalEval_C] using hsq
theorem WeierstrassCurve.evalEval_ψ₂_sq_eq_iff [NoZeroDivisors R] (h2 : (2 : R) ≠ 0) :
    W.ψ₂.evalEval x y ^ 2 = (W.Ψ₂Sq).eval x ↔ W.toAffine.Equation x y := by
  refine ⟨fun h ↦ ?_, W.evalEval_ψ₂_sq⟩
  have hsq := congrArg (Polynomial.evalEval x y) W.ψ₂_sq
  rw [evalEval_pow, h, evalEval_add, evalEval_C, evalEval_mul, left_eq_add] at hsq
  refine (mul_eq_zero.mp hsq).resolve_left ?_
  rw [← Nat.cast_ofNat, evalEval_natCast]
  exact_mod_cast mul_ne_zero h2 h2
theorem WeierstrassCurve.eval_derivative_Ψ₂Sq_of_evalEval_ψ₂_eq_zero
    (hψ : W.ψ₂.evalEval x y = 0) :
    W.Ψ₂Sq.derivative.eval x = -4 * W.toAffine.polynomialX.evalEval x y := by
  rw [WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY] at hψ
  rw [WeierstrassCurve.Affine.evalEval_polynomialX, WeierstrassCurve.Ψ₂Sq]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    zero_mul, zero_add, mul_one, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero,
    Nat.cast_ofNat]
  rw [WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  linear_combination (2 * W.a₁) * hψ
theorem WeierstrassCurve.neg_evalEval_polynomialX_eq_of_Ψ₂Sq_eq [NoZeroDivisors R]
    (h2 : (2 : R) ≠ 0) {e₁ e₂ e₃ : R}
    (h : W.Ψ₂Sq = C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃)) (hψ : W.ψ₂.evalEval e₁ y = 0) :
    -W.toAffine.polynomialX.evalEval e₁ y = (e₁ - e₂) * (e₁ - e₃) := by
  have hd := W.eval_derivative_Ψ₂Sq_of_evalEval_ψ₂_eq_zero hψ
  rw [h] at hd
  simp only [derivative_mul, derivative_C, derivative_sub, derivative_X, eval_add, eval_mul,
    eval_sub, eval_C, eval_X, eval_one, eval_zero] at hd
  refine mul_left_cancel₀ (mul_ne_zero h2 h2) ?_
  linear_combination -hd
private theorem WeierstrassCurve.bezout_four_mul_Δ (x : R) :
    (432 * x ^ 3 + 108 * W.b₂ * x ^ 2 + 216 * W.b₄ * x +
        (-W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ - 108 * W.b₆)) * (W.Ψ₂Sq).eval x +
      (-48 * x ^ 2 - 8 * W.b₂ * x + (W.b₂ ^ 2 - 32 * W.b₄)) *
        (6 * x ^ 2 + W.b₂ * x + W.b₄) ^ 2 = 4 * W.Δ := by
  simp only [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.Δ,
    eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring
private theorem WeierstrassCurve.dvd_sq_of_dvd_Ψ₂Sq_of_dvd_four_mul_Ψ₃
    {d : R} (hd : d ∣ (W.Ψ₂Sq).eval x)
    (hΨ₃ : d ∣ 4 * (W.Ψ₃).eval x) : d ∣ (6 * x ^ 2 + W.b₂ * x + W.b₄) ^ 2 := by
  have hid : (6 * x ^ 2 + W.b₂ * x + W.b₄) ^ 2 =
      (12 * x + W.b₂) * (W.Ψ₂Sq).eval x - 4 * (W.Ψ₃).eval x := by
    simp only [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.Ψ₃,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
    ring
  exact hid ▸ dvd_sub (Dvd.dvd.mul_left hd _) hΨ₃
theorem WeierstrassCurve.dvd_four_mul_Δ_of_dvd_Ψ₂Sq_of_dvd_four_mul_Ψ₃
    {d : R} (hd : d ∣ (W.Ψ₂Sq).eval x)
    (hΨ₃ : d ∣ 4 * (W.Ψ₃).eval x) : d ∣ 4 * W.Δ := by
  rw [← WeierstrassCurve.bezout_four_mul_Δ W x]
  exact dvd_add (Dvd.dvd.mul_left hd _)
    (Dvd.dvd.mul_left (WeierstrassCurve.dvd_sq_of_dvd_Ψ₂Sq_of_dvd_four_mul_Ψ₃ W hd hΨ₃) _)
end
section
variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic] {x : F}
theorem WeierstrassCurve.eval_derivative_Ψ₂Sq_ne_zero (h2 : (2 : F) ≠ 0)
    (hx : W.Ψ₂Sq.IsRoot x) : W.Ψ₂Sq.derivative.eval x ≠ 0 := by
  set y := -(W.a₁ * x + W.a₃) / 2
  have hψ : W.ψ₂.evalEval x y = 0 := by
    rw [WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY]
    simp only [y]
    field_simp
    ring
  have h : W.toAffine.Nonsingular x y :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((W.evalEval_ψ₂_sq_eq_iff h2).mp (by rw [hψ, hx.eq_zero, zero_pow two_ne_zero]))
  have hX := h.2.resolve_right (by rwa [← WeierstrassCurve.ψ₂, not_not])
  rw [W.eval_derivative_Ψ₂Sq_of_evalEval_ψ₂_eq_zero hψ]
  exact mul_ne_zero (neg_ne_zero.mpr (by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)) hX
end
section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) {x₁ y₁ x₂ y₂ : R}
theorem WeierstrassCurve.isUnit_two_of_evalEval_ψ₂_eq_zero [W.IsElliptic]
    (hψ₁ : W.ψ₂.evalEval x₁ y₁ = 0) (hψ₂ : W.ψ₂.evalEval x₂ y₂ = 0) (hx : IsUnit (x₂ - x₁)) :
    IsUnit (2 : R) := by
  rw [WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY]
    at hψ₁ hψ₂
  obtain ⟨w, hw⟩ := hx.exists_right_inv
  set α := -(y₂ - y₁) * w
  set β := -y₁ - α * x₁
  have ha₁ : W.a₁ = 2 * α := by linear_combination w * hψ₂ - w * hψ₁ - W.a₁ * hw
  have ha₃ : W.a₃ = 2 * β := by linear_combination hψ₁ - x₁ * ha₁
  have hΔ : W.Δ = 2 * (-8 * (α ^ 2 + W.a₂) ^ 2 * W.b₈ - 32 * (W.a₄ + 2 * α * β) ^ 3 -
      216 * (β ^ 2 + W.a₆) ^ 2 + 144 * (α ^ 2 + W.a₂) * (W.a₄ + 2 * α * β) * (β ^ 2 + W.a₆)) := by
    rw [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, ha₁, ha₃]
    ring
  exact isUnit_of_mul_isUnit_left (hΔ ▸ W.isUnit_Δ)
end
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
section
section
open Polynomial
namespace WeierstrassCurve
open WeierstrassCurve
variable {F : Type*} [Field F] (W : WeierstrassCurve F)
theorem isCoprime_Φ_ΨSq (n : ℤ) (hΔ : W.Δ ≠ 0) : IsCoprime (W.Φ n) (W.ΨSq n) := by
  let f := algebraMap F (AlgebraicClosure F)
  rw [← Polynomial.isCoprime_map f, ← map_Φ, ← map_ΨSq]
  set W' := W.map f with hW'
  rw [@Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed _ _
    (AlgebraicClosure F) _ _ (Algebra.id _)]
  intro a
  by_contra h
  push Not at h
  obtain ⟨hΦ, hΨ⟩ := h
  simp only [Polynomial.coe_aeval_eq_eval] at hΦ hΨ
  obtain ⟨b, hb⟩ := W'.toAffine.exists_point_on_curve a
  have hΔ' : W'.Δ ≠ 0 := by rw [hW', map_Δ]; exact (map_ne_zero_iff f f.injective).mpr hΔ
  have hns : W'.toAffine.Nonsingular a b :=
    (W'.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ').mp hb
  have hψ : (W'.ψ n).evalEval a b = 0 := by
    refine (pow_eq_zero_iff two_ne_zero).mp ?_
    rw [evalEval_ψ_eq_evalEval_Ψ W' hb n, evalEval_Ψ_sq_eq_eval_ΨSq W' hb n]
    exact hΨ
  have hφ : (W'.φ n).evalEval a b = 0 := by rwa [evalEval_φ_eq_eval_Φ W' hb n]
  have hZ : smulEval W' a b n 2 = 0 := by simp [smulEval, hψ]
  have hX : smulEval W' a b n 0 = 0 := by simp [smulEval, hφ]
  have hns_smul : Jacobian.Nonsingular W' (smulEval W' a b n) := nonsingular_smulEval W' hns n
  exact Jacobian.X_ne_zero_of_Z_eq_zero hns_smul hZ hX
theorem eval_ΨSq_ne_zero_of_zsmul_ne_zero [DecidableEq F] {x y : F}
    (hns : W.toAffine.Nonsingular x y) {n : ℤ}
    (hP : n • (Affine.Point.some _ _ hns) ≠ 0) : (W.ΨSq n).eval x ≠ 0 := by
  intro hsq
  refine hP ?_
  have hψ : (W.ψ n).evalEval x y = 0 := by
    refine (pow_eq_zero_iff two_ne_zero).mp ?_
    rw [evalEval_ψ_eq_evalEval_Ψ W hns.1 n, evalEval_Ψ_sq_eq_eval_ΨSq W hns.1 n]
    exact hsq
  have hjac := zsmul_eq_zero_of_evalEval_ψ_eq_zero W hns n hψ
  rw [← Jacobian.Point.toAffineAddEquiv_symm_apply, ← map_zsmul] at hjac
  exact (AddEquiv.map_eq_zero_iff _).1 hjac
theorem evalEval_ψ_ne_zero_of_zsmul_ne_zero [DecidableEq F] {x y : F}
    (hns : W.toAffine.Nonsingular x y) {n : ℤ}
    (hP : n • (Affine.Point.some _ _ hns) ≠ 0) : (W.ψ n).evalEval x y ≠ 0 := by
  intro h0
  refine eval_ΨSq_ne_zero_of_zsmul_ne_zero W hns hP ?_
  rw [← evalEval_Ψ_sq_eq_eval_ΨSq W hns.1 n, ← evalEval_ψ_eq_evalEval_Ψ W hns.1 n, h0]
  ring
theorem ΨSq_ne_zero_of_Δ_ne_zero {n : ℤ} (hΔ : W.Δ ≠ 0) (hn : n ≠ 0) : W.ΨSq n ≠ 0 := fun h ↦
  (W.natDegree_Φ_pos hn).ne'
    (natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp (h ▸ W.isCoprime_Φ_ΨSq n hΔ)))
theorem eval_Ψ₂Sq_ne_zero_of_eval_Ψ₃_eq_zero (hΔ : W.Δ ≠ 0) {x : F} (h : W.Ψ₃.eval x = 0) :
    W.Ψ₂Sq.eval x ≠ 0 := by
  intro h₂
  obtain ⟨a, b, hab⟩ := W.isCoprime_Φ_ΨSq 2 hΔ
  have := congrArg (eval x) hab
  rw [ΨSq_two, Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃] at this
  simp [h, h₂] at this
section CommRing
variable {R : Type*} [CommRing R] {W : WeierstrassCurve R} [W.IsElliptic]
theorem isUnit_evalEval_ψ₂_of_eval_Ψ₃_eq_zero {x y : R} (h : W.toAffine.Equation x y)
    (hx : W.Ψ₃.eval x = 0) : IsUnit (W.ψ₂.evalEval x y) := by
  by_contra hu
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hu
  let π := Ideal.Quotient.mk m
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have hΔ : (W.map π).Δ ≠ 0 := by
    rw [map_Δ]
    exact (W.isUnit_Δ.map π).ne_zero
  have h₃ : (W.map π).Ψ₃.eval (π x) = 0 := by
    rw [map_Ψ₃, eval_map_apply, hx, map_zero]
  apply (W.map π).eval_Ψ₂Sq_ne_zero_of_eval_Ψ₃_eq_zero hΔ h₃
  rw [map_Ψ₂Sq, eval_map_apply, ← evalEval_ψ₂_sq W h, map_pow,
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
  simp
end CommRing
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Integral
section
private abbrev baseFieldIntegral (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
    (x : L) : Prop := IsIntegral K x
section
open Polynomial
namespace WeierstrassCurve
variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
  {Ω : Type*} [Field Ω] [Algebra F Ω]
theorem isIntegral_x_of_zsmul_eq_zero {n : ℤ} (hn : n ≠ 0) {x y : Ω}
    (hns : (W.baseChange Ω).toAffine.Nonsingular x y)
    (htors : n • Jacobian.Point.fromAffine (Affine.Point.some _ _ hns) = 0) :
    baseFieldIntegral F x := by
  have hΨSq : ((W.baseChange Ω).ΨSq n).eval x = 0 :=
    (eval_ΨSq_eq_zero_iff_zsmul_eq_zero (W.baseChange Ω) hns n).mpr htors
  refine IsAlgebraic.isIntegral
    ⟨W.ΨSq n, W.ΨSq_ne_zero_of_Δ_ne_zero W.isUnit_Δ.ne_zero hn, ?_⟩
  rwa [baseChange, map_ΨSq, eval_map, ← aeval_def] at hΨSq
end WeierstrassCurve
end
end

-- TauCeti.FieldTheory.IsSepClosed
section
section
theorem IsSeparable.mem_bot_of_isSepClosed {K A : Type*} [Field K] [IsSepClosed K]
    [Ring A] [IsDomain A] [Algebra K A] {x : A} (hx : IsSeparable K x) :
    x ∈ (⊥ : Subalgebra K A) := by
  rw [Algebra.mem_bot]
  exact minpoly.mem_range_of_degree_eq_one K x <|
    IsSepClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hx.isIntegral) hx
instance SeparableClosure.neZero_two {K : Type*} [Field K] [NeZero (2 : K)] :
    NeZero (2 : SeparableClosure K) := by
  simpa using NeZero.of_faithfulSMul K (SeparableClosure K) 2
theorem IsSepClosed.of_ringEquiv' {k K : Type*} [Field k] [Field K] [IsSepClosed k]
    (e : k ≃+* K) : IsSepClosed K where
  splits_of_separable p hp := by
    simpa [Polynomial.map_map] using
      IsSepClosed.splits_domain (f := (e : k →+* K)) _ (hp.map (f := (e.symm : K →+* k)))
namespace TauCeti
theorem exists_quadratic_eq_zero_of_isSepClosed {K : Type*} [Field K] [IsSepClosed K] {a : K}
    (ha : a ≠ 0) (b c : K) (h : (2 : K) ≠ 0 ∨ b ≠ 0) :
    ∃ x : K, a * (x * x) + b * x + c = 0 := by
  by_cases h2 : (2 : K) = 0
  · obtain ⟨x, hx⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C (n := 2) a b c
      (by exact_mod_cast h2) le_rfl (h.resolve_left (not_not_intro h2))
    exact ⟨x, by linear_combination hx⟩
  · have : NeZero (2 : K) := ⟨h2⟩
    have hsq : IsSquare (discrim a b c) := by
      obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (discrim a b c) 2
      exact ⟨z, by rw [← hz]; ring⟩
    exact exists_quadratic_eq_zero ha hsq
theorem isSepClosure_tower_top (K L E : Type*) [Field K] [Field L] [Field E] [Algebra K L]
    [Algebra K E] [Algebra L E] [IsScalarTower K L E] [IsSepClosure K E] : IsSepClosure L E :=
  ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K L E⟩
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsSepClosed
section
section
namespace WeierstrassCurve
namespace Affine
variable {F : Type*} [Field F] [IsSepClosed F] (W : Affine F)
theorem exists_point_on_curve_of_isSepClosed (a : F) (h : (2 : F) ≠ 0 ∨ W.a₁ * a + W.a₃ ≠ 0) :
    ∃ b : F, W.Equation a b := by
  obtain ⟨b, hb⟩ := TauCeti.exists_quadratic_eq_zero_of_isSepClosed (one_ne_zero (α := F))
    (W.a₁ * a + W.a₃) (-(a ^ 3 + W.a₂ * a ^ 2 + W.a₄ * a + W.a₆)) h
  exact ⟨b, (W.equation_iff a b).mpr (by linear_combination hb)⟩
end Affine
variable {F : Type*} [Field F] (W : WeierstrassCurve F)
  {Ω : Type*} [CommRing Ω] [NoZeroDivisors Ω] [Algebra F Ω] {x y : Ω}
theorem mem_range_y_of_equation_of_mem_range_x_of_isSepClosed [IsSepClosed F]
    (heq : (W.baseChange Ω).toAffine.Equation x y) {x₀ : F} (hx : algebraMap F Ω x₀ = x)
    (h : (2 : F) ≠ 0 ∨ W.a₁ * x₀ + W.a₃ ≠ 0) :
    y ∈ Set.range (algebraMap F Ω) :=
  W.mem_range_y_of_equation_of_mem_range_x_of_exists_point heq hx
    (W.toAffine.exists_point_on_curve_of_isSepClosed x₀ h)
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Roots
section
section
open Polynomial
namespace WeierstrassCurve
variable {F : Type*} [Field F] (W : WeierstrassCurve F)
theorem eval_ΨSq_eq_zero_iff_exists_zsmul_eq_zero [IsAlgClosed F] [W.IsElliptic] {n : ℤ} {x : F} :
    (W.ΨSq n).eval x = 0 ↔ ∃ y, ∃ hns : W.toAffine.Nonsingular x y,
      n • Jacobian.Point.fromAffine (Affine.Point.some _ _ hns) = 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨_, hns, h⟩ ↦ (eval_ΨSq_eq_zero_iff_zsmul_eq_zero W hns n).mpr h⟩
  obtain ⟨y, hy⟩ := W.toAffine.exists_point_on_curve x
  have hns : W.toAffine.Nonsingular x y := Affine.equation_iff_nonsingular.mp hy
  exact ⟨y, hns, (eval_ΨSq_eq_zero_iff_zsmul_eq_zero W hns n).mp hx⟩
theorem torsionBy_eq_bot_iff_forall_eval_ΨSq_ne_zero [IsAlgClosed F] [W.IsElliptic] [DecidableEq F]
    {n : ℤ} : AddSubgroup.torsionBy W.toAffine.Point n = ⊥ ↔ ∀ x, (W.ΨSq n).eval x ≠ 0 := by
  simp only [AddSubgroup.eq_bot_iff_forall, Submodule.mem_toAddSubgroup,
    Submodule.mem_torsionBy_iff]
  refine ⟨fun h x hx ↦ ?_, ?_⟩
  · obtain ⟨y, hns, htors⟩ := W.eval_ΨSq_eq_zero_iff_exists_zsmul_eq_zero.mp hx
    exact Affine.Point.some_ne_zero hns (h _ (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp htors))
  · rintro h (_ | ⟨x, y, hns⟩) hP
    · rfl
    · exact absurd ((eval_ΨSq_eq_zero_iff_zsmul_eq_zero W hns n).mpr
        (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr hP)) (h x)
theorem torsionBy_two_eq_bot_iff_of_char_two [IsAlgClosed F] [W.IsElliptic] [DecidableEq F]
    [CharP F 2] :
    AddSubgroup.torsionBy W.toAffine.Point 2 = ⊥ ↔ W.a₁ = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have heval (x : F) : (W.ΨSq 2).eval x = W.a₁ ^ 2 * x ^ 2 + W.a₃ ^ 2 := by
    rw [ΨSq_two, Ψ₂Sq, ← b₂_of_char_two, ← b₆_of_char_two]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination (2 * x ^ 3 + W.b₄ * x) * h2
  rw [torsionBy_eq_bot_iff_forall_eval_ΨSq_ne_zero]
  simp only [heval]
  refine ⟨fun h ↦ by_contra fun ha ↦ h (W.a₃ / W.a₁) ?_, fun ha x ↦ ?_⟩
  · field_simp
    linear_combination W.a₃ ^ 2 * h2
  · have hΔ := W.isUnit_Δ.ne_zero
    rw [Δ_of_char_two, ha] at hΔ
    simpa [ha] using hΔ
theorem torsionBy_three_eq_bot_iff_of_char_three [IsAlgClosed F] [W.IsElliptic] [DecidableEq F]
    [CharP F 3] :
    AddSubgroup.torsionBy W.toAffine.Point 3 = ⊥ ↔ W.b₂ = 0 := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have heval (x : F) : (W.ΨSq 3).eval x = (W.b₂ * x ^ 3 + W.b₈) ^ 2 := by
    rw [ΨSq_three, Ψ₃]
    simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
    linear_combination (x ^ 4 + W.b₄ * x ^ 2 + W.b₆ * x) *
      (3 * x ^ 4 + 2 * W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + 2 * W.b₈) * h3
  rw [torsionBy_eq_bot_iff_forall_eval_ΨSq_ne_zero]
  simp only [heval, ne_eq, pow_eq_zero_iff two_ne_zero]
  refine ⟨fun h ↦ by_contra fun hb ↦ ?_, fun hb x hx ↦ ?_⟩
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-W.b₈ / W.b₂) three_pos
    exact h z (by rw [hz]; field_simp; ring)
  · rw [hb, zero_mul, zero_add] at hx
    have hb₄ : W.b₄ = 0 := by
      have := W.b_relation_of_char_three
      rw [hx, hb, zero_mul, zero_sub, zero_eq_neg] at this
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    exact W.isUnit_Δ.ne_zero (by rw [Δ_of_char_three, hb, hb₄]; ring)
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Basic
section
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)
  [W.IsElliptic]
noncomputable def translatedGenericPoint (P : (W⁄F).toAffine.Point) :
    (W⁄W.FunctionField).toAffine.Point :=
  genericPoint W + Point.baseChange (W' := W) F W.FunctionField P
theorem translatedGenericPoint_def (P : (W⁄F).toAffine.Point) :
    translatedGenericPoint W P =
      genericPoint W + Point.baseChange (W' := W) F W.FunctionField P := (rfl)
@[simp]
theorem translatedGenericPoint_zero : translatedGenericPoint W 0 = genericPoint W := by
  rw [translatedGenericPoint_def, map_zero, add_zero]
theorem translatedGenericPoint_ne_zero (P : (W⁄F).toAffine.Point) :
    translatedGenericPoint W P ≠ 0 := by
  intro h
  have hneg : genericPoint W = -Point.baseChange (W' := W) F W.FunctionField P := by
    rw [eq_neg_iff_add_eq_zero]
    exact h
  have hx : genericX W = algebraMap F W.FunctionField (Point.xCoord P) := by
    rw [← xCoord_genericPoint, hneg, Point.xCoord_neg, Point.xCoord_map, Algebra.ofId_apply]
  exact transcendental_genericX W (hx ▸ isAlgebraic_algebraMap _)
private theorem transcendental_xCoord_translatedGenericPoint (P : (W⁄F).toAffine.Point) :
    Transcendental F (Point.xCoord (translatedGenericPoint W P)) := by
  set 𝔽 := algebraicClosure F W.FunctionField
  intro halg
  set Q := translatedGenericPoint W P with hQdef
  have hQ : Q ≠ 0 := translatedGenericPoint_ne_zero W P
  set u := Point.xCoord Q
  set v := Point.yCoord Q
  have hns : (W⁄W.FunctionField).toAffine.Nonsingular u v := Point.nonsingular_coords hQ
  have hu : u ∈ 𝔽 := halg.isIntegral
  have hv : v ∈ 𝔽 :=
    WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x W hns.left hu
  have hnsE : (W⁄𝔽).toAffine.Nonsingular (⟨u, hu⟩ : 𝔽) ⟨v, hv⟩ :=
    (WeierstrassCurve.Affine.baseChange_nonsingular (W := W)
      (f := 𝔽.val) 𝔽.val.injective _ _).1 hns
  have hQmap : Point.map 𝔽.val (Point.some (⟨u, hu⟩ : 𝔽) ⟨v, hv⟩ hnsE) = Q := by
    rw [Point.map_some]
    exact Point.some_coords hQ
  have hgeneric : genericPoint W =
      Point.map 𝔽.val (Point.some (⟨u, hu⟩ : 𝔽) ⟨v, hv⟩ hnsE -
        Point.baseChange (W' := W) F 𝔽 P) := by
    have hbc : Point.map 𝔽.val (Point.baseChange (W' := W) F 𝔽 P) =
        Point.baseChange (W' := W) F W.FunctionField P :=
      Point.map_baseChange (W' := W) 𝔽.val P
    rw [map_sub, hQmap, hbc, hQdef, translatedGenericPoint_def]
    exact (add_sub_cancel_right _ _).symm
  have : baseFieldIntegral F (genericX W) := by
    rw [← xCoord_genericPoint, hgeneric, Point.xCoord_map]
    exact (Algebra.IsIntegral.isIntegral (R := F) _).map 𝔽.val
  exact transcendental_genericX W this.isAlgebraic
private noncomputable def translationAlgHom (P : (W⁄F).toAffine.Point) :
    W.CoordinateRing →ₐ[F] W.FunctionField :=
  CoordinateRing.evalAlgHom (Point.nonsingular_coords (translatedGenericPoint_ne_zero W P)).left
private theorem translationAlgHom_mk_C_X (P : (W⁄F).toAffine.Point) :
    translationAlgHom W P (CoordinateRing.mk W (C X)) =
      Point.xCoord (translatedGenericPoint W P) :=
  CoordinateRing.evalAlgHom_of_X _
private theorem translationAlgHom_mk_Y (P : (W⁄F).toAffine.Point) :
    translationAlgHom W P (CoordinateRing.mk W Y) =
      Point.yCoord (translatedGenericPoint W P) :=
  CoordinateRing.evalAlgHom_root _
private theorem translationAlgHom_injective (P : (W⁄F).toAffine.Point) :
    Function.Injective (translationAlgHom W P) :=
  CoordinateRing.algHom_injective _ <| by
    rw [translationAlgHom_mk_C_X]
    exact transcendental_xCoord_translatedGenericPoint W P
private noncomputable def translationAux (P : (W⁄F).toAffine.Point) :
    W.FunctionField →ₐ[F] W.FunctionField :=
  IsFractionRing.liftAlgHom (translationAlgHom_injective W P)
private theorem translationAux_algebraMap (P : (W⁄F).toAffine.Point) (z : W.CoordinateRing) :
    translationAux W P (algebraMap W.CoordinateRing W.FunctionField z) =
      translationAlgHom W P z := by
  simp [translationAux, IsFractionRing.liftAlgHom_apply]
private theorem translationAux_genericX (P : (W⁄F).toAffine.Point) :
    translationAux W P (genericX W) = Point.xCoord (translatedGenericPoint W P) := by
  rw [genericX_def, translationAux_algebraMap, translationAlgHom_mk_C_X]
private theorem translationAux_genericY (P : (W⁄F).toAffine.Point) :
    translationAux W P (genericY W) = Point.yCoord (translatedGenericPoint W P) := by
  rw [genericY_def, translationAux_algebraMap, translationAlgHom_mk_Y]
private theorem map_genericPoint (P : (W⁄F).toAffine.Point) :
    Point.map (translationAux W P) (genericPoint W) = translatedGenericPoint W P := by
  apply Point.eq_of_coords
  · rw [genericPoint_eq_some, Point.map_some]
    exact Point.some_ne_zero _
  · exact translatedGenericPoint_ne_zero W P
  · rw [Point.xCoord_map, xCoord_genericPoint]
    exact translationAux_genericX W P
  · rw [Point.yCoord_map, yCoord_genericPoint]
    exact translationAux_genericY W P
private theorem map_translatedGenericPointAux (P Q : (W⁄F).toAffine.Point) :
    Point.map (translationAux W Q) (translatedGenericPoint W P) =
      translatedGenericPoint W (P + Q) := by
  have hbase : Point.map (translationAux W Q)
      (Point.baseChange (W' := W) F W.FunctionField P) =
        Point.baseChange (W' := W) F W.FunctionField P :=
    Point.map_baseChange (W' := W) (translationAux W Q) P
  rw [translatedGenericPoint_def, map_add, hbase, map_genericPoint,
    translatedGenericPoint_def, translatedGenericPoint_def, map_add, add_right_comm]
  exact add_assoc _ _ _
private theorem comp_translationAlgHom (P Q : (W⁄F).toAffine.Point) :
    (translationAux W Q).comp (translationAlgHom W P) = translationAlgHom W (P + Q) := by
  refine CoordinateRing.algHom_ext ?_ ?_
  · rw [← AdjoinRoot.mk_C, AlgHom.comp_apply, translationAlgHom_mk_C_X,
      translationAlgHom_mk_C_X,
      ← Point.xCoord_map (W := W) (translationAux W Q), map_translatedGenericPointAux]
  · rw [← AdjoinRoot.mk_X, AlgHom.comp_apply, translationAlgHom_mk_Y,
      translationAlgHom_mk_Y,
      ← Point.yCoord_map (W := W) (translationAux W Q), map_translatedGenericPointAux]
private theorem comp_translationAux (P Q : (W⁄F).toAffine.Point) :
    (translationAux W Q).comp (translationAux W P) = translationAux W (P + Q) := by
  apply IsLocalization.algHom_ext (nonZeroDivisors W.CoordinateRing)
  apply AlgHom.ext
  intro z
  simp only [AlgHom.comp_apply]
  change translationAux W Q
      (translationAux W P (algebraMap W.CoordinateRing W.FunctionField z)) =
    translationAux W (P + Q) (algebraMap W.CoordinateRing W.FunctionField z)
  have h : translationAux W Q
      (translationAux W P (algebraMap W.CoordinateRing W.FunctionField z)) =
      translationAlgHom W (P + Q) z := by
    rw [translationAux_algebraMap, ← AlgHom.comp_apply, comp_translationAlgHom]
  simpa [translationAux_algebraMap] using h
private theorem translationAlgHom_zero :
    translationAlgHom W 0 = IsScalarTower.toAlgHom F W.CoordinateRing W.FunctionField := by
  refine CoordinateRing.algHom_ext ?_ ?_
  · rw [← AdjoinRoot.mk_C, translationAlgHom_mk_C_X, translatedGenericPoint_zero,
      xCoord_genericPoint, IsScalarTower.toAlgHom_apply, genericX_def]
  · rw [← AdjoinRoot.mk_X, translationAlgHom_mk_Y, translatedGenericPoint_zero,
      yCoord_genericPoint, IsScalarTower.toAlgHom_apply, genericY_def]
private theorem translationAux_zero : translationAux W 0 = AlgHom.id F W.FunctionField := by
  apply IsLocalization.algHom_ext (nonZeroDivisors W.CoordinateRing)
  apply AlgHom.ext
  intro z
  simp only [AlgHom.comp_apply]
  change translationAux W 0 (algebraMap W.CoordinateRing W.FunctionField z) =
    algebraMap W.CoordinateRing W.FunctionField z
  have h : translationAux W 0 (algebraMap W.CoordinateRing W.FunctionField z) =
      algebraMap W.CoordinateRing W.FunctionField z := by
    rw [translationAux_algebraMap, translationAlgHom_zero, IsScalarTower.toAlgHom_apply]
  simpa using h
noncomputable def translation (P : (W⁄F).toAffine.Point) :
    W.FunctionField ≃ₐ[F] W.FunctionField :=
  AlgEquiv.ofAlgHom (translationAux W P) (translationAux W (-P))
    (by rw [comp_translationAux, neg_add_cancel, translationAux_zero])
    (by rw [comp_translationAux, add_neg_cancel, translationAux_zero])
@[simp]
theorem translation_apply_mk (P : (W⁄F).toAffine.Point) (p : F[X][Y]) :
    translation W P
        (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W p)) =
      (p.map (mapRingHom (algebraMap F W.FunctionField))).evalEval
        (Point.xCoord (translatedGenericPoint W P))
        (Point.yCoord (translatedGenericPoint W P)) :=
  (translationAux_algebraMap W P _).trans (CoordinateRing.evalAlgHom_mk _ p)
theorem map_translation_genericPoint (P : (W⁄F).toAffine.Point) :
    Point.map (translation W P).toAlgHom (genericPoint W) = translatedGenericPoint W P :=
  map_genericPoint W P
theorem map_translation_translatedGenericPoint (P Q : (W⁄F).toAffine.Point) :
    Point.map (translation W Q).toAlgHom (translatedGenericPoint W P) =
      translatedGenericPoint W (P + Q) :=
  map_translatedGenericPointAux W P Q
@[simp]
theorem translation_zero : translation W 0 = 1 :=
  AlgEquiv.ext fun z ↦ AlgHom.congr_fun (translationAux_zero W) z
theorem translation_add (P Q : (W⁄F).toAffine.Point) :
    translation W (P + Q) = (translation W P).trans (translation W Q) :=
  AlgEquiv.ext fun z ↦ (AlgHom.congr_fun (comp_translationAux W P Q) z).symm
noncomputable def translationHom :
    Multiplicative (W⁄F).toAffine.Point →* (W.FunctionField ≃ₐ[F] W.FunctionField) where
  toFun P := translation W (Multiplicative.toAdd P)
  map_one' := translation_zero W
  map_mul' P Q := by
    exact (congrArg (translation W)
      (add_comm (Multiplicative.toAdd P) (Multiplicative.toAdd Q))).trans
      (translation_add W (Multiplicative.toAdd Q) (Multiplicative.toAdd P))
@[simp]
theorem translationHom_apply (P : Multiplicative (W⁄F).toAffine.Point) :
    translationHom W P = translation W (Multiplicative.toAdd P) := (rfl)
@[simp]
theorem translation_neg (P : (W⁄F).toAffine.Point) :
    translation W (-P) = (translation W P)⁻¹ :=
  map_inv (translationHom W) (Multiplicative.ofAdd P)
@[simp]
theorem translation_apply_genericX (P : (W⁄F).toAffine.Point) :
    translation W P (genericX W) = Point.xCoord (translatedGenericPoint W P) :=
  translationAux_genericX W P
@[simp]
theorem translation_apply_genericY (P : (W⁄F).toAffine.Point) :
    translation W P (genericY W) = Point.yCoord (translatedGenericPoint W P) :=
  translationAux_genericY W P
@[simp]
theorem translation_eq_one_iff {P : (W⁄F).toAffine.Point} : translation W P = 1 ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ translation_zero W⟩
  have hx : Point.xCoord (translatedGenericPoint W P) = Point.xCoord (genericPoint W) := by
    rw [← translation_apply_genericX, h, AlgEquiv.one_apply, xCoord_genericPoint]
  have hy : Point.yCoord (translatedGenericPoint W P) = Point.yCoord (genericPoint W) := by
    rw [← translation_apply_genericY, h, AlgEquiv.one_apply, yCoord_genericPoint]
  have hpt : translatedGenericPoint W P = genericPoint W :=
    Point.eq_of_coords (translatedGenericPoint_ne_zero W P)
      (by rw [genericPoint_eq_some]; exact Point.some_ne_zero _) hx hy
  rw [translatedGenericPoint_def, add_eq_left] at hpt
  exact Point.map_injective (W' := W) _
    (hpt.trans (map_zero (Point.baseChange (W' := W) F W.FunctionField)).symm)
theorem translation_injective : Function.Injective (translation W) := fun P Q h ↦ by
  have hPQ : translation W (P - Q) = 1 := by
    rw [sub_eq_add_neg, translation_add, h, ← translation_add, add_neg_cancel, translation_zero]
  rwa [translation_eq_one_iff, sub_eq_zero] at hPQ
theorem translationHom_injective : Function.Injective (translationHom W) := fun P Q h ↦ by
  apply Multiplicative.toAdd.injective
  apply translation_injective W
  simpa only [translationHom_apply] using h
omit [DecidableEq F] [W.IsElliptic] in
private theorem not_genericX_eq_and_genericY_eq_negY (x₁ y₁ : F) :
    ¬(genericX W = algebraMap F W.FunctionField x₁ ∧
      genericY W = (W⁄W.FunctionField).toAffine.negY (algebraMap F W.FunctionField x₁)
        (algebraMap F W.FunctionField y₁)) := fun hc ↦ genericX_ne_algebraMap W x₁ hc.1
theorem translation_apply_genericX_some {x₁ y₁ : F}
    (h : (W⁄F).toAffine.Nonsingular x₁ y₁) :
    translation W (.some x₁ y₁ h) (genericX W) =
      (W⁄W.FunctionField).toAffine.addX (genericX W) (algebraMap F W.FunctionField x₁)
        ((W⁄W.FunctionField).toAffine.slope (genericX W) (algebraMap F W.FunctionField x₁)
          (genericY W) (algebraMap F W.FunctionField y₁)) := by
  rw [translation_apply_genericX, translatedGenericPoint_def, Point.map_some, genericPoint_eq_some]
  simp only [Algebra.ofId_apply]
  rw [WeierstrassCurve.Affine.Point.add_some
    (not_genericX_eq_and_genericY_eq_negY W x₁ y₁), Point.xCoord_some]
theorem translation_apply_genericY_some {x₁ y₁ : F}
    (h : (W⁄F).toAffine.Nonsingular x₁ y₁) :
    translation W (.some x₁ y₁ h) (genericY W) =
      (W⁄W.FunctionField).toAffine.addY (genericX W) (algebraMap F W.FunctionField x₁)
        (genericY W)
        ((W⁄W.FunctionField).toAffine.slope (genericX W) (algebraMap F W.FunctionField x₁)
          (genericY W) (algebraMap F W.FunctionField y₁)) := by
  rw [translation_apply_genericY, translatedGenericPoint_def, Point.map_some, genericPoint_eq_some]
  simp only [Algebra.ofId_apply]
  rw [WeierstrassCurve.Affine.Point.add_some
    (not_genericX_eq_and_genericY_eq_negY W x₁ y₁), Point.yCoord_some]
end WeierstrassCurve.Affine
end
end

-- TauCeti.Algebra.Group.Subgroup.ZPowers
section
section
namespace Subgroup
theorem zpowers_inf_top_prod_bot_eq_bot_of_orderOf_dvd {G H : Type*} [Group G] [Group H]
    (σ : G) (τ : H) (hστ : orderOf σ ∣ orderOf τ) :
    zpowers ((σ, τ) : G × H) ⊓ (⊤ : Subgroup G).prod (⊥ : Subgroup H) = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨g, h⟩ hmem
  rw [mem_inf, mem_prod, mem_bot] at hmem
  obtain ⟨⟨k, hk⟩, -, (hh : h = 1)⟩ := hmem
  have hτ : τ ^ k = 1 := by simpa [hh] using congrArg Prod.snd hk
  have hσ : σ ^ k = 1 :=
    orderOf_dvd_iff_zpow_eq_one.mp (hστ.natCast.trans (orderOf_dvd_iff_zpow_eq_one.mpr hτ))
  rw [mem_bot, Prod.mk_eq_one]
  exact ⟨by simpa [hσ] using (congrArg Prod.fst hk).symm, hh⟩
theorem zpowers_mk_self_eq_top {G : Type*} [Group G] (g : G) :
    zpowers (⟨g, mem_zpowers g⟩ : ↥(zpowers g)) = ⊤ := by
  ext ⟨x, hx⟩
  simp only [Subgroup.mem_top, iff_true]
  obtain ⟨n, rfl⟩ := hx
  exact ⟨n, by ext; simp⟩
theorem exists_coprime_zpow_of_generators {G : Type*} [Group G]
    (q r : G) (hq : zpowers q = ⊤) (hr : zpowers r = ⊤) :
    ∃ k : ℤ, k.gcd (Nat.card G) = 1 ∧ r = q ^ k := by
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hq.symm ▸ (mem_top r))
  refine ⟨k, ?_, hk.symm⟩
  have hmem : q ∈ zpowers r := by rw [hr]; trivial
  have hmem' : q ∈ zpowers (q ^ k) := by simpa only [hk] using hmem
  rw [mem_zpowers_zpow_iff, orderOf_eq_card_of_zpowers_eq_top hq] at hmem'
  exact hmem'
theorem mem_zpowers_iff_of_sq_eq_one {G : Type*} [Group G] {g x : G} (hg : g ^ 2 = 1) :
    x ∈ zpowers g ↔ x = 1 ∨ x = g := by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · exact Or.inl (by rw [zpow_mul, zpow_two, ← sq, hg, one_zpow])
    · exact Or.inr (by rw [zpow_add_one, zpow_mul, zpow_two, ← sq, hg, one_zpow, one_mul])
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _
theorem mem_zpowers_iff_of_orderOf_eq_two {G : Type*} [Group G] {g x : G} (hg : orderOf g = 2) :
    x ∈ zpowers g ↔ x = 1 ∨ x = g :=
  mem_zpowers_iff_of_sq_eq_one (hg ▸ pow_orderOf_eq_one g)
theorem mem_zpowers_neg_one_iff {G : Type*} [Group G] [HasDistribNeg G] (h : (-1 : G) ≠ 1)
    {x : G} : x ∈ zpowers (-1) ↔ x = 1 ∨ x = -1 :=
  mem_zpowers_iff_of_orderOf_eq_two (orderOf_eq_prime neg_one_sq h)
theorem map_powMonoidHom_two_zpowers_neg_one {G : Type*} [CommGroup G] [HasDistribNeg G] :
    (zpowers (-1 : G)).map (powMonoidHom 2) = ⊥ := by
  rw [MonoidHom.map_zpowers, powMonoidHom_apply, neg_one_sq, zpowers_one_eq_bot]
theorem relIndex_map_powMonoidHom_two_zpowers_neg_one {G : Type*} [CommGroup G] [HasDistribNeg G]
    (h : (-1 : G) ≠ 1) :
    ((zpowers (-1 : G)).map (powMonoidHom 2)).relIndex (zpowers (-1 : G)) = 2 := by
  rw [map_powMonoidHom_two_zpowers_neg_one, relIndex_bot_left, Nat.card_zpowers]
  exact orderOf_eq_prime neg_one_sq h
end Subgroup
end
end
