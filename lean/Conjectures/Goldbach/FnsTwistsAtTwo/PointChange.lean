import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

/-
Copyright (c) 2026 The iut contributors. All rights reserved.
Authors: The iut contributors
Original author: Christian Merten <lana@merten.dev>
Original path: `refer/iut/Iut/Cor312/ThetaData/VariableChangePoint.lean`
Original commit: `a0879d37aa370169cbdd563d2919b02318166541`
Source snapshot: `07cb1da58f6d428a670dbb5dd6093d428bcbcdd8`
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted to the local namespace and Mathlib, with a reduced interface and a revised slope proof.
-/

/-!
# Affine points under a Weierstrass change of variables

The substitution `x = u²x' + r`, `y = u³y' + u²sx' + t` carries nonsingular points
of `W` to nonsingular points of `C • W` by solving for `x'` and `y'`.
The substitution preserves the group law because it sends a line of slope `ℓ`
to a line of slope `(ℓ - s) / u` and preserves the point at infinity.
-/

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve
open scoped Classical

noncomputable section

variable {K : Type*} [Field K] (C : VariableChange K) (W : WeierstrassCurve K)

section Coordinates

/-- The transformed `x`-coordinate in the model `C • W`. -/
def changeX (x : K) : K := (x - C.r) / (C.u : K) ^ 2

/-- The transformed `y`-coordinate in the model `C • W`. -/
def changeY (x y : K) : K := (y - C.t - C.s * (x - C.r)) / (C.u : K) ^ 3

private lemma changeX_injective : Function.Injective (changeX C) := by
  intro x x' h
  unfold changeX at h
  rwa [div_left_inj₀ (pow_ne_zero _ C.u.ne_zero), sub_left_inj] at h

private lemma changeY_inj (x y y' : K) : changeY C x y = changeY C x y' ↔ y = y' := by
  simp only [changeY, div_left_inj₀ (pow_ne_zero _ C.u.ne_zero), sub_left_inj]

/-- Applying the change of variables to the inverse formula recovers `x'`. -/
lemma changeX_of (x' : K) : changeX C ((C.u : K) ^ 2 * x' + C.r) = x' := by
  unfold changeX
  field_simp
  ring

/-- Applying the change of variables to the inverse formulas recovers `y'`. -/
lemma changeY_of (x' y' : K) :
    changeY C ((C.u : K) ^ 2 * x' + C.r)
      ((C.u : K) ^ 3 * y' + (C.u : K) ^ 2 * C.s * x' + C.t) = y' := by
  unfold changeY
  field_simp
  ring

private lemma changePolynomial (x y : K) :
    (C • W).toAffine.polynomial.evalEval (changeX C x) (changeY C x y) =
      (C.u : K)⁻¹ ^ 6 * W.toAffine.polynomial.evalEval x y := by
  simp only [Affine.evalEval_polynomial, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, changeX, changeY]
  field_simp
  ring

/-- The affine equation holds at `(x, y)` exactly when it holds at the transformed point. -/
lemma changePointEquation (x y : K) :
    W.toAffine.Equation x y ↔ (C • W).toAffine.Equation (changeX C x) (changeY C x y) := by
  simp only [Affine.Equation, changePolynomial, mul_eq_zero,
    pow_ne_zero _ (inv_ne_zero C.u.ne_zero), false_or]

private lemma changePolynomialX (x y : K) :
    (C • W).toAffine.polynomialX.evalEval (changeX C x) (changeY C x y) =
      (C.u : K)⁻¹ ^ 4 * (W.toAffine.polynomialX.evalEval x y
        + C.s * W.toAffine.polynomialY.evalEval x y) := by
  simp only [Affine.evalEval_polynomialX, Affine.evalEval_polynomialY, variableChange_a₁,
    variableChange_a₂, variableChange_a₄, Units.val_inv_eq_inv_val, changeX, changeY]
  field_simp
  ring

private lemma changePolynomialY (x y : K) :
    (C • W).toAffine.polynomialY.evalEval (changeX C x) (changeY C x y) =
      (C.u : K)⁻¹ ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  simp only [Affine.evalEval_polynomialY, variableChange_a₁, variableChange_a₃,
    Units.val_inv_eq_inv_val, changeX, changeY]
  field_simp
  ring

/-- An affine point is nonsingular exactly when its transformed point is nonsingular. -/
lemma changePointNonsingular (x y : K) :
    W.toAffine.Nonsingular x y ↔ (C • W).toAffine.Nonsingular (changeX C x) (changeY C x y) := by
  rw [Affine.Nonsingular, Affine.Nonsingular, ← changePointEquation, changePolynomialX,
    changePolynomialY]
  simp only [ne_eq, mul_eq_zero, pow_ne_zero _ (inv_ne_zero C.u.ne_zero), false_or]
  by_cases hY : W.toAffine.polynomialY.evalEval x y = 0 <;>
    simp only [hY, mul_zero, add_zero, not_true_eq_false, not_false_eq_true, or_false, or_true]

private lemma changeY_negY (x y : K) :
    changeY C x (W.toAffine.negY x y) = (C • W).toAffine.negY (changeX C x) (changeY C x y) := by
  simp only [Affine.negY, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val,
    changeX, changeY]
  field_simp
  ring

private lemma changeX_addX (x₁ x₂ ℓ : K) :
    changeX C (W.toAffine.addX x₁ x₂ ℓ) =
      (C • W).toAffine.addX (changeX C x₁) (changeX C x₂) ((ℓ - C.s) / (C.u : K)) := by
  simp only [Affine.addX, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val, changeX]
  field_simp
  ring

private lemma changeY_addY (x₁ x₂ y₁ ℓ : K) :
    changeY C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) =
      (C • W).toAffine.addY (changeX C x₁) (changeX C x₂) (changeY C x₁ y₁)
        ((ℓ - C.s) / (C.u : K)) := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, Units.val_inv_eq_inv_val, changeX, changeY]
  field_simp
  ring

private lemma changeSlope {x₁ x₂ y₁ y₂ : K} (h₁ : W.toAffine.Equation x₁ y₁)
    (h₂ : W.toAffine.Equation x₂ y₂) (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (changeX C x₁) (changeX C x₂) (changeY C x₁ y₁) (changeY C x₂ y₂) =
      (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) / (C.u : K) := by
  by_cases hx : x₁ = x₂
  · subst x₂
    have hy : y₁ ≠ W.toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    obtain hy_eq | hy_eq := Affine.Y_eq_of_X_eq h₁ h₂ rfl
    · subst y₂
      have hden : W.toAffine.polynomialY.evalEval x₁ y₁ ≠ 0 := by
        have heq : W.toAffine.polynomialY.evalEval x₁ y₁ = y₁ - W.toAffine.negY x₁ y₁ := by
          rw [Affine.evalEval_polynomialY, Affine.negY]
          ring
        rw [heq]
        exact sub_ne_zero.mpr hy
      have hy' : changeY C x₁ y₁ ≠ (C • W).toAffine.negY (changeX C x₁) (changeY C x₁ y₁) := by
        rwa [← changeY_negY, Ne, changeY_inj]
      rw [Affine.slope_of_Y_ne_eq_evalEval rfl hy', Affine.slope_of_Y_ne_eq_evalEval rfl hy,
        changePolynomialX, changePolynomialY]
      generalize W.toAffine.polynomialY.evalEval x₁ y₁ = D at hden ⊢
      field_simp
      ring
    · exact (hy hy_eq).elim
  · have hx' : changeX C x₁ ≠ changeX C x₂ := fun h => hx (changeX_injective C h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hnum : changeY C x₁ y₁ - changeY C x₂ y₂ =
        ((y₁ - y₂) - C.s * (x₁ - x₂)) / (C.u : K) ^ 3 := by
      simp only [changeY, ← sub_div]
      congr 1
      ring
    have hden : changeX C x₁ - changeX C x₂ = (x₁ - x₂) / (C.u : K) ^ 2 := by
      simp only [changeX, ← sub_div]
      congr 1
      ring
    rw [hnum, hden]
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    generalize x₁ - x₂ = D at hd ⊢
    field_simp

end Coordinates

section Points

private def changePoint : W.toAffine.Point → (C • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (changeX C x) (changeY C x y) ((changePointNonsingular C W x y).mp h)

private lemma changePoint_some {x y : K} (h : W.toAffine.Nonsingular x y) :
    changePoint C W (.some x y h) =
      .some (changeX C x) (changeY C x y) ((changePointNonsingular C W x y).mp h) := rfl

private lemma some_eq_of_coordinates {W : WeierstrassCurve K} {x y x' y' : K}
    {h : W.toAffine.Nonsingular x y} {h' : W.toAffine.Nonsingular x' y'}
    (hx : x = x') (hy : y = y') : Affine.Point.some x y h = Affine.Point.some x' y' h' := by
  subst x' y'
  rfl

private lemma changePoint_add (P Q : W.toAffine.Point) :
    changePoint C W (P + Q) = changePoint C W P + changePoint C W Q := by
  cases P with
  | zero =>
    change changePoint C W (0 + Q) = 0 + changePoint C W Q
    simp only [zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change changePoint C W (_ + 0) = _ + 0
      simp only [add_zero]
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
      · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, changePoint_some, changePoint_some,
          Affine.Point.add_of_Y_eq (congrArg (changeX C) hxy.1)]
        · rfl
        · rw [hxy.2, hxy.1, changeY_negY]
      · have hxy' : ¬(changeX C x₁ = changeX C x₂ ∧
            changeY C x₁ y₁ = (C • W).toAffine.negY (changeX C x₂) (changeY C x₂ y₂)) := by
          rintro ⟨hx, hy⟩
          have hx' := changeX_injective C hx
          subst x₂
          rw [← changeY_negY, changeY_inj] at hy
          exact hxy ⟨rfl, hy⟩
        rw [Affine.Point.add_some hxy, changePoint_some, changePoint_some, changePoint_some,
          Affine.Point.add_some hxy']
        exact some_eq_of_coordinates (by rw [changeX_addX, changeSlope C W h₁.1 h₂.1 hxy])
          (by rw [changeY_addY, changeSlope C W h₁.1 h₂.1 hxy])

private lemma changePoint_injective : Function.Injective (changePoint C W) := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hQ =>
      rw [changePoint_some] at h
      change Affine.Point.zero = _ at h
      cases h
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      rw [changePoint_some] at h
      change _ = Affine.Point.zero at h
      cases h
    | some x₂ y₂ h₂ =>
      rw [changePoint_some, changePoint_some, Affine.Point.some.injEq] at h
      obtain ⟨hx, hy⟩ := h
      have hx' := changeX_injective C hx
      subst x₂
      exact some_eq_of_coordinates rfl ((changeY_inj C x₁ y₁ y₂).mp hy)

private lemma changePoint_surjective : Function.Surjective (changePoint C W) := by
  intro P
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x' y' h' =>
    have hx := changeX_of C x'
    have hy := changeY_of C x' y'
    have h : W.toAffine.Nonsingular ((C.u : K) ^ 2 * x' + C.r)
        ((C.u : K) ^ 3 * y' + (C.u : K) ^ 2 * C.s * x' + C.t) := by
      rwa [changePointNonsingular C W, hx, hy]
    exact ⟨.some _ _ h, some_eq_of_coordinates hx hy⟩

/-- A change of variables induces an additive equivalence of nonsingular points. -/
def changePointEquiv : W.toAffine.Point ≃+ (C • W).toAffine.Point :=
  AddEquiv.ofBijective
    ({ toFun := changePoint C W
       map_zero' := rfl
       map_add' := changePoint_add C W } : W.toAffine.Point →+ (C • W).toAffine.Point)
    ⟨changePoint_injective C W, changePoint_surjective C W⟩

/-- On finite points, the equivalence sends each coordinate to its transformed value. -/
@[simp] lemma changePointEquiv_some {x y : K} (h : W.toAffine.Nonsingular x y) :
    changePointEquiv C W (.some x y h) =
      .some (changeX C x) (changeY C x y) ((changePointNonsingular C W x y).mp h) := rfl

end Points

end

end Conjectures.Goldbach.FnsTwistsAtTwoAux
