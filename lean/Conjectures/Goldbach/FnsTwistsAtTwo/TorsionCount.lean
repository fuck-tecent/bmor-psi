import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionCount.EDS
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-
Copyright (c) 2026 The iut contributors. All rights reserved.
Released under Apache 2.0 license as described in the file TorsionCount/LICENSE.
Authors: The iut contributors

original-path: `refer/iut/Iut/Torsion/Count.lean`
original-author: Christian Merten (Git author); The iut contributors (file authors)
original-commit: `405008c4c62cf451d297393f7e24611cf44ca55e`
source-snapshot: `07cb1da58f6d428a670dbb5dd6093d428bcbcdd8`
license: Apache-2.0 (see project `LICENSE`)
source-id: IUT-COR312-GEOMETRIC-TORSION-COUNT
modification: Retained the division-polynomial torsion criterion. Added existence of nonzero torsion.
-/

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical

variable {K : Type*} [Field K] {W : Affine K} (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)

include ha₁ ha₃

namespace TorsionCount

section DivisionPolynomial

/-- `Ψ₂Sq(x) = 4 f(x)` for `a₁ = a₃ = 0`. -/
theorem Ψ₂Sq_eval (x : K) :
    W.Ψ₂Sq.eval x = 4 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
  simp only [Ψ₂Sq, b₂, b₄, b₆, ha₁, ha₃, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

section PointEvaluation

variable {x y : K} (h : W.Nonsingular x y)
include h

/-- `Ψ₂Sq(x) = (2y)²` at a point of the curve. -/
theorem Ψ₂Sq_eval_eq : W.Ψ₂Sq.eval x = (2 * y) ^ 2 := by
  rw [Ψ₂Sq_eval ha₁ ha₃, ← (equation_iff₀ ha₁ ha₃ x y).mp h.1]
  ring

/-- `preΨₙ(x)` is the auxiliary sequence of `eₙ`. -/
theorem preΨ_eval (n : ℤ) :
    (W.preΨ n).eval x = preNormEDS ((2 * y) ^ 4) (W.Ψ₃.eval x) (W.preΨ₄.eval x) n := by
  rw [preΨ, ← coe_evalRingHom, map_preNormEDS, coe_evalRingHom, eval_pow, Ψ₂Sq_eval_eq ha₁ ha₃ h,
    ← pow_mul]

/-- `eₙ² = ΨSqₙ(x)`. -/
theorem eds_sq_eq (n : ℤ) : eds W x y n ^ 2 = (W.ΨSq n).eval x := by
  rw [eds, normEDS, ΨSq, eval_mul, eval_pow, preΨ_eval ha₁ ha₃ h, mul_pow, ite_pow, one_pow,
    apply_ite (eval x), eval_one, Ψ₂Sq_eval_eq ha₁ ha₃ h]

variable [CharZero K]

/-- `n • P = 0 ↔ ΨSqₙ(x) = 0` for an affine point `P = (x, y)`. -/
theorem smul_eq_zero_iff_ΨSq (n : ℕ) :
    n • Point.some x y h = 0 ↔ (W.ΨSq n).eval x = 0 := by
  rw [smul_eq_zero_iff_eds ha₁ ha₃ h, ← eds_sq_eq ha₁ ha₃ h, pow_eq_zero_iff two_ne_zero]

end PointEvaluation

variable [IsAlgClosed K] [W.IsElliptic]

/-- Every `x₁` is the `x`-coordinate of a point of `W`. -/
theorem exists_point (x₁ : K) : ∃ y₁, W.Nonsingular x₁ y₁ := by
  obtain ⟨y₁, hy₁⟩ := IsAlgClosed.exists_pow_nat_eq (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)
    two_pos
  exact ⟨y₁, equation_iff_nonsingular.mp ((equation_iff₀ ha₁ ha₃ x₁ y₁).mpr hy₁)⟩

end DivisionPolynomial

end TorsionCount

variable [CharZero K]

variable [IsAlgClosed K] [W.IsElliptic]

/-- On an elliptic curve with vanishing a₁ and a₃, every prime has nonzero torsion. -/
theorem exists_nonzero_prime_torsion {p : ℕ} (hp : p.Prime) :
    ∃ P : W.Point, P ≠ 0 ∧ p • P = 0 := by
  have hpK : ((p : ℤ) : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdegree : 0 < (W.ΨSq p).natDegree :=
    W.natDegree_ΨSq_pos (by simpa only [Int.natAbs_natCast] using hp.one_lt) hpK
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (W.ΨSq p) (degree_ne_of_natDegree_ne hdegree.ne')
  obtain ⟨y, hxy⟩ := TorsionCount.exists_point ha₁ ha₃ x
  exact ⟨Point.some x y hxy, Point.some_ne_zero hxy,
    (TorsionCount.smul_eq_zero_iff_ΨSq ha₁ ha₃ hxy p).mpr hx⟩

end Conjectures.Goldbach.FnsTwistsAtTwoAux
