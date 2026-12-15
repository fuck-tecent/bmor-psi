import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.Ring

/-!
# Algebraic identities for the A060748 lambda descent

This module isolates the polynomial and linear-algebra part of the lambda
descent used in the A060748 note.  It works over an arbitrary field `K` with
`(3 : K) ≠ 0` and a supplied primitive third root of unity.

The module does not define an elliptic-curve group, a Kummer map, a Selmer
group, or local solvability.  It proves only the reusable identities needed
before those arithmetic ingredients enter.
-/

namespace OEIS.A060748

/-- Field data used by the cubic factorization and the linear inverse.

For a field, `(3 : K) ≠ 0` is the characteristic-not-three condition.  The
primitive-root field is kept explicit so that the same results apply to every
field containing a primitive third root of unity. -/
structure CubeRootData (K : Type*) [Field K] where
  ω : K
  three_ne_zero : (3 : K) ≠ 0
  primitive : IsPrimitiveRoot ω 3

namespace CubeRootData

variable {K : Type*} [Field K] (c : CubeRootData K)

/-- A primitive third root satisfies the quadratic relation
`ω² + ω + 1 = 0`. -/
theorem square_add_add_one : c.ω ^ 2 + c.ω + 1 = 0 := by
  have hne : c.ω - 1 ≠ 0 :=
    sub_ne_zero.mpr (c.primitive.ne_one (by decide))
  have hmul : (c.ω - 1) * (c.ω ^ 2 + c.ω + 1) = 0 := by
    calc
      (c.ω - 1) * (c.ω ^ 2 + c.ω + 1) = c.ω ^ 3 - 1 := by ring
      _ = 0 := by rw [c.primitive.pow_eq_one, sub_self]
  rcases mul_eq_zero.mp hmul with hzero | hzero
  · exact False.elim (hne hzero)
  · exact hzero

/-- The norm identity `(1 - ω)(1 - ω²) = 3`. -/
theorem one_sub_mul_one_sub_sq : (1 - c.ω) * (1 - c.ω ^ 2) = 3 := by
  calc
    (1 - c.ω) * (1 - c.ω ^ 2)
      = 3 - (c.ω ^ 2 + c.ω + 1) + (c.ω ^ 3 - 1) := by ring
    _ = 3 := by
      rw [c.square_add_add_one, c.primitive.pow_eq_one]
      ring

theorem one_sub_omega_ne_zero : 1 - c.ω ≠ 0 := by
  intro hzero
  apply c.three_ne_zero
  rw [← c.one_sub_mul_one_sub_sq, hzero, zero_mul]

theorem one_sub_omega_sq_ne_zero : 1 - c.ω ^ 2 ≠ 0 := by
  intro hzero
  apply c.three_ne_zero
  rw [← c.one_sub_mul_one_sub_sq, hzero, mul_zero]

/-- The factorization written in the A060748 note:
`(x + y)(x + ωy)(x + ω²y) = x³ + y³`. -/
theorem cube_sum_factorization (x y : K) :
    (x + y) * (x + c.ω * y) * (x + c.ω ^ 2 * y) = x ^ 3 + y ^ 3 := by
  calc
    (x + y) * (x + c.ω * y) * (x + c.ω ^ 2 * y)
      = x ^ 3 + (c.ω ^ 2 + c.ω + 1) * (x ^ 2 * y + x * y ^ 2)
          + (c.ω ^ 3 - 1) * x * y ^ 2 + c.ω ^ 3 * y ^ 3 := by ring
    _ = x ^ 3 + y ^ 3 := by
      rw [c.square_add_add_one, c.primitive.pow_eq_one]
      ring

/-- The transpose orientation used by the `v - ωu` inverse:
`(x + y)(ωx + y)(ω²x + y) = x³ + y³`. -/
theorem mixed_cube_sum_factorization (x y : K) :
    (x + y) * (c.ω * x + y) * (c.ω ^ 2 * x + y) = x ^ 3 + y ^ 3 := by
  calc
    (x + y) * (c.ω * x + y) * (c.ω ^ 2 * x + y)
      = (y + x) * (y + c.ω * x) * (y + c.ω ^ 2 * x) := by ring
    _ = y ^ 3 + x ^ 3 := c.cube_sum_factorization y x
    _ = x ^ 3 + y ^ 3 := by ring

/-- If `x³ + y³ = m` is nonzero, none of the three linear factors vanishes. -/
theorem linear_factors_ne_zero {x y m : K}
    (hm : x ^ 3 + y ^ 3 = m) (hm0 : m ≠ 0) :
    x + y ≠ 0 ∧ x + c.ω * y ≠ 0 ∧ x + c.ω ^ 2 * y ≠ 0 := by
  have hfac :
      (x + y) * (x + c.ω * y) * (x + c.ω ^ 2 * y) = m :=
    (c.cube_sum_factorization x y).trans hm
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    apply hm0
    calc
      m = (x + y) * (x + c.ω * y) * (x + c.ω ^ 2 * y) := hfac.symm
      _ = 0 := by rw [hzero]; simp
  · intro hzero
    apply hm0
    calc
      m = (x + y) * (x + c.ω * y) * (x + c.ω ^ 2 * y) := hfac.symm
      _ = 0 := by rw [hzero]; simp
  · intro hzero
    apply hm0
    calc
      m = (x + y) * (x + c.ω * y) * (x + c.ω ^ 2 * y) := hfac.symm
      _ = 0 := by rw [hzero]; simp

/-- A representative `x + y = βu³` of a nonzero cube class has nonzero
coefficient and nonzero cube root. -/
theorem cube_class_representative_ne_zero {x y m β u : K}
    (hm : x ^ 3 + y ^ 3 = m) (hm0 : m ≠ 0)
    (hclass : x + y = β * u ^ 3) :
    β ≠ 0 ∧ u ≠ 0 := by
  have hxy : x + y ≠ 0 := by
    intro h
    apply hm0
    calc
      m = x ^ 3 + y ^ 3 := hm.symm
      _ = (x + y) * (x ^ 2 - x * y + y ^ 2) := by ring
      _ = 0 := by rw [h, zero_mul]
  refine ⟨?_, ?_⟩
  · intro hβ
    apply hxy
    rw [hclass, hβ, zero_mul]
  · intro hu
    apply hxy
    rw [hclass, hu]
    simp

/-- The reusable descent identity.  If the first factor is represented by
`βu³`, then the product of the other two factors is `(m / β)(u⁻¹)³`. -/
theorem descent_other_factors_eq {x y m β u : K}
    (hm : x ^ 3 + y ^ 3 = m) (hm0 : m ≠ 0)
    (hclass : x + y = β * u ^ 3) :
    (x + c.ω * y) * (x + c.ω ^ 2 * y) = (m / β) * (u⁻¹) ^ 3 := by
  have hne : β ≠ 0 ∧ u ≠ 0 :=
    cube_class_representative_ne_zero hm hm0 hclass
  have hfac :
      (β * u ^ 3) * ((x + c.ω * y) * (x + c.ω ^ 2 * y)) = m := by
    calc
      (β * u ^ 3) * ((x + c.ω * y) * (x + c.ω ^ 2 * y))
        = (x + y) * (x + c.ω * y) * (x + c.ω ^ 2 * y) := by
          rw [hclass]
          ring
      _ = x ^ 3 + y ^ 3 := c.cube_sum_factorization x y
      _ = m := hm
  have hother :
      (x + c.ω * y) * (x + c.ω ^ 2 * y) = m / (β * u ^ 3) := by
    rw [eq_div_iff (mul_ne_zero hne.1 (pow_ne_zero 3 hne.2))]
    calc
      (x + c.ω * y) * (x + c.ω ^ 2 * y) * (β * u ^ 3)
        = (β * u ^ 3) * ((x + c.ω * y) * (x + c.ω ^ 2 * y)) := by ring
      _ = m := hfac
  rw [hother]
  calc
    m / (β * u ^ 3) = m * (β⁻¹ * (u ^ 3)⁻¹) := by
      rw [div_eq_mul_inv, mul_inv]
    _ = (m / β) * (u⁻¹) ^ 3 := by
      rw [div_eq_mul_inv, inv_pow]
      ring

/-- The three factors in the transpose orientation. -/
def mixedLinearFactors (x y : K) : K × K × K :=
  (x + y, c.ω * x + y, c.ω ^ 2 * x + y)

/-- Linear compatibility for a triple `(u, v, w)`.  The two differences
`v - ωu` and `w - ω²u` must be scalar multiples of one common `y`, with
scalars `1 - ω` and `1 - ω²`. -/
def mixedCompatible (u v w : K) : Prop :=
  (1 - c.ω ^ 2) * (v - c.ω * u) =
    (1 - c.ω) * (w - c.ω ^ 2 * u)

/-- Explicit reconstruction from a compatible triple. -/
def reconstructMixed (u v w : K) : K × K :=
  (u - (v - c.ω * u) / (1 - c.ω), (v - c.ω * u) / (1 - c.ω))

theorem mixedCompatible_mixedLinearFactors (x y : K) :
    mixedCompatible c (x + y) (c.ω * x + y) (c.ω ^ 2 * x + y) := by
  dsimp [mixedCompatible]
  ring

theorem reconstructMixed_y_relation (u v w : K) :
    (1 - c.ω) * (reconstructMixed c u v w).2 = v - c.ω * u := by
  dsimp [reconstructMixed]
  rw [mul_comm, div_mul_cancel₀ _ c.one_sub_omega_ne_zero]

theorem reconstructMixed_first (u v w : K) :
    (reconstructMixed c u v w).1 + (reconstructMixed c u v w).2 = u := by
  dsimp [reconstructMixed]
  ring

theorem reconstructMixed_second (u v w : K) :
    c.ω * (reconstructMixed c u v w).1 + (reconstructMixed c u v w).2 = v := by
  calc
    c.ω * (reconstructMixed c u v w).1 + (reconstructMixed c u v w).2
      = c.ω * u + (1 - c.ω) * (reconstructMixed c u v w).2 := by
        dsimp [reconstructMixed]
        ring
    _ = c.ω * u + (v - c.ω * u) := by
      rw [c.reconstructMixed_y_relation u v w]
    _ = v := by ring

theorem reconstructMixed_third_difference {u v w : K}
    (hcompat : mixedCompatible c u v w) :
    (1 - c.ω ^ 2) * (reconstructMixed c u v w).2 = w - c.ω ^ 2 * u := by
  apply mul_left_cancel₀ c.one_sub_omega_ne_zero
  calc
    (1 - c.ω) * ((1 - c.ω ^ 2) * (reconstructMixed c u v w).2)
      = (1 - c.ω ^ 2) * ((1 - c.ω) * (reconstructMixed c u v w).2) := by ring
    _ = (1 - c.ω ^ 2) * (v - c.ω * u) := by
      rw [c.reconstructMixed_y_relation u v w]
    _ = (1 - c.ω) * (w - c.ω ^ 2 * u) := hcompat

theorem reconstructMixed_third {u v w : K}
    (hcompat : mixedCompatible c u v w) :
    c.ω ^ 2 * (reconstructMixed c u v w).1 + (reconstructMixed c u v w).2 = w := by
  calc
    c.ω ^ 2 * (reconstructMixed c u v w).1 + (reconstructMixed c u v w).2
      = c.ω ^ 2 * u + (1 - c.ω ^ 2) * (reconstructMixed c u v w).2 := by
        dsimp [reconstructMixed]
        ring
    _ = c.ω ^ 2 * u + (w - c.ω ^ 2 * u) := by
      rw [c.reconstructMixed_third_difference hcompat]
    _ = w := by ring

/-- A compatible triple reconstructs all three linear factors. -/
theorem reconstructMixed_spec {u v w : K}
    (hcompat : mixedCompatible c u v w) :
    mixedLinearFactors c (reconstructMixed c u v w).1 (reconstructMixed c u v w).2 =
      (u, v, w) := by
  apply Prod.ext
  · exact c.reconstructMixed_first u v w
  · apply Prod.ext
    · exact c.reconstructMixed_second u v w
    · exact c.reconstructMixed_third hcompat

/-- Reconstruction is inverse to the linear-factor map. -/
theorem reconstructMixed_mixedLinearFactors (x y : K) :
    reconstructMixed c (x + y) (c.ω * x + y) (c.ω ^ 2 * x + y) = (x, y) := by
  have hq :
      (1 - c.ω) * (reconstructMixed c (x + y) (c.ω * x + y) (c.ω ^ 2 * x + y)).2 =
        (c.ω * x + y) - c.ω * (x + y) :=
    c.reconstructMixed_y_relation (x + y) (c.ω * x + y) (c.ω ^ 2 * x + y)
  have hy : (1 - c.ω) * y = (c.ω * x + y) - c.ω * (x + y) := by ring
  have hsame :
      (reconstructMixed c (x + y) (c.ω * x + y) (c.ω ^ 2 * x + y)).2 = y :=
    mul_left_cancel₀ c.one_sub_omega_ne_zero (hq.trans hy.symm)
  apply Prod.ext
  · calc
      (reconstructMixed c (x + y) (c.ω * x + y) (c.ω ^ 2 * x + y)).1
        = (x + y) -
            (reconstructMixed c (x + y) (c.ω * x + y) (c.ω ^ 2 * x + y)).2 := rfl
      _ = (x + y) - y := by rw [hsame]
      _ = x := by ring
  · exact hsame

/-- Equality of the three linear factors determines the original pair. -/
theorem mixedLinearFactors_unique {x y x' y' : K}
    (hfactors : mixedLinearFactors c x y = mixedLinearFactors c x' y') :
    x = x' ∧ y = y' := by
  have hfirst : x + y = x' + y' := congrArg (fun t => t.1) hfactors
  have hsecond : c.ω * x + y = c.ω * x' + y' :=
    congrArg (fun t => t.2.1) hfactors
  have hy_scalar : (1 - c.ω) * y = (1 - c.ω) * y' := by
    calc
      (1 - c.ω) * y = (c.ω * x + y) - c.ω * (x + y) := by ring
      _ = (c.ω * x' + y') - c.ω * (x' + y') := by rw [hfirst, hsecond]
      _ = (1 - c.ω) * y' := by ring
  have hy : y = y' := mul_left_cancel₀ c.one_sub_omega_ne_zero hy_scalar
  have hx : x = x' := by
    calc
      x = (x + y) - y := by ring
      _ = (x' + y') - y' := by rw [hfirst, hy]
      _ = x' := by ring
  exact ⟨hx, hy⟩

/-- Explicit equivalence between pairs and compatible linear-factor triples. -/
def mixedLinearFactorsEquiv :
    K × K ≃ {t : K × K × K // mixedCompatible c t.1 t.2.1 t.2.2} where
  toFun p :=
    ⟨mixedLinearFactors c p.1 p.2, c.mixedCompatible_mixedLinearFactors p.1 p.2⟩
  invFun t := reconstructMixed c t.1.1 t.1.2.1 t.1.2.2
  left_inv p := c.reconstructMixed_mixedLinearFactors p.1 p.2
  right_inv t :=
    Subtype.ext (c.reconstructMixed_spec t.2)

end CubeRootData

/-- Affine rational points on `x³ + y³ = m`. -/
abbrev CubicCurvePoint (m : ℚ) : Type :=
  {p : ℚ × ℚ // p.1 ^ 3 + p.2 ^ 3 = m}

/-- Scaling both coordinates by a nonzero rational `c` is an explicit
bijection from the points on `m` to the points on `c³m`. -/
def cubicCurvePointScale (m : ℚ) {c : ℚ} (hc : c ≠ 0) :
    CubicCurvePoint m ≃ CubicCurvePoint (c ^ 3 * m) where
  toFun p := ⟨(c * p.1.1, c * p.1.2), by
    calc
      (c * p.1.1) ^ 3 + (c * p.1.2) ^ 3
        = c ^ 3 * (p.1.1 ^ 3 + p.1.2 ^ 3) := by ring
      _ = c ^ 3 * m := by rw [p.2]⟩
  invFun p := ⟨(c⁻¹ * p.1.1, c⁻¹ * p.1.2), by
    have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
    have hcancel : (c⁻¹) ^ 3 * c ^ 3 = 1 := by
      rw [inv_pow]
      exact inv_mul_cancel₀ hc3
    calc
      (c⁻¹ * p.1.1) ^ 3 + (c⁻¹ * p.1.2) ^ 3
        = (c⁻¹) ^ 3 * (p.1.1 ^ 3 + p.1.2 ^ 3) := by ring
      _ = (c⁻¹) ^ 3 * (c ^ 3 * m) := by rw [p.2]
      _ = ((c⁻¹) ^ 3 * c ^ 3) * m := by ring
      _ = m := by rw [hcancel, one_mul]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp
      calc
        c⁻¹ * (c * p.1.1) = (c⁻¹ * c) * p.1.1 := by ring
        _ = p.1.1 := by rw [inv_mul_cancel₀ hc, one_mul]
    · dsimp
      calc
        c⁻¹ * (c * p.1.2) = (c⁻¹ * c) * p.1.2 := by ring
        _ = p.1.2 := by rw [inv_mul_cancel₀ hc, one_mul]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp
      calc
        c * (c⁻¹ * p.1.1) = (c * c⁻¹) * p.1.1 := by ring
        _ = p.1.1 := by rw [mul_inv_cancel₀ hc, one_mul]
    · dsimp
      calc
        c * (c⁻¹ * p.1.2) = (c * c⁻¹) * p.1.2 := by ring
        _ = p.1.2 := by rw [mul_inv_cancel₀ hc, one_mul]

theorem cubicCurvePointScale_apply (m : ℚ) {c : ℚ} (hc : c ≠ 0)
    (p : CubicCurvePoint m) :
    (cubicCurvePointScale m hc p).1 = (c * p.1.1, c * p.1.2) := rfl

theorem cubicCurvePointScale_symm_apply (m : ℚ) {c : ℚ} (hc : c ≠ 0)
    (p : CubicCurvePoint (c ^ 3 * m)) :
    ((cubicCurvePointScale m hc).symm p).1 = (c⁻¹ * p.1.1, c⁻¹ * p.1.2) := rfl

end OEIS.A060748
