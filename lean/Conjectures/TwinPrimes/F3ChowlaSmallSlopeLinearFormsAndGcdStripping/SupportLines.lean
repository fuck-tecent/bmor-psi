import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportModes
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportProgress

/- LineMode -/
namespace Chowla02
open Polynomial Finset CubicJet

/-- The dual polynomial built from a numerator U and a denominator
Z R. In applications R may include a whole group Y of prime factors. -/
noncomputable def dualPoly (Z R U : R3) : R3 := R * W (Z*R) U

theorem dualPoly_derivative (Z R U : R3) :
    Z * dualPoly Z R U = derivative ((Z*R)^2 * U) := by
  rw [dualPoly, W, hasseDeriv_one]
  conv_rhs => rw [derivative_mul, derivative_sq, show (2:ZMod 3) = -1 by decide, map_neg, map_one]
  ring

theorem dualPoly_kernel (Z R U : R3) : hasseDeriv 2 (Z * dualPoly Z R U) = 0 := by
  rw [dualPoly_derivative, ← hasseDeriv_one]
  rw [← LinearMap.comp_apply, hasseDeriv_comp, LinearMap.smul_apply,
    show Nat.choose (2+1) 2 = 3 by decide, nsmul_eq_mul, CharP.cast_eq_zero R3 3, zero_mul]

/-- On a prime of the second group the value vanishes, while the
derivative encodes the numerator. This is conditional on the indicated
parametrization, not an identification of all surviving dual modes. -/
theorem dualPoly_residue {P R : R3} (hp : P ∣ R) (Z U : R3) :
    AdjoinRoot.mk P (dualPoly Z R U) = 0 ∧
    AdjoinRoot.mk P (derivative (dualPoly Z R U)) =
      -(AdjoinRoot.mk P (derivative R))^2 * AdjoinRoot.mk P Z * AdjoinRoot.mk P U := by
  have hz : AdjoinRoot.mk P R = 0 := AdjoinRoot.mk_eq_zero.mpr hp
  rw [dualPoly, derivative_mul, map_add, map_mul, map_mul, map_mul, hz, zero_mul, zero_mul, add_zero]
  refine ⟨rfl, ?_⟩
  simp only [W, hasseDeriv_one, derivative_mul, map_add, map_sub, map_mul, hz,
    mul_zero, zero_mul, zero_add]
  ring

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- At an invertible jet with first entry zero the determinant is −cb.
The numerator is now the derivative c, and d is free. -/
noncomputable def lineMode (ψ : AddChar K ℂ) (z k α β : K) : ℂ :=
  ∑ b ∈ nz K, ∑ c ∈ nz K, ∑ d : K, ψ (z*c/(-(c*b))^2 + k*b + α*c + β*d)

theorem lineMode_bound [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z k α β : K) (hz : z ≠ 0) :
    ‖lineMode ψ z k α β‖ ≤ 4 * (Fintype.card K : ℝ)^2 := by
  classical
  by_cases hb : β = 0
  · have he : lineMode ψ z k α β = Fintype.card K *
        ∑ b ∈ nz K, ∑ c ∈ nz K, ψ (z/(b^2*c) + k*b + α*c) := by
      rw [lineMode, mul_sum]
      refine sum_congr rfl fun b h₁ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun c h₂ => ?_
      have hbc : b ≠ 0 := (mem_filter.mp h₁).2
      have hcc : c ≠ 0 := (mem_filter.mp h₂).2
      have hd : z*c/(-(c*b))^2 = z/(b^2*c) := by field_simp
      rw [hd, hb]
      simp only [zero_mul, add_zero, sum_const, card_univ, nsmul_eq_mul]
    rw [he, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (torus_uniform ψ hp z k α hz)
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have hv : ∑ d : K, ψ (β*d) = 0 := by
    have hψ : ψ ≠ 0 := hp
    exact (Equiv.sum_comp (Equiv.mulLeft₀ β hb) ψ).trans
      ((AddChar.sum_eq_ite ψ).trans (ite_eq_right hψ))
  have he : lineMode ψ z k α β = 0 := by
    unfold lineMode
    refine sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
    simp only [AddChar.map_add_eq_mul, ← mul_sum, hv, mul_zero]
  rw [he, norm_zero]
  positivity

end Chowla02

/- Local source credit: Chowla02, Task02Lines.lean. The proof text is included here. -/
