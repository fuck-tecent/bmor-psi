import Conjectures.Goldbach.FnsTwistsAtTwo.ThreeTorsionModel

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

variable {K : Type*} [Field K] [CharZero K]

theorem three_torsion_slope_square {A B x y : K}
    (h : (shortModel A B).toAffine.Nonsingular x y)
    (ht : (3 : ℕ) • Point.some x y h = 0) :
    y ≠ 0 ∧ ((3 * x ^ 2 + A) / (2 * y)) ^ 2 = 3 * x := by
  classical
  have hy : y ≠ 0 := by
    intro hy
    have hneg : y = (shortModel A B).toAffine.negY x y := by
      simp [negY, shortModel, hy]
    have htwo := Point.add_self_of_Y_eq hneg (h₁ := h)
    rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, two_nsmul, one_nsmul, htwo, zero_add] at ht
    exact Point.some_ne_zero h ht
  have he : y ^ 2 = x ^ 3 + A * x + B := by
    simpa [shortModel] using ((shortModel A B).toAffine.equation_iff x y).mp h.1
  have hq := (three_torsion_iff h hy).mp ht
  refine ⟨hy, ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) hy))]
  linear_combination -hq - 12 * x * he

theorem three_torsion_of_quartic_root [IsAlgClosed K] {A B x : K}
    (hΔ : (shortModel A B).Δ ≠ 0)
    (hx : x ^ 4 + 2 * A * x ^ 2 + 4 * B * x - A ^ 2 / 3 = 0) :
    ∃ y, ∃ h : (shortModel A B).toAffine.Nonsingular x y, y ≠ 0 ∧
      (3 : ℕ) • Point.some x y h = 0 := by
  classical
  let W := (shortModel A B).toAffine
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + A * x + B) (n := 2) (by decide)
  have he : W.Equation x y := (W.equation_iff x y).mpr (by simpa [W, shortModel] using hy)
  have hn := (W.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp he
  have hy₀ : y ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hy
    have hsq : (3 * x ^ 2 + A) ^ 2 = 0 := by
      linear_combination -3 * hx - 12 * x * hy
    have hder : 3 * x ^ 2 + A = 0 := by
      by_contra hn
      exact pow_ne_zero _ hn hsq
    rcases hn.2 with hX | hY
    · apply hX
      rw [evalEval_polynomialX]
      simpa [W, shortModel] using congrArg Neg.neg hder
    · apply hY
      simp [evalEval_polynomialY, W, shortModel, h]
  exact ⟨y, hn, hy₀, (three_torsion_iff hn hy₀).mpr (by linear_combination 3 * hx)⟩

end Conjectures.Goldbach.FnsTwistsAtTwoAux
