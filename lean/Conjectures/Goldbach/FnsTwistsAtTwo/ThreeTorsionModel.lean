import Mathlib

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [CharZero K]

def shortModel (A B : K) : WeierstrassCurve K := ⟨0, 0, 0, A, B⟩

private theorem tangent_square_iff {A B x y : K} (he : y ^ 2 = x ^ 3 + A * x + B)
    (hy : y ≠ 0) :
    ((3 * x ^ 2 + A) / (2 * y)) ^ 2 = 3 * x ↔
      3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2 = 0 := by
  have hi : (3 * x ^ 2 + A) ^ 2 - 12 * x * y ^ 2 =
      -(3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2) := by
    linear_combination -12 * x * he
  rw [div_pow, div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) hy))]
  constructor
  · intro h
    linear_combination hi - h
  · intro h
    linear_combination hi - h

/-- The quartic for the affine x-coordinates of the nonzero 3-torsion. -/
theorem three_torsion_iff [DecidableEq K] {A B x y : K}
    (h : (shortModel A B).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    3 • (Point.some x y h) = (0 : (shortModel A B).toAffine.Point) ↔
      3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2 = 0 := by
  let W := (shortModel A B).toAffine
  have he : y ^ 2 = x ^ 3 + A * x + B := by
    simpa [W, shortModel] using (W.equation_iff x y).mp h.1
  have hne : y ≠ W.negY x y := by
    intro e
    change y = -y - 0 * x - 0 at e
    apply mul_ne_zero (by norm_num : (2 : K) ≠ 0) hy
    linear_combination e
  let m := (3 * x ^ 2 + A) / (2 * y)
  have hslope : W.slope x x y y = m := by
    rw [slope_of_Y_ne rfl hne]
    change (3 * x ^ 2 + 2 * 0 * x + A - 0 * y) / (y - (-y - 0 * x - 0)) = m
    dsimp only [m]
    congr 1 <;> ring
  change (3 : ℕ) • (Point.some x y h) = 0 ↔ _
  rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, two_nsmul, one_nsmul, add_eq_zero_iff_eq_neg,
    Point.add_self_of_Y_ne hne, Point.neg_some, Point.some.injEq, hslope]
  constructor
  · intro hsum
    have hX := hsum.1
    change m ^ 2 + 0 * m - 0 - x - x = x at hX
    apply (tangent_square_iff he hy).mp
    change m ^ 2 = 3 * x
    linear_combination hX
  · intro h3
    have hm := (tangent_square_iff he hy).mpr h3
    have hX : W.addX x x m = x := by
      change m ^ 2 + 0 * m - 0 - x - x = x
      linear_combination hm
    refine ⟨hX, ?_⟩
    simp only [addY, negAddY, hX, sub_self, mul_zero, zero_add]
    rfl

/-- A short curve with nonzero discriminant admits a model with coefficients
`(s, 0, 1, 0, 0)` over an algebraically closed field of characteristic zero. -/
theorem exists_three_torsion_model [IsAlgClosed K] (A B : K) (hd : (shortModel A B).Δ ≠ 0) :
    ∃ C : VariableChange K, ∃ s : K, C • shortModel A B = ⟨s, 0, 1, 0, 0⟩ := by
  let q : Polynomial K :=
    Polynomial.C 3 * Polynomial.X ^ 4 + Polynomial.C (6 * A) * Polynomial.X ^ 2 +
      Polynomial.C (12 * B) * Polynomial.X - Polynomial.C (A ^ 2)
  have hdeg : q.degree ≠ 0 := by
    have hd₄ : q.degree = 4 := by
      dsimp only [q]
      compute_degree <;> norm_num
    rw [hd₄]
    decide
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q hdeg
  have hq : 3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2 = 0 := by
    simpa [Polynomial.IsRoot, q] using hx
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + A * x + B) (n := 2) (by decide)
  have he : (shortModel A B).toAffine.Equation x y := by
    apply ((shortModel A B).toAffine.equation_iff x y).mpr
    simpa [shortModel] using hy
  have hy₀ : y ≠ 0 := by
    intro h0
    have hs : (3 * x ^ 2 + A) ^ 2 = 0 := by
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at hy
      linear_combination -hq - 12 * x * hy
    have hderiv : 3 * x ^ 2 + A = 0 := by
      by_contra hn
      exact pow_ne_zero _ hn hs
    have hns := ((shortModel A B).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp he
    rcases hns.2 with hX | hY
    · apply hX
      rw [evalEval_polynomialX]
      change 0 * y - (3 * x ^ 2 + 2 * 0 * x + A) = 0
      linear_combination -hderiv
    · apply hY
      rw [evalEval_polynomialY]
      change 2 * y + 0 * x + 0 = 0
      simp [h0]
  let m := (3 * x ^ 2 + A) / (2 * y)
  have hm : m ^ 2 = 3 * x := (tangent_square_iff hy hy₀).mpr hq
  have ht : m * (2 * y) = 3 * x ^ 2 + A :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hy₀)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (2 * y) (n := 3) (by decide)
  have hu₀ : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hu
    exact (mul_ne_zero (by norm_num) hy₀) hu.symm
  let C : VariableChange K := ⟨Units.mk0 u hu₀, x, m, y⟩
  refine ⟨C, 2 * m / u, ?_⟩
  ext <;> simp only [C, shortModel, variableChange_def, Units.val_inv_eq_inv_val,
    Units.val_mk0, zero_add, mul_zero, sub_zero]
  · rw [div_eq_mul_inv, mul_comm]
  · rw [hm, sub_self, mul_zero]
  · rw [← hu, ← mul_pow, inv_mul_cancel₀ hu₀, one_pow]
  · linear_combination -u⁻¹ ^ 4 * ht
  · linear_combination -u⁻¹ ^ 6 * hy


/-- A positive valuation of the j-invariant yields a model with unit discriminant
whose reduction in characteristic two is `y² + y = x³`. -/
theorem exists_supersingular_model [IsAlgClosed K]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (h2 : v 2 < 1) (A B : K) (hd : (shortModel A B).Δ ≠ 0)
    (hj : v ((shortModel A B).c₄ ^ 3) < v (shortModel A B).Δ) :
    ∃ (C : VariableChange K) (s : K), C • shortModel A B = ⟨s, 0, 1, 0, 0⟩ ∧
      v s < 1 ∧ v (C • shortModel A B).Δ = 1 := by
  obtain ⟨C, s, hC⟩ := exists_three_torsion_model A B hd
  let W : WeierstrassCurve K := ⟨s, 0, 1, 0, 0⟩
  have hsmall : v (W.c₄ ^ 3) < v W.Δ := by
    dsimp only [W]
    rw [← hC, variableChange_c₄, variableChange_Δ, mul_pow, ← pow_mul, map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hj (zero_lt_iff.mpr
      ((map_ne_zero v).mpr (pow_ne_zero _ C.u⁻¹.ne_zero)))
  have h4 : W.c₄ = s * (s ^ 3 - 24) := by
    simp only [W, c₄, b₂, b₄]
    ring
  have hD : W.Δ = s ^ 3 - 27 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    ring
  have h3 : v 3 = 1 := by
    rw [show (3 : K) = 1 + 2 by ring, v.map_one_add_of_lt h2]
  have h24 : v 24 < 1 := by
    rw [show (24 : K) = 3 * 2 ^ 3 by ring, map_mul, h3, one_mul, map_pow]
    simpa only [one_pow] using pow_lt_pow_left₀ h2 zero_le (by decide : 3 ≠ 0)
  have h27 : v 27 = 1 := by rw [show (27 : K) = 3 ^ 3 by ring, map_pow, h3, one_pow]
  have hs : v s < 1 := by
    by_contra! hs
    have hs3 : 1 ≤ v (s ^ 3) := by
      rw [map_pow, ← one_pow (n := 3)]
      gcongr
    have hD' : v W.Δ ≤ v (s ^ 3) := by
      rw [hD]
      exact v.map_sub_le le_rfl (h27.symm ▸ hs3)
    rw [h4, map_pow, map_mul, v.map_sub_eq_of_lt_left (h24.trans_le hs3), map_pow] at hsmall
    have hs3' : 1 ≤ v s ^ 3 := by simpa only [map_pow] using hs3
    have hBound : v s ^ 3 ≤ (v s * v s ^ 3) ^ 3 := by
      gcongr
      calc
        v s = v s * 1 := (mul_one _).symm
        _ ≤ v s * v s ^ 3 := by gcongr
    have hD'' : v W.Δ ≤ v s ^ 3 := by simpa only [map_pow] using hD'
    exact (lt_irrefl _) (hsmall.trans_le (hD''.trans hBound))
  refine ⟨C, s, hC, hs, ?_⟩
  rw [hC]
  change v W.Δ = 1
  rw [hD, v.map_sub_eq_of_lt_right, h27]
  rw [map_pow, h27]
  simpa only [one_pow] using pow_lt_pow_left₀ hs zero_le (by decide : 3 ≠ 0)

end Conjectures.Goldbach.FnsTwistsAtTwoAux


