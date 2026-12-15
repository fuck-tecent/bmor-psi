import Conjectures.Goldbach.FnsTwistsAtTwo.NodalCoordinates

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

private theorem valuation_pow_le_one (v : Valuation K Γ₀) {a : K}
    (ha : v a ≤ 1) (n : ℕ) : v (a ^ n) ≤ 1 := by
  rw [map_pow, ← one_pow (n := n)]
  gcongr

private theorem valuation_mul_integral (v : Valuation K Γ₀) {a b : K}
    (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a * b) ≤ 1 := by
  rw [map_mul]
  calc
    v a * v b ≤ v a * 1 := mul_le_mul_of_nonneg_left hb zero_le
    _ ≤ 1 := by rwa [mul_one]

private theorem valuation_mul_small (v : Valuation K Γ₀) {a b : K}
    (ha : v a < 1) (hb : v b ≤ 1) : v (a * b) < 1 := by
  rw [map_mul]
  calc
    v a * v b ≤ v a * 1 := mul_le_mul_of_nonneg_left hb zero_le
    _ < 1 := by rwa [mul_one]

private theorem valuation_close_trans (v : Valuation K Γ₀) {a b c : K}
    (hab : v (a - b) < 1) (hbc : v (b - c) < 1) : v (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact v.map_add_lt hab hbc

private theorem valuation_square_close (v : Valuation K Γ₀) {a b : K}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hab : v (a - b) < 1) :
    v (a ^ 2 - b ^ 2) < 1 := by
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
  exact valuation_mul_small v hab (v.map_add_le ha hb)

private theorem valuation_fourth_close (v : Valuation K Γ₀) {a b : K}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hab : v (a - b) < 1) :
    v (a ^ 4 - b ^ 4) < 1 := by
  rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring]
  exact valuation_square_close v (valuation_pow_le_one v ha 2) (valuation_pow_le_one v hb 2)
    (valuation_square_close v ha hb hab)

/-- The double remains in the smooth affine locus and has the stated residue coordinates. -/
private theorem nodal_double_affine (v : Valuation K Γ₀) (h2 : v (2 : K) < 1)
    {W : Affine K} (h₁ : W.a₁ = 1) (h₃ : W.a₃ = 0) (ha₂ : v W.a₂ ≤ 1)
    (ha₄ : v W.a₄ < 1) (ha₆ : v W.a₆ < 1) {x y : K} (h : W.Nonsingular x y)
    (hx : v x = 1) (hy : v y ≤ 1) :
    ∃ (X Y : K) (hXY : W.Nonsingular X Y),
      (2 : ℕ) • Point.some x y h = Point.some X Y hXY ∧
      v X = 1 ∧ v Y ≤ 1 ∧ v (X - x ^ 2) < 1 ∧ v (Y - (y ^ 2 + W.a₂ * x ^ 2)) < 1 := by
  have heq : y ^ 2 + x * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
    simpa only [h₁, h₃, one_mul, zero_mul, add_zero] using (W.equation_iff x y).mp h.1
  have hden_eq : y - W.negY x y = 2 * y + x := by
    simp only [negY, h₁, h₃, one_mul, sub_zero]
    ring
  have hden := nodal_tangent_denominator_valuation v h2 hx hy
  have hden_ne : 2 * y + x ≠ 0 := (map_ne_zero v).mp (by rw [hden]; exact one_ne_zero)
  have hne : y ≠ W.negY x y := sub_ne_zero.mp (hden_eq.symm ▸ hden_ne)
  let m := (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - y) / (2 * y + x)
  let X := m ^ 2 + m - W.a₂ - x - x
  let Y := -(m * (X - x) + y) - X
  have hs : W.slope x x y y = m := by
    rw [slope_of_Y_ne rfl hne, hden_eq]
    simp only [h₁, one_mul, m]
  have hX : W.addX x x m = X := by simp only [addX, h₁, one_mul, X]
  have hY : W.addY x x y m = Y := by
    simp only [addY, negY, negAddY, hX, h₁, h₃, one_mul, sub_zero, Y]
  have hXY : W.Nonsingular X Y := by
    simpa only [hs, hX, hY] using W.nonsingular_add h h (fun he => hne he.2)
  refine ⟨X, Y, hXY, ?_, nodal_double_coordinates v h2 hx hy ha₂ ha₄ ha₆ heq⟩
  rw [two_nsmul, Point.add_self_of_Y_ne hne, Point.some.injEq, hs, hX, hY]
  exact ⟨rfl, rfl⟩

/-- Multiplication by four raises both residue coordinates to the fourth power. -/
theorem nodal_quadruple_coordinates (v : Valuation K Γ₀) (h2 : v (2 : K) < 1)
    {W : Affine K} (h₁ : W.a₁ = 1) (h₃ : W.a₃ = 0) (ha₂ : v W.a₂ ≤ 1)
    (ha₂sq : v (W.a₂ ^ 2 - W.a₂) < 1) (ha₄ : v W.a₄ < 1) (ha₆ : v W.a₆ < 1)
    {x y : K} (h : W.Nonsingular x y) (hx : v x = 1) (hy : v y ≤ 1) :
    ∃ (X Y : K) (hXY : W.Nonsingular X Y),
      (4 : ℕ) • Point.some x y h = Point.some X Y hXY ∧
      v X = 1 ∧ v Y ≤ 1 ∧ v (X - x ^ 4) < 1 ∧ v (Y - y ^ 4) < 1 := by
  obtain ⟨u, w, huw, hD, hu, hw, hux, hwy⟩ :=
    nodal_double_affine v h2 h₁ h₃ ha₂ ha₄ ha₆ h hx hy
  obtain ⟨X, Y, hXY, hD', hX, hY, hXu, hYw⟩ :=
    nodal_double_affine v h2 h₁ h₃ ha₂ ha₄ ha₆ huw hu hw
  have hx₂ := valuation_pow_le_one v hx.le 2
  have hy₂ := valuation_pow_le_one v hy 2
  have hx₄ := valuation_pow_le_one v hx.le 4
  have hux₂ : v (u ^ 2 - x ^ 4) < 1 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
    exact valuation_square_close v hu.le hx₂ hux
  let q := y ^ 2 + W.a₂ * x ^ 2
  have ha₂x₂ := valuation_mul_integral v ha₂ hx₂
  have hq : v q ≤ 1 := v.map_add_le hy₂ ha₂x₂
  have hwq : v (w ^ 2 - q ^ 2) < 1 := valuation_square_close v hw hq hwy
  have hdiff : v ((w ^ 2 + W.a₂ * u ^ 2) - (q ^ 2 + W.a₂ * x ^ 4)) < 1 := by
    rw [show (w ^ 2 + W.a₂ * u ^ 2) - (q ^ 2 + W.a₂ * x ^ 4) =
      (w ^ 2 - q ^ 2) + (u ^ 2 - x ^ 4) * W.a₂ by ring]
    exact v.map_add_lt hwq (valuation_mul_small v hux₂ ha₂)
  have ha₂plus : v (W.a₂ ^ 2 + W.a₂) < 1 := by
    rw [show W.a₂ ^ 2 + W.a₂ = (W.a₂ ^ 2 - W.a₂) + 2 * W.a₂ by ring]
    exact v.map_add_lt ha₂sq (valuation_mul_small v h2 ha₂)
  have hqy : v ((q ^ 2 + W.a₂ * x ^ 4) - y ^ 4) < 1 := by
    rw [show (q ^ 2 + W.a₂ * x ^ 4) - y ^ 4 =
      2 * (y ^ 2 * (W.a₂ * x ^ 2)) + (W.a₂ ^ 2 + W.a₂) * x ^ 4 by dsimp [q]; ring]
    exact v.map_add_lt (valuation_mul_small v h2 (valuation_mul_integral v hy₂ ha₂x₂))
      (valuation_mul_small v ha₂plus hx₄)
  refine ⟨X, Y, hXY, ?_, hX, hY, valuation_close_trans v hXu hux₂,
    valuation_close_trans v (valuation_close_trans v hYw hdiff) hqy⟩
  calc
    (4 : ℕ) • Point.some x y h = (2 : ℕ) • ((2 : ℕ) • Point.some x y h) := by
      rw [← mul_nsmul]
    _ = Point.some X Y hXY := by rw [hD, hD']

private abbrev L := AlgebraicClosure ℚ

/-- Fourth arithmetic Frobenius acts as multiplication by sixteen on the smooth affine
odd torsion of an integral nodal model. -/
theorem nodal_frobenius_fourth_eq (v : Valuation L Γ₀) (h2 : v (2 : L) < 1)
    {p : ℕ} (hp : Odd p) {E : WeierstrassCurve ℚ} (ha₁ : E.a₁ = 1) (ha₃ : E.a₃ = 0)
    (ha₂ : v (E.baseChange L).a₂ ≤ 1)
    (ha₂sq : v ((E.baseChange L).a₂ ^ 2 - (E.baseChange L).a₂) < 1)
    (ha₄ : v (E.baseChange L).a₄ < 1) (ha₆ : v (E.baseChange L).a₆ < 1)
    (g : L ≃ₐ[ℚ] L) {x y : L} (h : (E.toAffine.baseChange L).Nonsingular x y)
    (hP : p • Point.some x y h = 0) (hx : v x = 1) (hy : v y ≤ 1)
    (hgx : v ((g ^ 4) x - x ^ 16) < 1) (hgy : v ((g ^ 4) y - y ^ 16) < 1) :
    Point.map (W' := E.toAffine) (g ^ 4).toAlgHom (Point.some x y h) =
      (16 : ℕ) • Point.some x y h := by
  let W := E.toAffine.baseChange L
  let P : W.Point := Point.some x y h
  let F := Point.map (W' := E.toAffine) (g ^ 4).toAlgHom
  have hW₁ : W.a₁ = 1 := by
    simp [W, WeierstrassCurve.baseChange, WeierstrassCurve.map, ha₁]
  have hW₃ : W.a₃ = 0 := by
    simp [W, WeierstrassCurve.baseChange, WeierstrassCurve.map, ha₃]
  obtain ⟨u, w, huw, hD, hu, hw, hux, hwy⟩ :=
    nodal_quadruple_coordinates v h2 hW₁ hW₃ ha₂ ha₂sq ha₄ ha₆ h hx hy
  obtain ⟨X, Y, hXY, hD', hX, _, hXu, hYw⟩ :=
    nodal_quadruple_coordinates v h2 hW₁ hW₃ ha₂ ha₂sq ha₄ ha₆ huw hu hw
  have h16 : (16 : ℕ) • P = Point.some X Y hXY := by
    calc
      (16 : ℕ) • P = (4 : ℕ) • ((4 : ℕ) • P) := by rw [← mul_nsmul]
      _ = Point.some X Y hXY := by rw [hD, hD']
  have hxPow : v (X - x ^ 16) < 1 := by
    rw [show x ^ 16 = (x ^ 4) ^ 4 by ring]
    exact valuation_close_trans v hXu (valuation_fourth_close v hu.le (valuation_pow_le_one v hx.le 4) hux)
  have hyPow : v (Y - y ^ 16) < 1 := by
    rw [show y ^ 16 = (y ^ 4) ^ 4 by ring]
    exact valuation_close_trans v hYw (valuation_fourth_close v hw (valuation_pow_le_one v hy 4) hwy)
  obtain ⟨hG, hF⟩ : ∃ hG : W.Nonsingular ((g ^ 4) x) ((g ^ 4) y),
      F P = Point.some ((g ^ 4) x) ((g ^ 4) y) hG := by
    dsimp only [F, P]
    rw [Point.map_some]
    exact ⟨_, rfl⟩
  have hKillF : p • Point.some ((g ^ 4) x) ((g ^ 4) y) hG = 0 := by
    rw [← hF, ← map_nsmul, hP, map_zero]
  have hKillD : p • Point.some X Y hXY = 0 := by
    rw [← h16, ← mul_nsmul, mul_comm, mul_nsmul, hP, nsmul_zero]
  have hcx : v ((g ^ 4) x - X) < 1 := by
    rw [show (g ^ 4) x - X = ((g ^ 4) x - x ^ 16) - (X - x ^ 16) by ring]
    exact v.map_sub_lt hgx hxPow
  have hcy : v ((g ^ 4) y - Y) < 1 := by
    rw [show (g ^ 4) y - Y = ((g ^ 4) y - y ^ 16) - (Y - y ^ 16) by ring]
    exact v.map_sub_lt hgy hyPow
  have hgrad : v (W.a₁ * X + W.a₃) = 1 := by
    simpa only [hW₁, hW₃, one_mul, add_zero] using hX
  change F P = (16 : ℕ) • P
  rw [hF, h16]
  have hval₁ : v W.a₁ ≤ 1 := by rw [hW₁, map_one]
  have hval₃ : v W.a₃ ≤ 1 := by rw [hW₃, map_zero]; exact zero_le_one
  exact odd_torsion_eq_of_close_of_gradient v hp h2 hval₁ ha₂ hval₃
    ha₄.le ha₆.le hG hXY hKillF hKillD hcx hcy hgrad

end Conjectures.Goldbach.FnsTwistsAtTwoAux
