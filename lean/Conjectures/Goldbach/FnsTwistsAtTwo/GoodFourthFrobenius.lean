import Conjectures.Goldbach.FnsTwistsAtTwo.GoodFrobenius

/-!
# Fourth Frobenius on the good models at two

On `y² + y = x³ + Ax + B` with rational integer coefficients, multiplication
by four reduces to `(x¹⁶, y¹⁶ + A)`. The second coordinate is the usual fourth
Frobenius coordinate when `A` is even and its negative-point coordinate when
`A` is odd.
-/

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

private lemma reduction_eq_zero (v : Valuation K Γ₀) (x : v.valuationSubring) :
    IsLocalRing.residue v.valuationSubring x = 0 ↔ v (x : K) < 1 :=
  (IsLocalRing.residue_eq_zero_iff x).trans v.mem_maximalIdeal_iff

private lemma reduction_eq_iff (v : Valuation K Γ₀) (x y : v.valuationSubring) :
    IsLocalRing.residue v.valuationSubring x = IsLocalRing.residue v.valuationSubring y ↔
      v ((x : K) - (y : K)) < 1 := by
  rw [← sub_eq_zero, ← map_sub]
  exact reduction_eq_zero v (x - y)

private lemma reduction_sq_eq_self (v : Valuation K Γ₀) (x : v.valuationSubring)
    (h : v ((x : K) ^ 2 - (x : K)) < 1) :
    IsLocalRing.residue v.valuationSubring x ^ 2 = IsLocalRing.residue v.valuationSubring x := by
  have hr := (reduction_eq_iff v (x ^ 2) x).mpr h
  rwa [map_pow] at hr

private lemma residue_two_eq_zero (v : Valuation K Γ₀) (h2 : v (2 : K) < 1) :
    (2 : IsLocalRing.ResidueField v.valuationSubring) = 0 := by
  simpa only [map_ofNat] using (reduction_eq_zero v 2).mpr h2

private lemma square_in_char_two {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination x * y * h2

private lemma fourth_in_char_two {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x y : R) :
    (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, square_in_char_two h2, square_in_char_two h2,
    ← pow_mul, ← pow_mul]

private theorem good_neg_double_reduction (v : Valuation K Γ₀) (h2 : v (2 : K) < 1)
    {W : Affine K} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 1)
    (ha₄ : v W.a₄ ≤ 1) (ha₆ : v W.a₆ ≤ 1)
    (ha₄sq : v (W.a₄ ^ 2 - W.a₄) < 1) (ha₆sq : v (W.a₆ ^ 2 - W.a₆) < 1)
    {x y : v.valuationSubring} (h : W.Nonsingular (x : K) (y : K)) :
    let red := IsLocalRing.residue v.valuationSubring
    let a : v.valuationSubring := ⟨W.a₄, ha₄⟩
    ∃ (X Y : v.valuationSubring) (hXY : W.Nonsingular (X : K) (Y : K)),
      -((2 : ℕ) • Point.some (x : K) (y : K) h) = Point.some (X : K) (Y : K) hXY ∧
        red X = red x ^ 4 + red a ∧ red Y = red y ^ 4 + red a * red x ^ 4 + red a := by
  intro red a
  let O := v.valuationSubring
  let b : O := ⟨W.a₆, ha₆⟩
  have hden := double_denominator_valuation v h2 y.property
  have hden_ne : 2 * (y : K) + 1 ≠ 0 := (map_ne_zero v).mp (by simp [hden])
  have hden_eq : (y : K) - W.negY x y = 2 * (y : K) + 1 := by
    simp only [negY, h₁, h₃, zero_mul, sub_zero]
    ring
  have hne : (y : K) ≠ W.negY x y := sub_ne_zero.mp (hden_eq.symm ▸ hden_ne)
  let m := (3 * (x : K) ^ 2 + W.a₄) / (2 * (y : K) + 1)
  have hm : v m ≤ 1 := by
    dsimp only [m]
    rw [v.map_div, hden, div_one]
    exact (3 * x ^ 2 + a).property
  let m₀ : O := ⟨m, hm⟩
  let X : O := m₀ ^ 2 - x - x
  let Y : O := m₀ * (X - x) + y
  have hs : W.slope x x y y = m := by
    rw [slope_of_Y_ne rfl hne, hden_eq]
    simp only [h₁, h₂, mul_zero, zero_mul, add_zero, sub_zero, m]
  have hX : W.addX x x (W.slope x x y y) = (X : K) := by
    simp only [hs, addX, h₁, h₂, zero_mul, add_zero, sub_zero]
    rfl
  have hY : W.negAddY x x y (W.slope x x y y) = (Y : K) := by
    rw [negAddY, hX, hs]
    rfl
  have hXY : W.Nonsingular (X : K) (Y : K) := by
    simpa only [hX, hY] using W.nonsingular_negAdd h h (fun e => hne e.2)

  have ha : red a ^ 2 = red a := reduction_sq_eq_self v a ha₄sq
  have hb : red b ^ 2 = red b := reduction_sq_eq_self v b ha₆sq
  have h2red : red 2 = 0 := (reduction_eq_zero v 2).mpr h2
  have h3red : red 3 = 1 := by rw [show (3 : O) = 2 + 1 by norm_num, map_add, h2red, map_one, zero_add]
  have h2res := residue_two_eq_zero v h2
  have hm_eq : m₀ * (2 * y + 1) = 3 * x ^ 2 + a := Subtype.ext (div_mul_cancel₀ _ hden_ne)
  have hm_red : red m₀ = red x ^ 2 + red a := by
    simpa only [map_add, map_mul, map_pow, h2red, h3red, map_one, zero_mul,
      zero_add, mul_one, one_mul] using congrArg red hm_eq
  have hX_red : red X = red x ^ 4 + red a := by
    dsimp only [X]
    rw [map_sub, map_sub, map_pow, hm_red, square_in_char_two h2res, sub_sub,
      ← two_mul (red x), h2res, zero_mul, sub_zero, ← pow_mul, ha]
  have heq : y ^ 2 + y = x ^ 3 + a * x + b := by
    apply Subtype.ext
    change (y : K) ^ 2 + (y : K) = (x : K) ^ 3 + W.a₄ * (x : K) + W.a₆
    simpa only [h₁, h₂, h₃, zero_mul, add_zero, one_mul] using (W.equation_iff _ _).mp h.1
  have heq_red : red y ^ 2 + red y = red x ^ 3 + red a * red x + red b := by
    simpa only [map_add, map_pow, map_mul] using congrArg red heq
  have heq_sq : red y ^ 4 + red y ^ 2 = red x ^ 6 + red a * red x ^ 2 + red b := by
    have hsq : (red y ^ 2 + red y) ^ 2 = (red x ^ 3 + red a * red x + red b) ^ 2 :=
      congrArg (fun z : IsLocalRing.ResidueField O => z ^ 2) heq_red
    rwa [square_in_char_two h2res, square_in_char_two h2res, square_in_char_two h2res,
      mul_pow, ← pow_mul, ← pow_mul, ha, hb] at hsq
  have hY_red : red Y = red y ^ 4 + red a * red x ^ 4 + red a := by
    dsimp only [Y]
    rw [map_add, map_mul, map_sub, hX_red, hm_red]
    linear_combination heq_red - heq_sq + ha
  refine ⟨X, Y, hXY, ?_, hX_red, hY_red⟩
  rw [two_nsmul, Point.add_self_of_Y_ne' hne, neg_neg, Point.some.injEq]
  exact ⟨hX, hY⟩

private theorem good_quadruple_reduction (v : Valuation K Γ₀) (h2 : v (2 : K) < 1)
    {W : Affine K} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 1)
    (ha₄ : v W.a₄ ≤ 1) (ha₆ : v W.a₆ ≤ 1)
    (ha₄sq : v (W.a₄ ^ 2 - W.a₄) < 1) (ha₆sq : v (W.a₆ ^ 2 - W.a₆) < 1)
    {x y : v.valuationSubring} (h : W.Nonsingular (x : K) (y : K)) :
    let red := IsLocalRing.residue v.valuationSubring
    let a : v.valuationSubring := ⟨W.a₄, ha₄⟩
    ∃ (X Y : v.valuationSubring) (hXY : W.Nonsingular (X : K) (Y : K)),
      (4 : ℕ) • Point.some (x : K) (y : K) h = Point.some (X : K) (Y : K) hXY ∧
        red X = red x ^ 16 ∧ red Y = red y ^ 16 + red a := by
  intro red a
  obtain ⟨u, w, huw, hD, hux, hwy⟩ := good_neg_double_reduction v h2 h₁ h₂ h₃ ha₄ ha₆ ha₄sq ha₆sq h
  obtain ⟨X, Y, hXY, hD', hXu, hYw⟩ := good_neg_double_reduction v h2 h₁ h₂ h₃ ha₄ ha₆ ha₄sq ha₆sq huw
  have ha : red a ^ 2 = red a := reduction_sq_eq_self v a ha₄sq
  have ha4 : red a ^ 4 = red a := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, ha, ha]
  have h2res := residue_two_eq_zero v h2
  refine ⟨X, Y, hXY, ?_, ?_, ?_⟩
  · calc
      (4 : ℕ) • Point.some (x : K) (y : K) h = -((2 : ℕ) • -((2 : ℕ) • Point.some (x : K) (y : K) h)) := by
        rw [smul_neg, neg_neg, ← mul_nsmul]
      _ = Point.some (X : K) (Y : K) hXY := by rw [hD, hD']
  · rw [hXu, hux, fourth_in_char_two h2res, ← pow_mul, ha4, add_assoc,
      ← two_mul (red a), h2res, zero_mul, add_zero]
  · rw [hYw, hwy, hux]
    simp only [fourth_in_char_two h2res, mul_pow, ← pow_mul]
    rw [ha4]
    linear_combination (red a * red x ^ 16 + red a) * h2res + ha

private abbrev L := AlgebraicClosure ℚ

/-- Fourth Frobenius acts as `[4]` on affine odd torsion when `A` is even and as `[-4]`
when `A` is odd. -/
theorem good_frobenius_fourth_eq (v : Valuation L Γ₀) (h2 : v (2 : L) < 1)
    {p : ℕ} (hp : Odd p) {A B : ℤ} (g : L ≃ₐ[ℚ] L) {x y : L}
    (h : ((goodCurve A B).baseChange L).toAffine.Nonsingular x y)
    (hP : p • Point.some x y h = 0)
    (hgx : v ((g ^ 4) x - x ^ 16) < 1) (hgy : v ((g ^ 4) y - y ^ 16) < 1) :
    Point.map (W' := (goodCurve A B).toAffine) (g ^ 4).toAlgHom (Point.some x y h) =
      if (2 : ℤ) ∣ A then (4 : ℕ) • Point.some x y h else -((4 : ℕ) • Point.some x y h) := by
  let W := ((goodCurve A B).baseChange L).toAffine
  let P : W.Point := .some x y h
  let F := Point.map (W' := (goodCurve A B).toAffine) (g ^ 4).toAlgHom
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ : W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 1 ∧ W.a₄ = (A : L) ∧ W.a₆ = (B : L) := by
    norm_num [W, goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have ha₄ : v W.a₄ ≤ 1 := h₄.symm ▸ intCast_valuation_le_one v A
  have ha₆ : v W.a₆ ≤ 1 := h₆.symm ▸ intCast_valuation_le_one v B
  have ha₄sq : v (W.a₄ ^ 2 - W.a₄) < 1 := h₄.symm ▸ valuation_int_sq_sub_self_lt_one v h2 A
  have ha₆sq : v (W.a₆ ^ 2 - W.a₆) < 1 := h₆.symm ▸ valuation_int_sq_sub_self_lt_one v h2 B
  obtain ⟨hx, hy⟩ := good_coords_integral v h2 hp h hP
  let O := v.valuationSubring
  let red := IsLocalRing.residue O
  let a : O := ⟨W.a₄, ha₄⟩
  let x₀ : O := ⟨x, hx⟩
  let y₀ : O := ⟨y, hy⟩
  have h₀ : W.Nonsingular (x₀ : L) (y₀ : L) := h
  obtain ⟨X, Y, hXY, hD, hX, hY⟩ := good_quadruple_reduction v h2 h₁ h₂ h₃ ha₄ ha₆ ha₄sq ha₆sq h₀
  have hKillD : p • Point.some (X : L) (Y : L) hXY = 0 := by
    rw [← hD, ← mul_nsmul, mul_comm, mul_nsmul, hP, nsmul_zero]
  obtain ⟨hG, hF⟩ : ∃ hG : W.Nonsingular ((g ^ 4) x) ((g ^ 4) y),
      F P = Point.some ((g ^ 4) x) ((g ^ 4) y) hG := by
    dsimp only [F, P]
    rw [Point.map_some]
    exact ⟨_, rfl⟩
  have hKillF : p • Point.some ((g ^ 4) x) ((g ^ 4) y) hG = 0 := by
    rw [← hF, ← map_nsmul, hP, map_zero]
  obtain ⟨hxG, hyG⟩ := good_coords_integral v h2 hp hG hKillF
  let xG : O := ⟨(g ^ 4) x, hxG⟩
  let yG : O := ⟨(g ^ 4) y, hyG⟩
  have hx_red : red xG = red x₀ ^ 16 := by
    have hr : red xG = red (x₀ ^ 16) := (reduction_eq_iff v xG (x₀ ^ 16)).mpr hgx
    rwa [map_pow] at hr
  have hy_red : red yG = red y₀ ^ 16 := by
    have hr : red yG = red (y₀ ^ 16) := (reduction_eq_iff v yG (y₀ ^ 16)).mpr hgy
    rwa [map_pow] at hr
  have hcloseX := (reduction_eq_iff v xG X).mp (hx_red.trans hX.symm)
  have hval₁ : v W.a₁ < 1 := by rw [h₁, map_zero]; exact zero_lt_one
  have hval₂ : v W.a₂ ≤ 1 := by rw [h₂, map_zero]; exact zero_le_one
  have hval₃ : v W.a₃ = 1 := by rw [h₃, map_one]
  have hcompare {Z : O} (hZ : W.Nonsingular (X : L) (Z : L))
      (hKillZ : p • Point.some (X : L) (Z : L) hZ = 0) (hZred : red Z = red y₀ ^ 16) :
      F P = Point.some (X : L) (Z : L) hZ := by
    rw [hF]
    exact odd_torsion_eq_of_close v hp h2 hval₁ hval₂ hval₃ ha₄ ha₆ hG hZ hKillF hKillZ
      hcloseX ((reduction_eq_iff v yG Z).mp (hy_red.trans hZred.symm))

  change F P = if (2 : ℤ) ∣ A then (4 : ℕ) • P else -((4 : ℕ) • P)
  by_cases hEven : (2 : ℤ) ∣ A
  · have ha : red a = 0 := (reduction_eq_zero v a).mpr (by
      change v W.a₄ < 1
      rw [h₄]
      exact (intCast_valuation_lt_one_iff v h2 A).mpr hEven)
    rw [ite_eq_left hEven, show (4 : ℕ) • P = _ from hD]
    apply hcompare hXY hKillD
    rw [hY, ha, add_zero]
  · have ha_one : v (W.a₄ - 1) < 1 := by
      rw [h₄]
      simpa only [Int.cast_sub, Int.cast_one] using
        (intCast_valuation_lt_one_iff v h2 (A - 1)).mpr (by omega)
    have ha : red a = 1 := by simpa only [map_one] using (reduction_eq_iff v a 1).mpr ha_one
    let Z : O := -Y - 1
    have hZeq : W.negY (X : L) (Y : L) = (Z : L) := by
      simp only [negY, h₁, h₃, zero_mul, sub_zero]
      rfl
    have hZ : W.Nonsingular (X : L) (Z : L) := hZeq ▸ (W.nonsingular_neg _ _).mpr hXY
    have hNegD : -((4 : ℕ) • P) = Point.some (X : L) (Z : L) hZ := by
      rw [show (4 : ℕ) • P = _ from hD, Point.neg_some, Point.some.injEq]
      exact ⟨rfl, hZeq⟩
    have hKillZ : p • Point.some (X : L) (Z : L) hZ = 0 := by
      have hKill4 : p • ((4 : ℕ) • P) = 0 := by
        rw [show (4 : ℕ) • P = _ from hD]
        exact hKillD
      rw [← hNegD]
      calc
        p • -((4 : ℕ) • P) = p • -((4 : ℕ) • P) + p • ((4 : ℕ) • P) := by rw [hKill4, add_zero]
        _ = 0 := by rw [← nsmul_add, neg_add_cancel, nsmul_zero]
    rw [ite_eq_right hEven, hNegD]
    apply hcompare hZ hKillZ
    dsimp only [Z]
    rw [map_sub, map_neg, map_one, hY, ha]
    linear_combination -(red y₀ ^ 16 + 1) * residue_two_eq_zero v h2

end Conjectures.Goldbach.FnsTwistsAtTwoAux
