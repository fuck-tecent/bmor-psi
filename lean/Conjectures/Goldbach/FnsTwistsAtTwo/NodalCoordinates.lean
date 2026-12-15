import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionReduction

/-!
# Doubling on the smooth affine locus of a nodal reduction

On a model reducing to `y² + xy = x³ + a₂x²`, a point with unit x-coordinate
has an integral double. In the residue field its double has coordinates
`(x², y² + a₂x²)`.
-/

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- The tangent denominator on the nodal model has valuation one at a point with unit x. -/
theorem nodal_tangent_denominator_valuation (v : Valuation K Γ₀) (h2 : v (2 : K) < 1)
    {x y : K} (hx : v x = 1) (hy : v y ≤ 1) : v (2 * y + x) = 1 := by
  have h2y : v (2 * y) < 1 := by
    rw [map_mul]
    calc
      v (2 : K) * v y ≤ v (2 : K) * 1 := mul_le_mul_of_nonneg_left hy zero_le
      _ < 1 := by simpa only [mul_one] using h2
  rw [v.map_add_eq_of_lt_right (hx.symm ▸ h2y), hx]

/-- On the integral model with `a₁ = 1`, `a₃ = 0` and `a₄, a₆` in the maximal ideal,
the double of a point with unit x has unit x and reduces to `(x², y² + a₂x²)`. -/
theorem nodal_double_coordinates (v : Valuation K Γ₀) (h2 : v (2 : K) < 1)
    {x y a₂ a₄ a₆ : K} (hx : v x = 1) (hy : v y ≤ 1) (ha₂ : v a₂ ≤ 1)
    (ha₄ : v a₄ < 1) (ha₆ : v a₆ < 1)
    (heq : y ^ 2 + x * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) :
    let m := (3 * x ^ 2 + 2 * a₂ * x + a₄ - y) / (2 * y + x)
    let X := m ^ 2 + m - a₂ - x - x
    let Y := -(m * (X - x) + y) - X
    v X = 1 ∧ v Y ≤ 1 ∧ v (X - x ^ 2) < 1 ∧ v (Y - (y ^ 2 + a₂ * x ^ 2)) < 1 := by
  intro m X Y
  have hden := nodal_tangent_denominator_valuation v h2 hx hy
  have hden_ne : 2 * y + x ≠ 0 := (map_ne_zero v).mp (by simp [hden])
  let O := v.valuationSubring
  let red := IsLocalRing.residue O
  let x₀ : O := ⟨x, hx.le⟩
  let y₀ : O := ⟨y, hy⟩
  let a₂₀ : O := ⟨a₂, ha₂⟩
  let a₄₀ : O := ⟨a₄, ha₄.le⟩
  let a₆₀ : O := ⟨a₆, ha₆.le⟩
  have hm : v m ≤ 1 := by
    dsimp only [m]
    rw [v.map_div, hden, div_one]
    exact (3 * x₀ ^ 2 + 2 * a₂₀ * x₀ + a₄₀ - y₀).property
  let m₀ : O := ⟨m, hm⟩
  let X₀ : O := m₀ ^ 2 + m₀ - a₂₀ - x₀ - x₀
  let Y₀ : O := -(m₀ * (X₀ - x₀) + y₀) - X₀
  have red_eq_zero (z : O) : red z = 0 ↔ v (z : K) < 1 :=
    (IsLocalRing.residue_eq_zero_iff z).trans v.mem_maximalIdeal_iff
  have hxred_ne : red x₀ ≠ 0 := fun h => hx.not_lt ((red_eq_zero x₀).mp h)
  have h2red : red 2 = 0 := (red_eq_zero 2).mpr h2
  have h3red : red 3 = 1 := by rw [show (3 : O) = 2 + 1 by norm_num, map_add, h2red, map_one, zero_add]
  have h2res : (2 : IsLocalRing.ResidueField O) = 0 := by simpa only [map_ofNat] using h2red
  have ha₄red : red a₄₀ = 0 := (red_eq_zero a₄₀).mpr ha₄
  have ha₆red : red a₆₀ = 0 := (red_eq_zero a₆₀).mpr ha₆
  have heq₀ : y₀ ^ 2 + x₀ * y₀ = x₀ ^ 3 + a₂₀ * x₀ ^ 2 + a₄₀ * x₀ + a₆₀ := Subtype.ext heq
  have heq_red : red y₀ ^ 2 + red x₀ * red y₀ = red x₀ ^ 3 + red a₂₀ * red x₀ ^ 2 := by
    simpa only [map_add, map_pow, map_mul, ha₄red, ha₆red, zero_mul, add_zero] using congrArg red heq₀

  let t := red y₀ / red x₀
  have ht_mul : t * red x₀ = red y₀ := div_mul_cancel₀ _ hxred_ne
  have ht_eq : t ^ 2 + t = red x₀ + red a₂₀ := by
    dsimp only [t]
    field_simp
    linear_combination heq_red
  have hm_eq : m₀ * (2 * y₀ + x₀) = 3 * x₀ ^ 2 + 2 * a₂₀ * x₀ + a₄₀ - y₀ :=
    Subtype.ext (div_mul_cancel₀ _ hden_ne)
  have hm_red_mul : red m₀ * red x₀ = red x₀ ^ 2 - red y₀ := by
    simpa only [map_add, map_sub, map_pow, map_mul, h2red, h3red, ha₄red, one_mul,
      zero_mul, zero_add, add_zero] using congrArg red hm_eq
  have hm_red : red m₀ = red x₀ - t := by
    apply mul_right_cancel₀ hxred_ne
    linear_combination hm_red_mul + ht_mul
  have hX_red : red X₀ = red x₀ ^ 2 := by
    dsimp only [X₀]
    rw [map_sub, map_sub, map_sub, map_add, map_pow, hm_red]
    linear_combination ht_eq - (red x₀ * t + t) * h2res
  have hY_red : red Y₀ = red y₀ ^ 2 + red a₂₀ * red x₀ ^ 2 := by
    dsimp only [Y₀]
    rw [map_sub, map_neg, map_add, map_mul, map_sub, hX_red, hm_red]
    linear_combination (red x₀ - 1) * ht_mul + heq_red - (red y₀ + red y₀ ^ 2) * h2res
  have hX : v X = 1 := by
    refine le_antisymm X₀.property (le_of_not_gt fun h => ?_)
    have hz := (red_eq_zero X₀).mpr h
    rw [hX_red] at hz
    exact pow_ne_zero 2 hxred_ne hz
  refine ⟨hX, Y₀.property, ?_, ?_⟩
  · exact (red_eq_zero (X₀ - x₀ ^ 2)).mp (by rw [map_sub, map_pow, hX_red, sub_self])
  · exact (red_eq_zero (Y₀ - (y₀ ^ 2 + a₂₀ * x₀ ^ 2))).mp (by
      rw [map_sub, map_add, map_pow, map_mul, map_pow, hY_red, sub_self])

private lemma valuation_mul_le_right (v : Valuation K Γ₀) {a x : K} (ha : v a ≤ 1) :
    v (a * x) ≤ v x := by
  rw [map_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (zero_le : 0 ≤ v x)

private lemma nodal_valuation_y_square_of_x_smaller (v : Valuation K Γ₀)
    {x y a₂ a₄ a₆ : K} (hx : v x ≤ 1) (hxy : v x < v y) (ha₂ : v a₂ ≤ 1)
    (ha₄ : v a₄ ^ 2 < v a₆) (heq : y ^ 2 + x * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) :
    v y ^ 2 = v a₆ := by
  have hx₂ : v x ^ 2 < v y ^ 2 := (sq_lt_sq₀ zero_le zero_le).mpr hxy
  have hcube : v (x ^ 3) ≤ v x ^ 2 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, map_mul, map_pow]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (zero_le : 0 ≤ v x ^ 2)
  have hquad : v (a₂ * x ^ 2) ≤ v x ^ 2 := by
    rw [← map_pow]
    exact valuation_mul_le_right v ha₂
  have hleft : v (y ^ 2 + x * y) = v y ^ 2 := by
    rw [v.map_add_eq_of_lt_left, map_pow]
    rw [map_mul, map_pow, pow_two]
    exact mul_lt_mul_of_pos_right hxy (zero_le.trans_lt hxy)
  have hterms {d : Γ₀} (hY : v y ^ 2 ≤ d) (hA : v a₄ ^ 2 < d) :
      v (x ^ 3 + a₂ * x ^ 2 + a₄ * x) < d := by
    have hX := hx₂.trans_le hY
    have hprod : v (a₄ * x) < d := by
      rw [map_mul]
      have hmax : max (v a₄) (v x) ^ 2 < d := by
        rcases le_total (v a₄) (v x) with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      calc
        v a₄ * v x ≤ max (v a₄) (v x) * max (v a₄) (v x) :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) zero_le zero_le
        _ < d := by simpa only [pow_two] using hmax
    exact v.map_add_lt (v.map_add_lt (hcube.trans_lt hX) (hquad.trans_lt hX)) hprod
  have heq_val : v y ^ 2 = v (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) := by
    rw [← heq, hleft]
  refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
  · exact (v.map_add_lt (hterms le_rfl (ha₄.trans h)) h).ne heq_val.symm
  · rw [v.map_add_eq_of_lt_right (hterms h.le ha₄)] at heq_val
    exact h.ne heq_val

/-- On the nodal model with `v a₄ ^ 2 < v a₆ < 1`, every odd-torsion affine point
has nonzero x-coordinate and integral ratio `y / x`. -/
theorem nodal_odd_torsion_integral_ratio [DecidableEq K] (v : Valuation K Γ₀)
    (h2 : v (2 : K) < 1) {n : ℕ} (hn : Odd n) {a₂ a₄ a₆ : K}
    (ha₂ : v a₂ ≤ 1) (ha₄ : v a₄ ^ 2 < v a₆) (ha₆ : v a₆ < 1) {x y : K}
    (h : (⟨1, a₂, 0, a₄, a₆⟩ : WeierstrassCurve K).toAffine.Nonsingular x y)
    (hP : n • (Point.some x y h) = 0) : x ≠ 0 ∧ v (y / x) ≤ 1 := by
  let W : Affine K := ⟨1, a₂, 0, a₄, a₆⟩
  let P : W.Point := .some x y h
  have ha₄_le : v a₄ ≤ 1 := (sq_le_one_iff₀ zero_le).mp (ha₄.le.trans ha₆.le)
  have hx : v x ≤ 1 := valuation_x_le_one_of_odd_torsion (W := W) v hn h2
    (by simp [W]) ha₂ (by simp [W]) ha₄_le ha₆.le h hP
  have heq : y ^ 2 + x * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆ := by
    simpa [W] using (W.equation_iff x y).mp h.1
  have hyx : v y ≤ v x := by
    refine le_of_not_gt fun hxy => ?_
    have hD : P + P ≠ 0 := by
      intro hD
      have hTwo : 2 • P = 0 := by simpa only [two_nsmul] using hD
      obtain ⟨k, hk⟩ := hn
      have he : n • P = P := by
        rw [hk, add_nsmul, mul_nsmul, hTwo, nsmul_zero, one_nsmul, zero_add]
      exact Point.some_ne_zero h (he.symm.trans hP)
    have hy_ne : y ≠ W.negY x y := fun he => hD (Point.add_self_of_Y_eq he)
    have hden_eq : y - W.negY x y = 2 * y + x := by
      simp only [W, negY, one_mul, sub_zero]
      ring
    have hden_ne : 2 * y + x ≠ 0 := hden_eq ▸ sub_ne_zero.mpr hy_ne
    have hden_lt : v (2 * y + x) < v y := by
      refine v.map_add_lt ?_ hxy
      rw [map_mul]
      simpa only [one_mul] using mul_lt_mul_of_pos_right h2 (zero_le.trans_lt hxy)
    have hy_sq := nodal_valuation_y_square_of_x_smaller v hx hxy ha₂ ha₄ heq
    have ha₄_lt : v a₄ < v y := (sq_lt_sq₀ zero_le zero_le).mp (hy_sq.symm ▸ ha₄)
    have h3 : v (3 : K) = 1 := by rw [show (3 : K) = 1 + 2 by norm_num, v.map_one_add_of_lt h2]
    have h3x_lt : v (3 * x ^ 2) < v y := by
      rw [map_mul, h3, one_mul, map_pow]
      have hx_sq_le : v x ^ 2 ≤ v x := by
        simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hx (zero_le : 0 ≤ v x)
      exact hx_sq_le.trans_lt hxy
    have h2a₂ : v (2 * a₂) ≤ 1 := (valuation_mul_le_right v h2.le).trans ha₂
    have h2a₂x_lt : v (2 * a₂ * x) < v y := (valuation_mul_le_right v h2a₂).trans_lt hxy
    have hrest : v (3 * x ^ 2 + 2 * a₂ * x + a₄) < v y :=
      v.map_add_lt (v.map_add_lt h3x_lt h2a₂x_lt) ha₄_lt
    let m := (3 * x ^ 2 + 2 * a₂ * x + a₄ - y) / (2 * y + x)
    have hm : 1 < v m := by
      dsimp only [m]
      rw [v.map_div, v.map_sub_eq_of_lt_right hrest]
      exact (lt_div_iff₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr hden_ne))).mpr
        (by simpa only [one_mul] using hden_lt)
    have hm₂ : v m < v (m ^ 2) := by
      rw [map_pow, pow_two]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hm (zero_lt_one.trans hm)
    have hX : v (W.addX x x m) = v (m ^ 2) := by
      have he : W.addX x x m = m ^ 2 + (m - a₂ - x - x) := by
        simp only [W, addX, one_mul]
        ring
      have hdom := hm.trans hm₂
      have hlt : v (m - a₂ - x - x) < v (m ^ 2) :=
        v.map_sub_lt (v.map_sub_lt (v.map_sub_lt hm₂ (ha₂.trans_lt hdom)) (hx.trans_lt hdom))
          (hx.trans_lt hdom)
      rw [he, v.map_add_eq_of_lt_left hlt]
    have hslope : W.slope x x y y = m := by
      rw [slope_of_Y_ne rfl hy_ne, hden_eq]
      simp only [W, m, one_mul]
    have hPP : n • (Point.some x y h + Point.some x y h) = 0 := by rw [nsmul_add, hP, zero_add]
    rw [Point.add_self_of_Y_ne hy_ne] at hPP
    have hle := valuation_x_le_one_of_odd_torsion (W := W) v hn h2
      (by simp [W]) ha₂ (by simp [W]) ha₄_le ha₆.le _ hPP
    change v (W.addX x x (W.slope x x y y)) ≤ 1 at hle
    rw [hslope, hX] at hle
    exact (hm.trans hm₂).not_ge hle
  have hx_ne : x ≠ 0 := by
    intro he
    have hvy : v y = 0 := le_antisymm (by simpa only [he, map_zero] using hyx) zero_le
    have hy_zero : y = 0 := (map_eq_zero v).mp hvy
    have ha₆_zero : a₆ = 0 := by simpa [he, hy_zero] using heq.symm
    rw [ha₆_zero, map_zero] at ha₄
    exact (not_lt_of_ge zero_le) ha₄
  exact ⟨hx_ne, by
    rw [v.map_div]
    exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr hx_ne))).mpr hyx⟩

/-- A residue-trivial automorphism fixing x cannot send the y-coordinate of an odd-torsion
affine point on this nodal model to the y-coordinate of its negative. -/
theorem nodal_odd_torsion_not_fixed_neg [DecidableEq K] (v : Valuation K Γ₀)
    (h2 : v (2 : K) < 1) {n : ℕ} (hn : Odd n) {a₂ a₄ a₆ : K}
    (ha₂ : v a₂ ≤ 1) (ha₄ : v a₄ ^ 2 < v a₆) (ha₆ : v a₆ < 1) {x y : K}
    (h : (⟨1, a₂, 0, a₄, a₆⟩ : WeierstrassCurve K).toAffine.Nonsingular x y)
    (hP : n • (Point.some x y h) = 0) (g : K ≃+* K)
    (hres : ∀ z : K, v z ≤ 1 → v (z - g z) < 1) (hgx : g x = x) (hgy : g y = -y - x) : False := by
  obtain ⟨hx_ne, hz⟩ := nodal_odd_torsion_integral_ratio v h2 hn ha₂ ha₄ ha₆ h hP
  have he : y / x - g (y / x) = 2 * (y / x) + 1 := by
    rw [map_div₀, hgy, hgx]
    field_simp
    ring
  have hv : v (y / x - g (y / x)) = 1 := by
    rw [he]
    exact nodal_tangent_denominator_valuation v h2 v.map_one hz
  exact (hres (y / x) hz).ne hv

end Conjectures.Goldbach.FnsTwistsAtTwoAux
