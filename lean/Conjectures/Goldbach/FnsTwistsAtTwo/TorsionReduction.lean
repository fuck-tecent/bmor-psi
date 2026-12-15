import Mathlib

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

theorem intCast_valuation_le_one (v : Valuation K Γ₀) (m : ℤ) : v (m : K) ≤ 1 := by
  have h (n : ℕ) : v (n : K) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact v.map_add_le ih v.map_one.le
  cases m with
  | ofNat n =>
    change v ((n : ℤ) : K) ≤ 1
    simpa only [Int.cast_natCast] using h n
  | negSucc n =>
    simpa only [Int.cast_negSucc, v.map_neg, Nat.cast_succ] using h (n + 1)


private theorem pow_lt_succ {u : Γ₀} (hu : 1 < u) (n : ℕ) : u ^ n < u ^ (n + 1) := by
  calc
    u ^ n = u ^ n * 1 := (mul_one _).symm
    _ < u ^ n * u := mul_lt_mul_of_pos_left hu (pow_pos (zero_lt_one.trans hu) n)
    _ = u ^ (n + 1) := (pow_succ _ _).symm

private theorem mul_val_le (v : Valuation K Γ₀) {a x : K} (ha : v a ≤ 1) :
    v (a * x) ≤ v x := by
  rw [map_mul]
  calc
    v a * v x ≤ 1 * v x := by gcongr
    _ = v x := one_mul _

private def pointXVal (v : Valuation K Γ₀) {W : Affine K} : W.Point → Γ₀
  | .zero => 0
  | .some x _ _ => v x

variable (v : Valuation K Γ₀) {W : Affine K}

theorem integral_y_of_integral_x {x y : K} (h : W.Equation x y) (hx : v x ≤ 1)
    (ha₁ : v W.a₁ ≤ 1) (ha₂ : v W.a₂ ≤ 1) (ha₃ : v W.a₃ ≤ 1)
    (ha₄ : v W.a₄ ≤ 1) (ha₆ : v W.a₆ ≤ 1) : v y ≤ 1 := by
  by_contra! hy
  have hy₂ : v y < v y ^ 2 := by simpa only [pow_one] using pow_lt_succ hy 1
  have hxy : v (W.a₁ * x * y) ≤ v y := by
    apply mul_val_le v
    exact (mul_val_le v ha₁).trans hx
  have hleft : v (y ^ 2 + W.a₁ * x * y + W.a₃ * y) = v y ^ 2 := by
    rw [v.map_add_eq_of_lt_left, v.map_add_eq_of_lt_left, map_pow]
    · simpa only [map_pow] using hxy.trans_lt hy₂
    · rw [v.map_add_eq_of_lt_left, map_pow]
      · exact (mul_val_le v ha₃).trans_lt hy₂
      · simpa only [map_pow] using hxy.trans_lt hy₂
  have hright : v (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) ≤ 1 := by
    have hx₂ : v (x ^ 2) ≤ 1 := by simpa only [map_pow, one_pow] using
      (show v x ^ 2 ≤ (1 : Γ₀) ^ 2 by gcongr)
    have hx₃ : v (x ^ 3) ≤ 1 := by simpa only [map_pow, one_pow] using
      (show v x ^ 3 ≤ (1 : Γ₀) ^ 3 by gcongr)
    exact v.map_add_le (v.map_add_le (v.map_add_le hx₃ ((mul_val_le v ha₂).trans hx₂))
      ((mul_val_le v ha₄).trans hx)) ha₆
  rw [← (W.equation_iff x y).mp h, hleft] at hright
  exact (hy.trans hy₂).not_ge hright

private theorem val_y_sq_of_one_lt_val_x {x y : K} (h : W.Equation x y) (hx : 1 < v x)
    (ha₁ : v W.a₁ ≤ 1) (ha₂ : v W.a₂ ≤ 1) (ha₃ : v W.a₃ ≤ 1)
    (ha₄ : v W.a₄ ≤ 1) (ha₆ : v W.a₆ ≤ 1) : v y ^ 2 = v x ^ 3 := by
  have hx₂ : v x < v x ^ 2 := by simpa only [pow_one] using pow_lt_succ hx 1
  have hx₃ : v x ^ 2 < v x ^ 3 := pow_lt_succ hx 2
  have hright : v (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = v x ^ 3 := by
    rw [show x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ =
      x ^ 3 + (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) by ring]
    have h₁ : v (W.a₂ * x ^ 2) < v x ^ 3 :=
      (mul_val_le v ha₂).trans_lt (by simpa only [map_pow] using hx₃)
    have h₂ : v (W.a₄ * x) < v x ^ 3 := (mul_val_le v ha₄).trans_lt (hx₂.trans hx₃)
    have h₃ : v W.a₆ < v x ^ 3 := ha₆.trans_lt (hx.trans (hx₂.trans hx₃))
    have hs : v (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) < v (x ^ 3) := by
      rw [map_pow]
      exact v.map_add_lt (v.map_add_lt h₁ h₂) h₃
    rw [v.map_add_eq_of_lt_left hs, map_pow]
  have hy : v x < v y := by
    by_contra! hy
    have h₁ : v (y ^ 2) ≤ v x ^ 2 := by
      rw [map_pow]
      gcongr
    have h₂ : v (W.a₁ * x * y) ≤ v x ^ 2 := by
      rw [map_mul, pow_two]
      gcongr
      exact mul_val_le v ha₁
    have h₃ : v (W.a₃ * y) ≤ v x ^ 2 := (mul_val_le v ha₃).trans (hy.trans hx₂.le)
    have hleft := v.map_add_le (v.map_add_le h₁ h₂) h₃
    rw [(W.equation_iff x y).mp h, hright] at hleft
    exact hx₃.not_ge hleft
  have hy₂ : v y < v y ^ 2 := by simpa only [pow_one] using pow_lt_succ (hx.trans hy) 1
  have hxy : v (W.a₁ * x * y) < v (y ^ 2) := by
    rw [map_mul, map_pow, pow_two]
    exact mul_lt_mul_of_pos_right ((mul_val_le v ha₁).trans_lt hy) (zero_lt_one.trans (hx.trans hy))
  have hleft : v (y ^ 2 + W.a₁ * x * y + W.a₃ * y) = v y ^ 2 := by
    rw [show y ^ 2 + W.a₁ * x * y + W.a₃ * y = y ^ 2 + (W.a₁ * x * y + W.a₃ * y) by ring]
    have h₃ : v (W.a₃ * y) < v (y ^ 2) := by
      rw [map_pow]
      exact (mul_val_le v ha₃).trans_lt hy₂
    rw [v.map_add_eq_of_lt_left (v.map_add_lt hxy h₃), map_pow]
  rw [(W.equation_iff x y).mp h, hright] at hleft
  exact hleft.symm

private theorem val_addX_of_dominant_slope {x z m : K} (hm : 1 < v m)
    (ha₁ : v W.a₁ ≤ 1) (ha₂ : v W.a₂ ≤ 1)
    (hx : v x < v m ^ 2) (hz : v z < v m ^ 2) :
    v (W.addX x z m) = v m ^ 2 := by
  have hm₂ : v m < v m ^ 2 := by simpa only [pow_one] using pow_lt_succ hm 1
  have hdom : v (W.a₁ * m - W.a₂ - x - z) < v (m ^ 2) := by
    rw [map_pow]
    exact v.map_sub_lt (v.map_sub_lt (v.map_sub_lt ((mul_val_le v ha₁).trans_lt hm₂)
      (ha₂.trans_lt (hm.trans hm₂))) hx) hz
  rw [show W.addX x z m = m ^ 2 + (W.a₁ * m - W.a₂ - x - z) by simp only [addX]; ring,
    v.map_add_eq_of_lt_left hdom, map_pow]

/-- Doubling strictly increases the valuation of a nonintegral affine x-coordinate,
provided the double is an affine point. -/
private theorem val_double_gt [DecidableEq K] {P : W.Point}
    (h2 : v (2 : K) < 1) (ha₁ : v W.a₁ ≤ 1) (ha₂ : v W.a₂ ≤ 1)
    (ha₃ : v W.a₃ ≤ 1) (ha₄ : v W.a₄ ≤ 1) (ha₆ : v W.a₆ ≤ 1)
    (hP : 1 < pointXVal v P) (hD : P + P ≠ 0) :
    pointXVal v P < pointXVal v (P + P) := by
  cases P with
  | zero => exact False.elim (not_lt_of_ge zero_le_one hP)
  | some x y h =>
    change 1 < v x at hP
    have hx₂ : v x < v x ^ 2 := by simpa only [pow_one] using pow_lt_succ hP 1
    have hx₃ : v x ^ 2 < v x ^ 3 := pow_lt_succ hP 2
    have hx₄ : v x ^ 3 < v x ^ 4 := pow_lt_succ hP 3
    have hysq := val_y_sq_of_one_lt_val_x v h.1 hP ha₁ ha₂ ha₃ ha₄ ha₆
    have hy₁ : v x < v y := (sq_lt_sq₀ zero_le zero_le).mp (by rwa [hysq])
    have hy₂ : v y < v x ^ 2 := (sq_lt_sq₀ zero_le zero_le).mp (by
      rw [hysq, ← pow_mul]
      exact hx₄)
    have hne : y ≠ W.negY x y := fun e => hD (Point.add_self_of_Y_eq e)
    let m := W.slope x x y y
    have h3 : v (3 : K) = 1 := by
      rw [show (3 : K) = 1 + 2 by ring, v.map_one_add_of_lt h2]
    have hnum : v (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) = v x ^ 2 := by
      rw [show 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y =
        3 * x ^ 2 + (2 * W.a₂ * x + W.a₄ - W.a₁ * y) by ring]
      have hmain : v (3 * x ^ 2) = v x ^ 2 := by rw [map_mul, h3, one_mul, map_pow]
      have ha : v (2 * W.a₂) ≤ 1 := by
        rw [map_mul]
        calc
          v (2 : K) * v W.a₂ ≤ 1 * 1 := by gcongr
          _ = 1 := one_mul _
      have hrest : v (2 * W.a₂ * x + W.a₄ - W.a₁ * y) < v x ^ 2 :=
        v.map_sub_lt (v.map_add_lt ((mul_val_le v ha).trans_lt hx₂) (ha₄.trans_lt (hP.trans hx₂)))
          ((mul_val_le v ha₁).trans_lt hy₂)
      rw [v.map_add_eq_of_lt_left (hmain.symm ▸ hrest), hmain]
    have hden : v (y - W.negY x y) < v y := by
      rw [show y - W.negY x y = 2 * y + W.a₁ * x + W.a₃ by simp only [negY]; ring]
      have ht : v (2 * y) < v y := by
        rw [map_mul]
        simpa only [one_mul] using (mul_lt_mul_of_pos_right h2 (zero_lt_one.trans (hP.trans hy₁)))
      exact v.map_add_lt (v.map_add_lt ht ((mul_val_le v ha₁).trans_lt hy₁))
        (ha₃.trans_lt (hP.trans hy₁))
    have hm : v x ^ 2 / v y < v m := by
      dsimp only [m]
      rw [slope_of_Y_ne rfl hne, v.map_div, hnum]
      exact div_lt_div_of_pos_left (pow_pos (zero_lt_one.trans hP) _)
        (zero_lt_iff.mpr ((map_ne_zero v).mpr (sub_ne_zero.mpr hne))) hden
    have hm₂ : v x < v m ^ 2 := by
      have hh := pow_lt_pow_left₀ hm zero_le (by decide : 2 ≠ 0)
      rw [div_pow, ← pow_mul, hysq] at hh
      have hcancel : v x ^ (2 * 2) / v x ^ 3 = v x := by
        change v x ^ (3 + 1) / v x ^ 3 = v x
        rw [pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (zero_lt_one.trans hP).ne')]
      rwa [hcancel] at hh
    have hm₁ : 1 < v m := (sq_lt_sq₀ zero_le zero_le).mp (by simpa using hP.trans hm₂)
    rw [Point.add_self_of_Y_ne hne]
    change v x < v (W.addX x x m)
    rwa [val_addX_of_dominant_slope v hm₁ ha₁ ha₂ hm₂ hm₂]

/-- An affine point killed by an odd integer has integral coordinates. -/
theorem valuation_x_le_one_of_odd_torsion [DecidableEq K] {n : ℕ} (hn : Odd n)
    (h2 : v (2 : K) < 1) (ha₁ : v W.a₁ ≤ 1) (ha₂ : v W.a₂ ≤ 1)
    (ha₃ : v W.a₃ ≤ 1) (ha₄ : v W.a₄ ≤ 1) (ha₆ : v W.a₆ ≤ 1)
    {x y : K} (h : W.Nonsingular x y) (hP : n • (Point.some x y h) = 0) : v x ≤ 1 := by
  by_contra! hx
  let P : W.Point := .some x y h
  change n • P = 0 at hP
  have hmod (i : ℕ) : (i % n) • P = i • P := by
    conv_rhs => rw [← Nat.mod_add_div i n]
    rw [add_nsmul, mul_nsmul, hP, nsmul_zero, add_zero]
  let f : ℕ → Γ₀ := fun i => pointXVal v (i • P)
  have hn₀ : 0 < n := by obtain ⟨k, hk⟩ := hn; omega
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range n) f
    ⟨0, Finset.mem_range.mpr hn₀⟩
  have hi₁ : 1 < f i := by
    have hle := hmax (1 % n) (Finset.mem_range.mpr (Nat.mod_lt _ hn₀))
    rw [show f (1 % n) = v x by simp only [f, hmod, one_nsmul, P, pointXVal]] at hle
    exact hx.trans_le hle
  let Q := i • P
  have hQ : n • Q = 0 := by
    dsimp only [Q]
    rw [← mul_nsmul, mul_comm, mul_nsmul, hP, nsmul_zero]
  have hD : Q + Q ≠ 0 := by
    intro he
    have hTwo : 2 • Q = 0 := by rwa [two_nsmul]
    obtain ⟨k, hk⟩ := hn
    have he' : n • Q = Q := by rw [hk, add_nsmul, mul_nsmul, hTwo, nsmul_zero,
      one_nsmul, zero_add]
    have hQ₀ : Q = 0 := he'.symm.trans hQ
    change 1 < pointXVal v Q at hi₁
    simp [hQ₀, Point.zero_def, pointXVal] at hi₁
  have hgt := val_double_gt v h2 ha₁ ha₂ ha₃ ha₄ ha₆ hi₁ hD
  have hle := hmax ((i + i) % n) (Finset.mem_range.mpr (Nat.mod_lt _ hn₀))
  change pointXVal v (((i + i) % n) • P) ≤ f i at hle
  rw [hmod, add_nsmul] at hle
  exact hgt.not_ge hle


/-- Congruent odd torsion points agree when the reduced derivative in y is nonzero. -/
theorem odd_torsion_eq_of_close_of_gradient [DecidableEq K] {n : ℕ} (hn : Odd n)
    (h2 : v (2 : K) < 1) (ha₁ : v W.a₁ ≤ 1) (ha₂ : v W.a₂ ≤ 1)
    (ha₃ : v W.a₃ ≤ 1) (ha₄ : v W.a₄ ≤ 1) (ha₆ : v W.a₆ ≤ 1)
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hP : n • (Point.some x₁ y₁ h₁) = 0) (hQ : n • (Point.some x₂ y₂ h₂) = 0)
    (hxs : v (x₁ - x₂) < 1) (hys : v (y₁ - y₂) < 1)
    (hgradient : v (W.a₁ * x₂ + W.a₃) = 1) :
    Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ := by
  have hx₁ := valuation_x_le_one_of_odd_torsion v hn h2 ha₁ ha₂ ha₃ ha₄ ha₆ h₁ hP
  have hx₂ := valuation_x_le_one_of_odd_torsion v hn h2 ha₁ ha₂ ha₃ ha₄ ha₆ h₂ hQ
  have hy₂ := integral_y_of_integral_x v h₂.1 hx₂ ha₁ ha₂ ha₃ ha₄ ha₆
  have hyneg : v (y₁ - W.negY x₂ y₂) = 1 := by
    rw [show y₁ - W.negY x₂ y₂ = (y₁ - y₂ + 2 * y₂) + (W.a₁ * x₂ + W.a₃) by
      simp only [negY]; ring]
    have ht : v (2 * y₂) < 1 := by
      rw [map_mul]
      exact (show v (2 : K) * v y₂ ≤ v 2 * 1 by gcongr).trans_lt (by simpa only [mul_one] using h2)
    have hs := v.map_add_lt hys ht
    rw [v.map_add_eq_of_lt_right (hgradient.symm ▸ hs), hgradient]
  by_cases hx : x₁ = x₂
  · rcases Y_eq_of_X_eq h₁.1 h₂.1 hx with hy | hy
    · cases hx
      cases hy
      rfl
    · rw [hy, sub_self, map_zero] at hyneg
      exact (zero_ne_one hyneg).elim
  · let m := W.slope x₁ x₂ y₁ (W.negY x₂ y₂)
    have hm : 1 < v m := by
      dsimp only [m]
      rw [slope_of_X_ne hx, v.map_div, hyneg]
      exact (lt_div_iff₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr (sub_ne_zero.mpr hx)))).mpr
        (by simpa only [one_mul] using hxs)
    have hm₂ : 1 < v m ^ 2 := hm.trans (by simpa only [pow_one] using pow_lt_succ hm 1)
    have hsub : n • (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂) = 0 := by
      rw [nsmul_sub, hP, hQ, sub_zero]
    rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx] at hsub
    have hle := valuation_x_le_one_of_odd_torsion v hn h2 ha₁ ha₂ ha₃ ha₄ ha₆ _ hsub
    change v (W.addX x₁ x₂ m) ≤ 1 at hle
    rw [val_addX_of_dominant_slope v hm ha₁ ha₂ (hx₁.trans_lt hm₂) (hx₂.trans_lt hm₂)] at hle
    exact (hm₂.not_ge hle).elim


/-- On a model with a₁ in the maximal ideal and unit a₃, congruent affine points
killed by an odd integer coincide. -/
theorem odd_torsion_eq_of_close [DecidableEq K] {n : ℕ} (hn : Odd n)
    (h2 : v (2 : K) < 1) (ha₁ : v W.a₁ < 1) (ha₂ : v W.a₂ ≤ 1)
    (ha₃ : v W.a₃ = 1) (ha₄ : v W.a₄ ≤ 1) (ha₆ : v W.a₆ ≤ 1)
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hP : n • (Point.some x₁ y₁ h₁) = 0) (hQ : n • (Point.some x₂ y₂ h₂) = 0)
    (hxs : v (x₁ - x₂) < 1) (hys : v (y₁ - y₂) < 1) :
    Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ := by
  apply odd_torsion_eq_of_close_of_gradient v hn h2 ha₁.le ha₂ ha₃.le ha₄ ha₆ h₁ h₂ hP hQ hxs hys
  have hx₂ := valuation_x_le_one_of_odd_torsion v hn h2 ha₁.le ha₂ ha₃.le ha₄ ha₆ h₂ hQ
  have hu : v (W.a₁ * x₂) < 1 := by
    rw [mul_comm]
    exact (mul_val_le v hx₂).trans_lt ha₁
  exact (v.map_add_eq_of_lt_right (ha₃.symm ▸ hu)).trans ha₃

section Inertia


variable {k : Type*} [Field k] [Algebra k K]

private theorem inertia_valuation_sub_lt_one (g : v.valuationSubring.inertiaSubgroup k)
    {x : K} (hx : v x ≤ 1) : v (x - g.val.val x) < 1 := by
  let A := v.valuationSubring
  let X : A := ⟨x, hx⟩
  have hfix : g.val • IsLocalRing.residue A X = IsLocalRing.residue A X := by
    have he := MonoidHom.mem_ker.mp g.property
    change MulSemiringAction.toRingAut (A.decompositionSubgroup k) (IsLocalRing.ResidueField A)
      g.val = 1 at he
    change (MulSemiringAction.toRingAut (A.decompositionSubgroup k) (IsLocalRing.ResidueField A)
      g.val) (IsLocalRing.residue A X) = _
    rw [he]
    rfl
  have hr : IsLocalRing.residue A (X - g.val • X) = 0 := by
    rw [map_sub, IsLocalRing.ResidueField.residue_smul, hfix, sub_self]
  exact v.mem_maximalIdeal_iff.mp ((IsLocalRing.residue_eq_zero_iff _).mp hr)

/-- Inertia fixes odd torsion on the good models with supersingular special fiber used here. -/
theorem inertia_fixes_odd_torsion [DecidableEq K] {n : ℕ} (hn : Odd n)
    (C : WeierstrassCurve k) (g : v.valuationSubring.inertiaSubgroup k)
    (h2 : v (2 : K) < 1)
    (ha₁ : v (C.toAffine.baseChange K).a₁ < 1)
    (ha₂ : v (C.toAffine.baseChange K).a₂ ≤ 1)
    (ha₃ : v (C.toAffine.baseChange K).a₃ = 1)
    (ha₄ : v (C.toAffine.baseChange K).a₄ ≤ 1)
    (ha₆ : v (C.toAffine.baseChange K).a₆ ≤ 1)
    {P : (C.toAffine.baseChange K).Point} (hP : n • P = 0) :
    Point.map (W' := C.toAffine) g.val.val.toAlgHom P = P := by
  let u := Point.map (W' := C.toAffine) g.val.val.toAlgHom
  change u P = P
  have hQ : n • u P = 0 := by rw [← map_nsmul, hP, map_zero]
  cases P with
  | zero => exact map_zero u
  | some x y h =>
    have hx := valuation_x_le_one_of_odd_torsion v hn h2 ha₁.le ha₂ ha₃.le ha₄ ha₆ h hP
    have hy := integral_y_of_integral_x v h.1 hx ha₁.le ha₂ ha₃.le ha₄ ha₆
    dsimp only [u] at hQ ⊢
    rw [Point.map_some] at hQ ⊢
    exact (odd_torsion_eq_of_close v hn h2 ha₁ ha₂ ha₃ ha₄ ha₆ h _ hP hQ
      (inertia_valuation_sub_lt_one v g hx) (inertia_valuation_sub_lt_one v g hy)).symm

end Inertia

end Conjectures.Goldbach.FnsTwistsAtTwoAux


