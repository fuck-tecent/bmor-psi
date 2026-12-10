import Mathlib

private noncomputable def gwE (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private lemma gwE_zero : gwE 0 = 1 := by
  dsimp [gwE]
  simp

private lemma gwE_re (t : ℝ) : (gwE t).re = Real.cos (2 * Real.pi * t) := by
  dsimp [gwE]
  exact Complex.exp_ofReal_mul_I_re (2 * Real.pi * t)

private lemma gwE_add_int (t : ℝ) (n : ℤ) : gwE (t + (n : ℝ)) = gwE t := by
  dsimp [gwE]
  have harg :
      (((2 * Real.pi * (t + (n : ℝ)) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) +
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma gwE_int_shift (j : ℕ) (x : ℝ) (z : ℤ) :
    gwE ((j : ℝ) * x) = gwE ((j : ℝ) * (x - (z : ℝ))) := by
  have h : (j : ℝ) * x =
      (j : ℝ) * (x - (z : ℝ)) + ((((j : ℤ) * z : ℤ) : ℝ)) := by
    push_cast
    ring
  rw [h, gwE_add_int]

private lemma half_le_sqrt_two_div_two : (1 / 2 : ℝ) ≤ Real.sqrt 2 / 2 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

private lemma re_gwE_ge_half {t : ℝ} (ht : |2 * Real.pi * t| ≤ Real.pi / 4) :
    (1 / 2 : ℝ) ≤ (gwE t).re := by
  rw [gwE_re]
  have hpi : Real.pi / 4 ≤ Real.pi := by
    have := Real.pi_pos
    linarith
  have hcos : Real.cos (Real.pi / 4) ≤ Real.cos (2 * Real.pi * t) := by
    rw [← Real.cos_abs (2 * Real.pi * t)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi ht
  rw [Real.cos_pi_div_four] at hcos
  exact half_le_sqrt_two_div_two.trans hcos

private lemma sum_norm_ge_half (H : ℕ) (α : ℝ)
    (h : ∀ j ∈ Finset.range H, (1 / 2 : ℝ) ≤ (gwE ((j : ℝ) * α)).re) :
    (H : ℝ) / 2 ≤ ‖∑ j ∈ Finset.range H, gwE ((j : ℝ) * α)‖ := by
  have hre :
      (∑ j ∈ Finset.range H, (gwE ((j : ℝ) * α)).re) ≤
        ‖∑ j ∈ Finset.range H, gwE ((j : ℝ) * α)‖ := by
    rw [← Complex.re_sum]
    exact Complex.re_le_norm _
  have hsum :
      (∑ _j ∈ Finset.range H, (1 / 2 : ℝ)) ≤
        ∑ j ∈ Finset.range H, (gwE ((j : ℝ) * α)).re :=
    Finset.sum_le_sum h
  have hconst : (∑ _j ∈ Finset.range H, (1 / 2 : ℝ)) = (H : ℝ) / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  linarith

private lemma gw_mul_ge (w : ℝ) (hw : 0 < w) :
    (1 / 16 : ℝ) ≤ ((max 1 ⌊1 / (8 * w)⌋₊ : ℕ) : ℝ) * w := by
  by_cases hfl : ⌊1 / (8 * w)⌋₊ ≤ 1
  · have hH : max 1 ⌊1 / (8 * w)⌋₊ = 1 :=
      le_antisymm (max_le le_rfl hfl) (le_max_left _ _)
    rw [hH]
    simp only [Nat.cast_one, one_mul]
    have ht0 : 0 ≤ 1 / (8 * w) := by positivity
    have hlt : 1 / (8 * w) < (2 : ℝ) := by
      have h2 : ⌊1 / (8 * w)⌋₊ < 2 := Nat.lt_succ_of_le hfl
      exact (Nat.floor_lt ht0).mp h2
    have h8 : 0 < 8 * w := by positivity
    have h1 : (1 : ℝ) < 2 * (8 * w) := (div_lt_iff₀ h8).mp hlt
    have h2 : (1 : ℝ) < 16 * w := by linarith
    linarith
  · have hfl2 : 2 ≤ ⌊1 / (8 * w)⌋₊ :=
      Nat.succ_le_of_lt (Nat.not_le.mp hfl)
    have hH : max 1 ⌊1 / (8 * w)⌋₊ = ⌊1 / (8 * w)⌋₊ :=
      le_antisymm (max_le (le_trans (by decide : (1 : ℕ) ≤ 2) hfl2) le_rfl)
        (le_max_right _ _)
    rw [hH]
    set t : ℝ := 1 / (8 * w)
    set n : ℕ := ⌊t⌋₊
    have ht0 : 0 ≤ t := by positivity
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hfl2
    have hnt : (n : ℝ) ≤ t := Nat.floor_le ht0
    have ht2 : (2 : ℝ) ≤ t := hn2.trans hnt
    have hhalf : t / 2 ≤ t - 1 := by linarith
    have hsub : t - 1 < (n : ℝ) := by
      have := Nat.lt_floor_add_one t
      linarith
    have htn : t / 2 ≤ (n : ℝ) := hhalf.trans hsub.le
    have hmul : (t / 2) * w ≤ (n : ℝ) * w :=
      mul_le_mul_of_nonneg_right htn hw.le
    have heq : (t / 2) * w = 1 / 16 := by
      dsimp [t]
      field_simp
      ring
    linarith

private lemma sum_range_one (f : ℕ → ℂ) :
    ∑ j ∈ Finset.range 1, f j = f 0 := by
  simp

private lemma angle_bound (w x : ℝ) (hw : 0 < w) (z : ℤ)
    (hz : |x - (z : ℝ)| ≤ w) (H j : ℕ) (hH : 1 < H)
    (hHfloor : H = ⌊1 / (8 * w)⌋₊) (hj : j < H) :
    |2 * Real.pi * ((j : ℝ) * (x - (z : ℝ)))| ≤ Real.pi / 4 := by
  have ht0 : 0 ≤ 1 / (8 * w) := by positivity
  have hHle : (H : ℝ) ≤ 1 / (8 * w) := by
    rw [hHfloor]
    exact Nat.floor_le ht0
  have hHw : (H : ℝ) * w ≤ 1 / 8 := by
    have hmul := mul_le_mul_of_nonneg_right hHle hw.le
    have heq : (1 / (8 * w)) * w = 1 / 8 := by
      field_simp
    linarith [hmul, heq]
  have hjle : (j : ℝ) ≤ (H : ℝ) - 1 := by
    have hsucc : j + 1 ≤ H := Nat.succ_le_of_lt hj
    have hcast : (j : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast hsucc
    linarith
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast (Nat.le_of_succ_le (Nat.succ_le_of_lt hH))
  have hHm1 : 0 ≤ (H : ℝ) - 1 := by linarith
  have hprod : (j : ℝ) * |x - (z : ℝ)| ≤ ((H : ℝ) - 1) * w :=
    mul_le_mul hjle hz (abs_nonneg _) hHm1
  have hleH : ((H : ℝ) - 1) * w ≤ (H : ℝ) * w := by
    have : ((H : ℝ) - 1) * w = (H : ℝ) * w - w := by ring
    linarith [hw.le]
  have hsmall : (j : ℝ) * |x - (z : ℝ)| ≤ 1 / 8 :=
    hprod.trans (hleH.trans hHw)
  have hnonneg : 0 ≤ (2 : ℝ) * Real.pi := by positivity
  calc
    |2 * Real.pi * ((j : ℝ) * (x - (z : ℝ)))|
        = |2 * Real.pi| * |(j : ℝ) * (x - (z : ℝ))| := abs_mul _ _
    _ = (2 * Real.pi) * (|(j : ℝ)| * |x - (z : ℝ)|) := by
          rw [abs_of_nonneg hnonneg, abs_mul]
    _ = (2 * Real.pi) * ((j : ℝ) * |x - (z : ℝ)|) := by
          rw [abs_of_nonneg (Nat.cast_nonneg j)]
    _ ≤ (2 * Real.pi) * (1 / 8) :=
          mul_le_mul_of_nonneg_left hsmall hnonneg
    _ = Real.pi / 4 := by ring

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxGeometricWindowLowerBound : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    ∀ (w x : ℝ), 0 < w → w ≤ 1/2 →
      (∃ z : ℤ, |x-(z : ℝ)| ≤ w) →
      let H : ℕ := max 1 ⌊1/(8*w)⌋₊
      0 < H ∧ H ≤ max 1 ⌊1/(8*w)⌋₊ ∧
      1/16 ≤ (H : ℝ)*w ∧
      (H : ℝ)/2 ≤ ‖∑ j ∈ Finset.range H, e ((j : ℝ)*x)‖) := by
  classical
  dsimp only
  intro w x hw hwle hx
  obtain ⟨z, hz⟩ := hx
  refine ⟨?_, le_rfl, gw_mul_ge w hw, ?_⟩
  · exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left (1 : ℕ) _)
  · by_cases hH1 : max 1 ⌊1 / (8 * w)⌋₊ = 1
    · rw [hH1]
      have hsum :
          (∑ j ∈ Finset.range 1, gwE ((j : ℝ) * x)) = gwE 0 := by
        rw [sum_range_one]
        simp
      change ((1 : ℕ) : ℝ) / 2 ≤ ‖∑ j ∈ Finset.range 1, gwE ((j : ℝ) * x)‖
      rw [hsum, gwE_zero]
      have hn : ‖(1 : ℂ)‖ = 1 := norm_one
      rw [hn]
      norm_num
    · have hHgt : 1 < max 1 ⌊1 / (8 * w)⌋₊ := by
        have hge : 1 ≤ max 1 ⌊1 / (8 * w)⌋₊ := le_max_left _ _
        exact lt_of_le_of_ne hge (Ne.symm hH1)
      have hfloor : max 1 ⌊1 / (8 * w)⌋₊ = ⌊1 / (8 * w)⌋₊ := by
        have : 1 ≤ ⌊1 / (8 * w)⌋₊ := by
          by_contra h
          have hle : ⌊1 / (8 * w)⌋₊ ≤ 1 := le_of_lt (Nat.lt_of_not_ge h)
          have : max 1 ⌊1 / (8 * w)⌋₊ = 1 :=
            le_antisymm (max_le le_rfl hle) (le_max_left _ _)
          exact hH1 this
        exact le_antisymm (max_le this le_rfl) (le_max_right _ _)
      have hshift :
          (∑ j ∈ Finset.range (max 1 ⌊1 / (8 * w)⌋₊), gwE ((j : ℝ) * x)) =
            ∑ j ∈ Finset.range (max 1 ⌊1 / (8 * w)⌋₊),
              gwE ((j : ℝ) * (x - (z : ℝ))) := by
        apply Finset.sum_congr rfl
        intro j _hj
        exact gwE_int_shift j x z
      change
        ((max 1 ⌊1 / (8 * w)⌋₊ : ℕ) : ℝ) / 2 ≤
          ‖∑ j ∈ Finset.range (max 1 ⌊1 / (8 * w)⌋₊), gwE ((j : ℝ) * x)‖
      rw [hshift]
      apply sum_norm_ge_half
      intro j hj
      have hjlt : j < max 1 ⌊1 / (8 * w)⌋₊ := Finset.mem_range.mp hj
      have hang :=
        angle_bound w x hw z hz (max 1 ⌊1 / (8 * w)⌋₊) j hHgt hfloor hjlt
      exact re_gwE_ge_half hang
