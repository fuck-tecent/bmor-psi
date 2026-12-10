import Mathlib

open Filter
open scoped Topology

namespace KCSevenMoment

private theorem tends_zero_neg {p : ℝ} (hp : p < 0) :
    Tendsto (fun L : ℝ => L ^ p) atTop (𝓝 0) := by
  simpa only [neg_neg] using (tendsto_rpow_neg_atTop (by linarith : 0 < -p))

private theorem three_powers_small {a b c K : ℝ} (ha : a < 0) (hb : b < 0) (hc : c < 0) :
    ∀ᶠ L : ℝ in atTop, K * (L ^ a + L ^ b + L ^ c) ≤ 1 := by
  have h := (tendsto_const_nhds (x := K)).mul (((tends_zero_neg ha).add (tends_zero_neg hb)).add
    (tends_zero_neg hc))
  have h' : Tendsto (fun L : ℝ => K * (L ^ a + L ^ b + L ^ c)) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using h
  exact (tendsto_order.mp h').2 1 zero_lt_one |>.mono fun _ hl => hl.le

private theorem scaled_rpow_le {L Y B p : ℝ} (hL : 0 < L)
    (hY : L ^ B / 4 ≤ Y) (hp : p ≤ 0) :
    Y ^ p ≤ (4 : ℝ) ^ (-p) * L ^ (B * p) := by
  have hX : 0 < L ^ B / 4 := div_pos (Real.rpow_pos_of_pos hL _) (by norm_num)
  calc
    _ ≤ (L ^ B / 4) ^ p := Real.rpow_le_rpow_of_nonpos hX hY hp
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hL.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
      simp [div_eq_mul_inv, mul_comm]

/-- The arithmetic budget of Proposition C.1 tends to zero for the mark exponent of C.7. -/
theorem eventually_overlap_budget {k : ℕ} (hk : 1 ≤ k) {ι ρ B : ℝ}
    (hι : ι < 1) (hρ : ρ < 1) (hB : 400 * (k : ℝ) ≤ B) :
    ∀ᶠ L : ℝ in atTop, ∀ Y M J d : ℝ,
      L ^ B / 4 ≤ Y → 0 ≤ M → M ≤ 2 * k * L ^ ρ → 1 ≤ J → J ≤ 2 * L ^ ι →
      0 ≤ d → d ≤ L ^ (-B) →
      M ^ k * (Y ^ (-(1 : ℝ) / 5) + J ^ k * Y ^ (-(1 : ℝ) / 200) + (2 : ℝ) ^ k * (J * d)) ≤ 1 := by
  let K := (2 * (k : ℝ)) ^ k * (2 : ℝ) ^ (k + 2)
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have ha : ρ * k - B / 5 < 0 := by nlinarith [mul_nonneg hk0 (sub_nonneg.mpr hρ.le)]
  have hb : ρ * k + ι * k - B / 200 < 0 := by
    have h := mul_lt_mul_of_pos_right (show ι + ρ < 2 by linarith) (zero_lt_one.trans_le hk1)
    nlinarith only [h, hB]
  have hc : ρ * k + ι - B < 0 := by nlinarith [mul_nonneg hk0 (sub_nonneg.mpr hρ.le)]
  filter_upwards [eventually_ge_atTop (1 : ℝ), three_powers_small (K := K) ha hb hc] with L hL hsum
  intro Y M J d hY hM0 hM hJ0 hJ hd0 hd
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hY0 : 0 < Y := (div_pos (Real.rpow_pos_of_pos hL0 _) (by norm_num)).trans_le hY
  have hY5 := scaled_rpow_le (B := B) (p := -(1 : ℝ) / 5) hL0 hY (by norm_num)
  have hY200 := scaled_rpow_le (B := B) (p := -(1 : ℝ) / 200) hL0 hY (by norm_num)
  have h45 : (4 : ℝ) ^ (- (-(1 : ℝ) / 5)) ≤ 2 := by
    calc
      _ ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by rw [← Real.sqrt_eq_rpow]; norm_num
  have h4200 : (4 : ℝ) ^ (- (-(1 : ℝ) / 200)) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (by norm_num)).trans h45
  have hM' : M ^ k ≤ (2 * (k : ℝ)) ^ k * L ^ (ρ * k) := by
    simpa [mul_pow, Real.rpow_mul_natCast hL0.le] using pow_le_pow_left₀ hM0 hM k
  have hJ' : J ^ k ≤ (2 : ℝ) ^ k * L ^ (ι * k) := by
    simpa [mul_pow, Real.rpow_mul_natCast hL0.le] using
      pow_le_pow_left₀ (zero_le_one.trans hJ0) hJ k
  have hY5' : Y ^ (-(1 : ℝ) / 5) ≤ 2 * L ^ (-B / 5) := by
    have hh := hY5.trans (mul_le_mul_of_nonneg_right h45 (Real.rpow_nonneg hL0.le _))
    simpa only [show B * (-(1 : ℝ) / 5) = -B / 5 by ring] using hh
  have hY200' : Y ^ (-(1 : ℝ) / 200) ≤ 2 * L ^ (-B / 200) := by
    have hh := hY200.trans (mul_le_mul_of_nonneg_right h4200 (Real.rpow_nonneg hL0.le _))
    simpa only [show B * (-(1 : ℝ) / 200) = -B / 200 by ring] using hh
  have hK1 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k + 2 by omega))
  have hK2 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : M ^ k * Y ^ (-(1 : ℝ) / 5) ≤ K * L ^ (ρ * k - B / 5) := by
    calc
      _ ≤ ((2 * (k : ℝ)) ^ k * L ^ (ρ * k)) * (2 * L ^ (-B / 5)) := by gcongr
      _ = ((2 * (k : ℝ)) ^ k * 2) * L ^ (ρ * k - B / 5) := by
        rw [sub_eq_add_neg, neg_div, Real.rpow_add hL0]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL0.le _)
        dsimp [K]
        exact mul_le_mul_of_nonneg_left hK1 (by positivity)
  have h2 : M ^ k * (J ^ k * Y ^ (-(1 : ℝ) / 200)) ≤ K * L ^ (ρ * k + ι * k - B / 200) := by
    calc
      _ ≤ ((2 * (k : ℝ)) ^ k * L ^ (ρ * k)) *
          ((2 ^ k * L ^ (ι * k)) * (2 * L ^ (-B / 200))) := by gcongr
      _ = ((2 * (k : ℝ)) ^ k * (2 : ℝ) ^ (k + 1)) * L ^ (ρ * k + ι * k - B / 200) := by
        rw [pow_succ, sub_eq_add_neg, neg_div, Real.rpow_add hL0, Real.rpow_add hL0]; ring
      _ ≤ _ := by
        dsimp [K]
        gcongr
  have h3 : M ^ k * (2 ^ k * (J * d)) ≤ K * L ^ (ρ * k + ι - B) := by
    calc
      _ ≤ ((2 * (k : ℝ)) ^ k * L ^ (ρ * k)) *
          ((2 : ℝ) ^ k * ((2 * L ^ ι) * L ^ (-B))) := by gcongr
      _ = ((2 * (k : ℝ)) ^ k * (2 : ℝ) ^ (k + 1)) * L ^ (ρ * k + ι - B) := by
        rw [pow_succ, sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_add hL0]; ring
      _ ≤ _ := by
        dsimp [K]
        gcongr
  rw [mul_add, mul_add]
  rw [mul_add, mul_add] at hsum
  linarith only [h1, h2, h3, hsum]

end KCSevenMoment
