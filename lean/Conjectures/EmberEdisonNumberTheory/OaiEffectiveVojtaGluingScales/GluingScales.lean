import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Real scale inequalities used in single-target Witt jet gluing.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean
-/

namespace EffectiveVojtaGluingScales

private theorem one_add_quarter_pow_four_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (1 + x / 4) ^ 4 ≤ Real.exp x := by
  have hbase : 1 + x / 4 ≤ Real.exp (x / 4) := by
    simpa only [add_comm] using Real.add_one_le_exp (x / 4)
  calc
    (1 + x / 4) ^ 4 ≤ Real.exp (x / 4) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hbase 4
    _ = Real.exp x := by
      rw [← Real.exp_nat_mul]
      exact congrArg Real.exp (by ring)

private theorem one_add_fifth_pow_five_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (1 + x / 5) ^ 5 ≤ Real.exp x := by
  have hbase : 1 + x / 5 ≤ Real.exp (x / 5) := by
    simpa only [add_comm] using Real.add_one_le_exp (x / 5)
  calc
    (1 + x / 5) ^ 5 ≤ Real.exp (x / 5) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hbase 5
    _ = Real.exp x := by
      rw [← Real.exp_nat_mul]
      exact congrArg Real.exp (by ring)

theorem cube_le_exp_of_ten_pow_ten_le {B : ℝ} (hB : 10 ^ 10 ≤ B) :
    B ^ 3 ≤ Real.exp B := by
  have hB0 : 0 ≤ B := by
    have h10 : (0 : ℝ) ≤ 10 ^ 10 := by positivity
    exact h10.trans hB
  have hB256 : (256 : ℝ) ≤ B := by
    have h10 : (256 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hB
  have hfactor : 1 ≤ B / 256 := by
    rw [le_div_iff₀ (by norm_num)]
    simpa only [one_mul] using hB256
  have hcube : B ^ 3 ≤ B ^ 3 * (B / 256) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hfactor (pow_nonneg hB0 3)
  calc
    B ^ 3 ≤ B ^ 3 * (B / 256) := hcube
    _ = (B / 4) ^ 4 := by ring
    _ ≤ (1 + B / 4) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    _ ≤ Real.exp B := one_add_quarter_pow_four_le_exp hB0

theorem hundred_mul_le_exp_add_of_ten_pow_ten_le
    {A c : ℝ} (hA : 10 ^ 10 ≤ A) (hc : 1 ≤ c) :
    100 * c ≤ Real.exp (A + c) := by
  have hA50 : 50 ≤ A := by
    have h10 : (50 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hA
  have hexpA : 50 ≤ Real.exp A := by
    have hA51 : 50 ≤ A + 1 := by linarith
    exact hA51.trans (Real.add_one_le_exp A)
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hexp1 : 2 ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have htwo : 2 * c ≤ Real.exp c := by
    calc
      2 * c ≤ Real.exp 1 * c := mul_le_mul_of_nonneg_right hexp1 hc0
      _ ≤ Real.exp c := Real.exp_one_mul_le_exp
  calc
    100 * c = 50 * (2 * c) := by ring
    _ ≤ 50 * Real.exp c := mul_le_mul_of_nonneg_left htwo (by norm_num)
    _ = Real.exp c * 50 := by ring
    _ ≤ Real.exp c * Real.exp A :=
      mul_le_mul_of_nonneg_left hexpA (Real.exp_pos c).le
    _ = Real.exp (c + A) := (Real.exp_add c A).symm
    _ = Real.exp (A + c) := by rw [add_comm]

theorem le_div_hundred_of_hundred_mul_le {x y : ℝ} (h : 100 * x ≤ y) :
    x ≤ y / 100 := by
  rw [le_div_iff₀ (by norm_num)]
  linarith

theorem two_mul_fourth_add_square_le_exp_of_ten_pow_ten_le
    {B : ℝ} (hB : 10 ^ 10 ≤ B) :
    2 * (B ^ 4 + B ^ 2) ≤ Real.exp B := by
  have hB0 : 0 ≤ B := by
    have h10 : (0 : ℝ) ≤ 10 ^ 10 := by positivity
    exact h10.trans hB
  have hB1 : 1 ≤ B := by
    have h10 : (1 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hB
  have hB12500 : (12500 : ℝ) ≤ B := by
    have h10 : (12500 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hB
  have hB2one : 1 ≤ B ^ 2 := by
    calc
      (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) hB1 2
  have hsquare : B ^ 2 ≤ B ^ 4 := by
    calc
      B ^ 2 = 1 * B ^ 2 := by ring
      _ ≤ B ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_right hB2one (pow_nonneg hB0 2)
      _ = B ^ 4 := by ring
  have hsum : 2 * (B ^ 4 + B ^ 2) ≤ 4 * B ^ 4 := by linarith
  have hfactor : 4 ≤ B / 3125 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith [hB12500]
  have hmain : 4 * B ^ 4 ≤ (B / 5) ^ 5 := by
    have hscaled := mul_le_mul_of_nonneg_left hfactor (pow_nonneg hB0 4)
    calc
      4 * B ^ 4 = B ^ 4 * 4 := by ring
      _ ≤ B ^ 4 * (B / 3125) := hscaled
      _ = (B / 5) ^ 5 := by ring
  calc
    2 * (B ^ 4 + B ^ 2) ≤ 4 * B ^ 4 := hsum
    _ ≤ (B / 5) ^ 5 := hmain
    _ ≤ (1 + B / 5) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    _ ≤ Real.exp B := one_add_fifth_pow_five_le_exp hB0

theorem square_le_half_cube_of_ten_pow_ten_le {B : ℝ} (hB : 10 ^ 10 ≤ B) :
    B ^ 2 ≤ B ^ 3 / 2 := by
  have hB2 : 2 ≤ B := by
    have h10 : (2 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hB
  rw [le_div_iff₀ (by norm_num)]
  calc
    B ^ 2 * 2 = 2 * B ^ 2 := by ring
    _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_right hB2 (sq_nonneg B)
    _ = B ^ 3 := by ring

theorem mul_natCast_le_half_cube_of_ten_pow_ten_le
    {B : ℝ} {s : ℕ} (hs : (s : ℝ) ≤ B) (hB : 10 ^ 10 ≤ B) :
    B * (s : ℝ) ≤ B ^ 3 / 2 := by
  have hB0 : 0 ≤ B := by
    have h10 : (0 : ℝ) ≤ 10 ^ 10 := by positivity
    exact h10.trans hB
  calc
    B * (s : ℝ) ≤ B * B := mul_le_mul_of_nonneg_left hs hB0
    _ = B ^ 2 := by ring
    _ ≤ B ^ 3 / 2 := square_le_half_cube_of_ten_pow_ten_le hB

theorem le_half_cube_of_ten_pow_ten_le {B : ℝ} (hB : 10 ^ 10 ≤ B) :
    B ≤ B ^ 3 / 2 := by
  have hB0 : 0 ≤ B := by
    have h10 : (0 : ℝ) ≤ 10 ^ 10 := by positivity
    exact h10.trans hB
  have hB1 : 1 ≤ B := by
    have h10 : (1 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hB
  calc
    B = B * 1 := by ring
    _ ≤ B * B := mul_le_mul_of_nonneg_left hB1 hB0
    _ = B ^ 2 := by ring
    _ ≤ B ^ 3 / 2 := square_le_half_cube_of_ten_pow_ten_le hB

theorem mul_sq_add_le_half_cube_mul_of_ten_pow_ten_le
    {B K : ℝ} (hB : 10 ^ 10 ≤ B) (hK : 1 ≤ K) :
    K * B ^ 2 + B ≤ B ^ 3 * K / 2 := by
  have hB0 : 0 ≤ B := by
    have h10 : (0 : ℝ) ≤ 10 ^ 10 := by positivity
    exact h10.trans hB
  have hB2 : 2 ≤ B := by
    have h10 : (2 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hB
  have hB4 : 4 ≤ B := by
    have h10 : (4 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hB
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hsquareQuarter : B ^ 2 ≤ B ^ 3 / 4 := by
    rw [le_div_iff₀ (by norm_num)]
    calc
      B ^ 2 * 4 = 4 * B ^ 2 := by ring
      _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_right hB4 (sq_nonneg B)
      _ = B ^ 3 := by ring
  have hterm₁ : K * B ^ 2 ≤ B ^ 3 * K / 4 := by
    calc
      K * B ^ 2 ≤ K * (B ^ 3 / 4) :=
        mul_le_mul_of_nonneg_left hsquareQuarter hK0
      _ = B ^ 3 * K / 4 := by ring
  have hB2sq : 4 ≤ B ^ 2 := by
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) hB2 2
  have hBK : 4 ≤ B ^ 2 * K := by
    have hKpow : B ^ 2 ≤ B ^ 2 * K := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hK (sq_nonneg B)
    exact hB2sq.trans hKpow
  have hunit : 1 ≤ B ^ 2 * K / 4 := by
    rw [le_div_iff₀ (by norm_num)]
    simpa only [one_mul] using hBK
  have hterm₂ : B ≤ B ^ 3 * K / 4 := by
    calc
      B = B * 1 := by ring
      _ ≤ B * (B ^ 2 * K / 4) := mul_le_mul_of_nonneg_left hunit hB0
      _ = B ^ 3 * K / 4 := by ring
  calc
    K * B ^ 2 + B ≤ B ^ 3 * K / 4 + B ^ 3 * K / 4 := by
      exact add_le_add hterm₁ hterm₂
    _ = B ^ 3 * K / 2 := by ring

theorem cube_add_self_add_div_cube_le_div_of_exp_le
    {B K : ℝ} (hB : 10 ^ 10 ≤ B) (hK : Real.exp B ≤ K) :
    B ^ 3 + B + K / B ^ 3 ≤ K / B := by
  have hBpos : 0 < B := by
    have h10 : (0 : ℝ) < 10 ^ 10 := by positivity
    exact h10.trans_le hB
  have hB2 : 2 ≤ B := by
    have h10 : (2 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hB
  have hK0 : 0 ≤ K := (Real.exp_pos B).le.trans hK
  have hmargin := two_mul_fourth_add_square_le_exp_of_ten_pow_ten_le hB
  have hsmall : B ^ 3 + B ≤ Real.exp B / B / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    rw [le_div_iff₀ hBpos]
    have hEq : (B ^ 3 + B) * 2 * B = 2 * (B ^ 4 + B ^ 2) := by ring
    rw [hEq]
    exact hmargin
  have hexpDiv : Real.exp B / B ≤ K / B :=
    div_le_div_of_nonneg_right hK hBpos.le
  have hsmallK : B ^ 3 + B ≤ K / B / 2 :=
    hsmall.trans (div_le_div_of_nonneg_right hexpDiv (by norm_num))
  have hB2sq : 2 ≤ B ^ 2 := by
    have hB4sq : 4 ≤ B ^ 2 := by
      calc
        (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) hB2 2
    linarith
  have htwoB : 2 * B ≤ B ^ 3 := by
    calc
      2 * B = B * 2 := by ring
      _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_left hB2sq hBpos.le
      _ = B ^ 3 := by ring
  have hdiv : K / B ^ 3 ≤ K / B / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    rw [show K / B ^ 3 * 2 = (2 * K) / B ^ 3 by ring]
    rw [div_le_div_iff₀ (pow_pos hBpos 3) hBpos]
    calc
      (2 * K) * B = K * (2 * B) := by ring
      _ ≤ K * B ^ 3 := mul_le_mul_of_nonneg_left htwoB hK0
  calc
    B ^ 3 + B + K / B ^ 3 ≤ K / B / 2 + K / B / 2 := by
      exact add_le_add hsmallK hdiv
    _ = K / B := by ring

theorem sub_one_mul_natCast_le_half_cube
    {B : ℝ} {s : ℕ} (hs : (s : ℝ) ≤ B) (hB : 10 ^ 10 ≤ B) :
    ((s : ℝ) - 1) * B ≤ B ^ 3 / 2 := by
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  calc
    ((s : ℝ) - 1) * B ≤ (s : ℝ) * B :=
      mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hB0
    _ = B * (s : ℝ) := mul_comm _ _
    _ ≤ _ := mul_natCast_le_half_cube_of_ten_pow_ten_le hs hB

end EffectiveVojtaGluingScales
