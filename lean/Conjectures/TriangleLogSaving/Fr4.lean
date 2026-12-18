import Conjectures.TriangleLogSaving.Fr4.Part3

namespace Conjectures.TriangleLogSaving.Fr4Aux

open scoped BigOperators Real ComplexConjugate
open Finset MeasureTheory

noncomputable section

set_option maxHeartbeats 800000 in
private lemma fr4_win_err (d e c1 c2 : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hc1 : 1 ≤ c1) (hc2' : 1 ≤ c2) (hc1_le : c1 ≤ d + e) (hc2_le : c2 ≤ d + e)
    (Cp X H a b : ℝ) (hCp_pos : 0 < Cp)
    (hpell : ∀ a' b' R' : ℕ, 1 ≤ a' → 1 ≤ b' → 1 ≤ R' → ∀ k : ℤ, k ≠ 0 →
      ((((Icc 1 R') ×ˢ (Icc 1 R')).filter (fun p => (a' : ℤ) * (p.2 : ℤ) ^ 2 - (b' : ℤ) * (p.1 : ℤ) ^ 2 = k)).card : ℝ) ≤
        Cp * ((a' : ℝ) * b' * R' * |k|) ^ (1 / 500 : ℝ))
    (hX4 : 4 ≤ X) (hH_ge_2_50 : (2 : ℝ) ^ 50 ≤ H) (hH6 : H ≤ X ^ (6 / 11 : ℝ))
    (hab : a ≤ b) (hba : b - a ≤ 2 * X) :
    let μ : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n : ℝ)
    let J := fun (A B : ℕ) (H : ℝ) =>
      let g : ℝ := Nat.gcd A B
      let t := Int.fract (H / g)
      g ^ 2 / ((A : ℝ) * B) * t * (1 - t)
    let c2_eps : ℝ := (2 : ℝ) ^ (1 / 500 : ℝ) - 1
    let Clog2 : ℝ := max 1 (1 / c2_eps)
    let deR : ℝ := (d : ℝ) + e
    let C1 : ℝ := 8 * (3 + 2 * deR) + 8 + 2 * deR ^ 4 +
      360 * Cp * deR ^ 2 * (2 * deR ^ 3) ^ (1 / 500 : ℝ) * Clog2 ^ 2 * 501 ^ 2
    let Δ : ℝ := X * H ^ (-(1 / 50 : ℝ))
    let R₀ : ℕ := ⌊H ^ (51 / 100 : ℝ)⌋₊
    let E : ℝ := X * Real.sqrt H * (H ^ (-(1 / 50 : ℝ)) + X ^ (-(1 / 10 : ℝ)))
    |(∫ x in Set.Icc (a - Δ) (b + Δ), tentW a b Δ x * (sawS c1 R₀ H x * sawS c2 R₀ H x)) -
      (b - a) * ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, μ r * μ s * J (c1 * r ^ 2) (c2 * s ^ 2) H| ≤ C1 * E := by
    intro μ J c2_eps Clog2 deR C1 Δ R₀ E
    have hc2 : 0 < c2_eps := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
    have hde2 : (2 : ℝ) ≤ deR := by dsimp only [deR]; exact_mod_cast (by omega : 2 ≤ d + e)
    have hX_pos : 0 < X := by linarith only [hX4]
    have hH2 : 2 ≤ H := le_trans (by norm_num) hH_ge_2_50
    have hH_pos : 0 < H := by linarith only [hH2]
    have hΔ_pos : 0 < Δ := by positivity
    have hH_pow_le : H ^ (-(1 / 50 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg (by linarith only [hH_pos]), inv_eq_one_div]
      refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
      have h1 : (2 : ℝ) ≤ (2 ^ 50 : ℝ) ^ (1 / 50 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact h1.trans (Real.rpow_le_rpow (by norm_num) hH_ge_2_50 (by norm_num))
    have hΔ_le : Δ ≤ X / 2 := by
      have : Δ ≤ X * (1 / 2) := mul_le_mul_of_nonneg_left hH_pow_le hX_pos.le
      linarith only [this]
    let M : ℕ := ⌊H ^ (2 : ℝ)⌋₊
    have hR₀_pos : 1 ≤ R₀ := Nat.le_floor (by
      change (1 : ℝ) ≤ H ^ (51 / 100 : ℝ)
      exact Real.one_le_rpow (by linarith only [hH2]) (by norm_num))
    have hM_pos : 1 ≤ M := Nat.le_floor (by
      change (1 : ℝ) ≤ H ^ (2 : ℝ)
      exact Real.one_le_rpow (by linarith only [hH2]) (by norm_num))
    have hR₀_le : (R₀ : ℝ) ≤ H ^ (51 / 100 : ℝ) := Nat.floor_le (by positivity)
    have hM_le : (M : ℝ) ≤ H ^ (2 : ℝ) := Nat.floor_le (by positivity)
    have hM_ge : H ^ (2 : ℝ) / 2 ≤ (M : ℝ) := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      linarith only [h1, Nat.lt_floor_add_one (H ^ (2 : ℝ))]
    have hR2_le : (R₀ : ℝ) ^ 2 ≤ H ^ (51 / 50 : ℝ) := by
      calc (R₀ : ℝ) ^ 2 ≤ (H ^ (51 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR₀_le 2
        _ = H ^ (51 / 50 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; congr 1; norm_num
    have hR₀_sq_le_X : (R₀ : ℝ) ^ 2 ≤ X := by
      have h2 : H ^ (51 / 50 : ℝ) ≤ (X ^ (6 / 11 : ℝ)) ^ (51 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) hH6 (by norm_num)
      have h3 : (X ^ (6 / 11 : ℝ)) ^ (51 / 50 : ℝ) ≤ X := by
        rw [← Real.rpow_mul hX_pos.le]; exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hX4]) (by norm_num)).trans_eq (Real.rpow_one X)
      exact hR2_le.trans (h2.trans h3)
    have hE1_nn : 0 ≤ X * Real.sqrt H * H ^ (-(1 / 50 : ℝ)) := by positivity
    have hE2_nn : 0 ≤ X * Real.sqrt H * X ^ (-(1 / 10 : ℝ)) := by positivity
    have hwb := window_cov_bound (H := H) c1 c2 M R₀ hc1 hc2' hM_pos hR₀_pos hab hΔ_pos
      (by norm_num : (0 : ℝ) < 1 / 500) hCp_pos hpell
    have hJ_eq : ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, μ r * μ s * J (c1 * r ^ 2) (c2 * s ^ 2) H =
        ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) *
          ((Nat.gcd (c1 * r ^ 2) (c2 * s ^ 2) : ℝ) ^ 2 / (((c1 * r ^ 2 : ℕ) : ℝ) * (c2 * s ^ 2 : ℕ)) *
            Int.fract (H / (Nat.gcd (c1 * r ^ 2) (c2 * s ^ 2) : ℝ)) *
            (1 - Int.fract (H / (Nat.gcd (c1 * r ^ 2) (c2 * s ^ 2) : ℝ)))) :=
      sum_congr rfl fun r _ => sum_congr rfl fun s _ => by simp [μ, J]
    rw [← hJ_eq] at hwb
    have hsqrtM : H / 2 ≤ Real.sqrt (M : ℝ) := by
      calc H / 2 = Real.sqrt (H ^ (2 : ℝ)) / 2 := by rw [Real.rpow_two, Real.sqrt_sq hH_pos.le]
        _ ≤ Real.sqrt (2 * (M : ℝ)) / 2 := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
        _ ≤ Real.sqrt (4 * (M : ℝ)) / 2 := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ M by positivity])) (by norm_num)
        _ = Real.sqrt (M : ℝ) := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]; ring
    have hH_pow_cmp : H ^ (51 / 50 : ℝ) / H ≤ Real.sqrt H * H ^ (-(1 / 50 : ℝ)) := by
      rw [show H ^ (51 / 50 : ℝ) / H = H ^ (51 / 50 - 1 : ℝ) from by rw [Real.rpow_sub hH_pos, Real.rpow_one],
        Real.sqrt_eq_rpow, ← Real.rpow_add hH_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hterm1 : 4 * (R₀ : ℝ) ^ 2 * (b - a + 2 * Δ + (c1 + c2 : ℕ) * (R₀ : ℝ) ^ 2) / Real.sqrt (M : ℝ) ≤
        8 * (3 + 2 * deR) * (X * Real.sqrt H * H ^ (-(1 / 50 : ℝ))) := by
      have hc_le : ((c1 + c2 : ℕ) : ℝ) ≤ 2 * deR := by dsimp only [deR]; exact_mod_cast (by omega : c1 + c2 ≤ 2 * (d + e))
      have hB_le : b - a + 2 * Δ + (c1 + c2 : ℕ) * (R₀ : ℝ) ^ 2 ≤ (3 + 2 * deR) * X := by
        nlinarith [show 0 ≤ (R₀ : ℝ) ^ 2 by positivity]
      calc _ ≤ 4 * H ^ (51 / 50 : ℝ) * ((3 + 2 * deR) * X) / (H / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hR2_le (by norm_num)) hB_le (by positivity) (by positivity))
              (by positivity) hsqrtM
        _ = 8 * (3 + 2 * deR) * (X * (H ^ (51 / 50 : ℝ) / H)) := by ring
        _ ≤ 8 * (3 + 2 * deR) * (X * Real.sqrt H * H ^ (-(1 / 50 : ℝ))) := by
            rw [mul_assoc X (Real.sqrt H)]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_pow_cmp hX_pos.le) (by positivity)
    have hterm2 : (b - a) * (R₀ : ℝ) ^ 2 * (2 / Real.sqrt (M : ℝ)) ≤
        8 * (X * Real.sqrt H * H ^ (-(1 / 50 : ℝ))) := by
      calc _ ≤ (2 * X) * H ^ (51 / 50 : ℝ) * (2 / (H / 2)) :=
            mul_le_mul (mul_le_mul hba hR2_le (by positivity) (by positivity))
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrtM) (by positivity) (by positivity)
        _ = 8 * (X * (H ^ (51 / 50 : ℝ) / H)) := by ring
        _ ≤ 8 * (X * Real.sqrt H * H ^ (-(1 / 50 : ℝ))) := by
            rw [mul_assoc X (Real.sqrt H)]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_pow_cmp hX_pos.le) (by norm_num)
    have hc1R : (c1 : ℝ) ≤ deR := by dsimp only [deR]; exact_mod_cast (by omega : c1 ≤ d + e)
    have hc2R : (c2 : ℝ) ≤ deR := by dsimp only [deR]; exact_mod_cast (by omega : c2 ≤ d + e)
    have hterm3 : 2 * (c1 : ℝ) ^ 2 * (c2 : ℝ) ^ 2 * (R₀ : ℝ) ^ 8 / Δ ^ 2 ≤
        2 * deR ^ 4 * (X * Real.sqrt H * X ^ (-(1 / 10 : ℝ))) := by
      have hc_sq : (c1 : ℝ) ^ 2 * (c2 : ℝ) ^ 2 ≤ deR ^ 4 := by
        calc (c1 : ℝ) ^ 2 * (c2 : ℝ) ^ 2 ≤ deR ^ 2 * deR ^ 2 := mul_le_mul (pow_le_pow_left₀ (by positivity) hc1R 2)
              (pow_le_pow_left₀ (by positivity) hc2R 2) (by positivity) (by positivity)
          _ = deR ^ 4 := by ring
      have hR8 : (R₀ : ℝ) ^ 8 ≤ H ^ (102 / 25 : ℝ) := by
        calc (R₀ : ℝ) ^ 8 = ((R₀ : ℝ) ^ 2) ^ 4 := by ring
          _ ≤ (H ^ (51 / 50 : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hR2_le 4
          _ = H ^ (102 / 25 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; congr 1; norm_num
      have hD2 : Δ ^ 2 = X ^ 2 * H ^ (-(1 / 25 : ℝ)) := by
        calc Δ ^ 2 = X ^ 2 * (H ^ (-(1 / 50 : ℝ))) ^ 2 := by simp only [Δ]; ring
          _ = X ^ 2 * H ^ (-(1 / 25 : ℝ)) := by
              rw [← Real.rpow_natCast (H ^ (-(1 / 50 : ℝ))) 2, ← Real.rpow_mul hH_pos.le]; congr 2; norm_num
      have hHX3 : H ^ (181 / 50 : ℝ) / X ^ 3 ≤ X ^ (-(1 / 10 : ℝ)) := by
        have h1 : H ^ (181 / 50 : ℝ) ≤ X ^ (543 / 275 : ℝ) := by
          calc H ^ (181 / 50 : ℝ) ≤ (X ^ (6 / 11 : ℝ)) ^ (181 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) hH6 (by norm_num)
            _ = X ^ (543 / 275 : ℝ) := by rw [← Real.rpow_mul hX_pos.le]; congr 1; norm_num
        calc H ^ (181 / 50 : ℝ) / X ^ 3 ≤ X ^ (543 / 275 : ℝ) / X ^ (3 : ℝ) := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact div_le_div_of_nonneg_right h1 (by positivity)
          _ = X ^ (-(282 / 275 : ℝ)) := by rw [← Real.rpow_sub hX_pos]; congr 1; norm_num
          _ ≤ X ^ (-(1 / 10 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hid : H ^ (102 / 25 : ℝ) / (X ^ 2 * H ^ (-(1 / 25 : ℝ))) = X * Real.sqrt H * (H ^ (181 / 50 : ℝ) / X ^ 3) := by
        rw [Real.sqrt_eq_rpow]
        have hnum : H ^ (102 / 25 : ℝ) / H ^ (-(1 / 25 : ℝ)) = H ^ (1 / 2 : ℝ) * H ^ (181 / 50 : ℝ) := by
          rw [← Real.rpow_sub hH_pos, ← Real.rpow_add hH_pos]; congr 1; norm_num
        calc H ^ (102 / 25 : ℝ) / (X ^ 2 * H ^ (-(1 / 25 : ℝ))) = (H ^ (102 / 25 : ℝ) / H ^ (-(1 / 25 : ℝ))) / X ^ 2 := by ring
          _ = (H ^ (1 / 2 : ℝ) * H ^ (181 / 50 : ℝ)) / X ^ 2 := by rw [hnum]
          _ = X * H ^ (1 / 2 : ℝ) * (H ^ (181 / 50 : ℝ) / X ^ 3) := by field_simp
      calc _ ≤ 2 * deR ^ 4 * (H ^ (102 / 25 : ℝ) / (X ^ 2 * H ^ (-(1 / 25 : ℝ)))) := by
            rw [hD2, mul_div_assoc]; exact mul_le_mul (by linarith) (div_le_div_of_nonneg_right hR8 (by positivity)) (by positivity) (by positivity)
        _ = 2 * deR ^ 4 * (X * Real.sqrt H * (H ^ (181 / 50 : ℝ) / X ^ 3)) := by rw [hid]
        _ ≤ 2 * deR ^ 4 * (X * Real.sqrt H * X ^ (-(1 / 10 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHX3 (by positivity)) (by positivity)
    have hterm4 : 120 * Cp * (c1 : ℝ) * c2 * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
        ((M : ℝ) ^ 3 * c1 * c2 * (c1 + c2) * (R₀ : ℝ) ^ 3) ^ (1 / 500 : ℝ) *
        ((Nat.log 2 R₀ + 1 : ℕ) : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 ≤
        360 * Cp * deR ^ 2 * (2 * deR ^ 3) ^ (1 / 500 : ℝ) * Clog2 ^ 2 * 501 ^ 2 * (X * Real.sqrt H * X ^ (-(1 / 10 : ℝ))) := by
      have hc12 : (c1 : ℝ) * c2 ≤ deR ^ 2 := by nlinarith
      have hbaΔ : (b - a) / Δ + 1 ≤ 3 * H ^ (1 / 50 : ℝ) := by
        have h1 : (b - a) / Δ ≤ 2 * H ^ (1 / 50 : ℝ) := by
          calc (b - a) / Δ ≤ (2 * X) / (X * H ^ (-(1 / 50 : ℝ))) := div_le_div_of_nonneg_right hba hΔ_pos.le
            _ = 2 / H ^ (-(1 / 50 : ℝ)) := by field_simp
            _ = 2 * H ^ (1 / 50 : ℝ) := by rw [Real.rpow_neg hH_pos.le, div_inv_eq_mul]
        have hH1_50 : 1 ≤ H ^ (1 / 50 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        linarith
      have hR4 : (R₀ : ℝ) ^ 4 ≤ H ^ (51 / 25 : ℝ) := by
        calc (R₀ : ℝ) ^ 4 = ((R₀ : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ (H ^ (51 / 50 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hR2_le 2
          _ = H ^ (51 / 25 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; congr 1; norm_num
      have hR3 : (R₀ : ℝ) ^ 3 ≤ H ^ (153 / 100 : ℝ) := by
        calc (R₀ : ℝ) ^ 3 ≤ (H ^ (51 / 100 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hR₀_le 3
          _ = H ^ (153 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; congr 1; norm_num
      have hM3 : (M : ℝ) ^ 3 ≤ H ^ (6 : ℝ) := by
        calc (M : ℝ) ^ 3 ≤ (H ^ (2 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hM_le 3
          _ = H ^ (6 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; congr 1; norm_num
      have hη_bd : ((M : ℝ) ^ 3 * c1 * c2 * (c1 + c2) * (R₀ : ℝ) ^ 3) ^ (1 / 500 : ℝ) ≤
          (2 * deR ^ 3) ^ (1 / 500 : ℝ) * H ^ (753 / 50000 : ℝ) := by
        have hc3 : (c1 : ℝ) * c2 * (c1 + c2 : ℝ) ≤ 2 * deR ^ 3 := by
          have : (c1 : ℝ) + c2 ≤ 2 * deR := by linarith
          nlinarith [show (0 : ℝ) ≤ c1 * c2 by positivity]
        have hin : (M : ℝ) ^ 3 * c1 * c2 * (c1 + c2) * (R₀ : ℝ) ^ 3 ≤ (2 * deR ^ 3) * H ^ (753 / 100 : ℝ) := by
          calc _ = ((M : ℝ) ^ 3 * (R₀ : ℝ) ^ 3) * ((c1 : ℝ) * c2 * ((c1 : ℝ) + c2)) := by ring
            _ ≤ (H ^ (6 : ℝ) * H ^ (153 / 100 : ℝ)) * (2 * deR ^ 3) :=
                mul_le_mul (mul_le_mul hM3 hR3 (by positivity) (by positivity)) hc3 (by positivity) (by positivity)
            _ = (2 * deR ^ 3) * H ^ (753 / 100 : ℝ) := by rw [← Real.rpow_add hH_pos]; ring_nf
        calc _ ≤ ((2 * deR ^ 3) * H ^ (753 / 100 : ℝ)) ^ (1 / 500 : ℝ) := Real.rpow_le_rpow (by positivity) hin (by norm_num)
          _ = (2 * deR ^ 3) ^ (1 / 500 : ℝ) * (H ^ (753 / 100 : ℝ)) ^ (1 / 500 : ℝ) := Real.mul_rpow (by positivity) (by positivity)
          _ = (2 * deR ^ 3) ^ (1 / 500 : ℝ) * H ^ (753 / 50000 : ℝ) := by rw [← Real.rpow_mul hH_pos.le]; congr 2; norm_num
      have hlogR : ((Nat.log 2 R₀ + 1 : ℕ) : ℝ) ^ 2 ≤ Clog2 ^ 2 * H ^ (1 / 250 : ℝ) := by
        have h1 := bernoulli_nat_le hc2 (Nat.log 2 R₀)
        have h2p : ((2 : ℝ) ^ (1 / 500 : ℝ)) ^ (Nat.log 2 R₀) ≤ H ^ (1 / 500 : ℝ) := by
          have hpow : ((2 ^ Nat.log 2 R₀ : ℕ) : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          calc ((2 : ℝ) ^ (1 / 500 : ℝ)) ^ (Nat.log 2 R₀) = ((2 ^ Nat.log 2 R₀ : ℕ) : ℝ) ^ (1 / 500 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]; norm_cast
            _ ≤ (R₀ : ℝ) ^ (1 / 500 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
            _ ≤ (H ^ (51 / 100 : ℝ)) ^ (1 / 500 : ℝ) := Real.rpow_le_rpow (by positivity) hR₀_le (by norm_num)
            _ = H ^ (51 / 50000 : ℝ) := by rw [← Real.rpow_mul hH_pos.le]; congr 1; norm_num
            _ ≤ H ^ (1 / 500 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hlin : ((Nat.log 2 R₀ + 1 : ℕ) : ℝ) ≤ Clog2 * H ^ (1 / 500 : ℝ) := by
          have : 1 + c2_eps = (2 : ℝ) ^ (1 / 500 : ℝ) := by simp [c2_eps]
          rw [this] at h1
          have h1' : ((Nat.log 2 R₀ + 1 : ℕ) : ℝ) ≤ Clog2 * ((2 : ℝ) ^ (1 / 500 : ℝ)) ^ (Nat.log 2 R₀) := by
            simpa [Clog2, Nat.cast_add, Nat.cast_one] using h1
          exact h1'.trans (mul_le_mul_of_nonneg_left h2p (by positivity))
        calc ((Nat.log 2 R₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (Clog2 * H ^ (1 / 500 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
          _ = Clog2 ^ 2 * H ^ (1 / 250 : ℝ) := by rw [mul_pow, ← Real.rpow_natCast (H ^ (1 / 500 : ℝ)) 2, ← Real.rpow_mul hH_pos.le]; congr 2; norm_num
      have hlogM : (1 + Real.log (M : ℝ)) ^ 2 ≤ 501 ^ 2 * H ^ (1 / 125 : ℝ) := by
        have hl1 : Real.log (M : ℝ) ≤ 500 * H ^ (1 / 250 : ℝ) := by
          have hl := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ M) (by norm_num : (0 : ℝ) < 1 / 500)
          have hMp : (M : ℝ) ^ (1 / 500 : ℝ) ≤ H ^ (1 / 250 : ℝ) := by
            calc (M : ℝ) ^ (1 / 500 : ℝ) ≤ (H ^ (2 : ℝ)) ^ (1 / 500 : ℝ) := Real.rpow_le_rpow (by positivity) hM_le (by norm_num)
              _ = H ^ (1 / 250 : ℝ) := by rw [← Real.rpow_mul hH_pos.le]; congr 1; norm_num
          calc Real.log (M : ℝ) ≤ (M : ℝ) ^ (1 / 500 : ℝ) / (1 / 500 : ℝ) := hl
            _ = 500 * (M : ℝ) ^ (1 / 500 : ℝ) := by ring
            _ ≤ 500 * H ^ (1 / 250 : ℝ) := mul_le_mul_of_nonneg_left hMp (by norm_num)
        have hH1 : 1 ≤ H ^ (1 / 250 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        have hl2 : 1 + Real.log (M : ℝ) ≤ 501 * H ^ (1 / 250 : ℝ) := by linarith only [hH1, hl1]
        have hl0 : 0 ≤ 1 + Real.log (M : ℝ) := by
          have : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
          linarith only [Real.log_nonneg this]
        calc (1 + Real.log (M : ℝ)) ^ 2 ≤ (501 * H ^ (1 / 250 : ℝ)) ^ 2 := pow_le_pow_left₀ hl0 hl2 2
          _ = 501 ^ 2 * H ^ (1 / 125 : ℝ) := by rw [mul_pow, ← Real.rpow_natCast (H ^ (1 / 250 : ℝ)) 2, ← Real.rpow_mul hH_pos.le]; congr 2; norm_num
      have hH_comb : H ^ (1 / 50 : ℝ) * H ^ (51 / 25 : ℝ) * H ^ (753 / 50000 : ℝ) * H ^ (1 / 250 : ℝ) * H ^ (1 / 125 : ℝ) ≤
          X * Real.sqrt H * X ^ (-(1 / 10 : ℝ)) := by
        have hsum_e : H ^ (1 / 50 : ℝ) * H ^ (51 / 25 : ℝ) * H ^ (753 / 50000 : ℝ) * H ^ (1 / 250 : ℝ) * H ^ (1 / 125 : ℝ) =
            Real.sqrt H * H ^ (79353 / 50000 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos,
            ← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos]; congr 1; norm_num
        have hHX9 : H ^ (79353 / 50000 : ℝ) ≤ X ^ (9 / 10 : ℝ) := by
          calc H ^ (79353 / 50000 : ℝ) ≤ (X ^ (6 / 11 : ℝ)) ^ (79353 / 50000 : ℝ) := Real.rpow_le_rpow (by positivity) hH6 (by norm_num)
            _ = X ^ (238059 / 275000 : ℝ) := by rw [← Real.rpow_mul hX_pos.le]; congr 1; norm_num
            _ ≤ X ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hX9 : X * X ^ (-(1 / 10 : ℝ)) = X ^ (9 / 10 : ℝ) := by
          calc X * X ^ (-(1 / 10 : ℝ)) = X ^ (1 : ℝ) * X ^ (-(1 / 10 : ℝ)) := by rw [Real.rpow_one]
            _ = X ^ (9 / 10 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; norm_num
        rw [hsum_e, mul_comm X (Real.sqrt H), mul_assoc, hX9]
        exact mul_le_mul_of_nonneg_left hHX9 (Real.sqrt_nonneg _)
      have hbaΔ_nn : 0 ≤ (b - a) / Δ + 1 := add_nonneg (div_nonneg (sub_nonneg.mpr hab) hΔ_pos.le) zero_le_one
      have hm1 : 120 * Cp * ((c1 : ℝ) * c2) ≤ 120 * Cp * deR ^ 2 :=
        mul_le_mul_of_nonneg_left hc12 (by positivity)
      have hm2 : 120 * Cp * ((c1 : ℝ) * c2) * ((b - a) / Δ + 1) ≤
          120 * Cp * deR ^ 2 * (3 * H ^ (1 / 50 : ℝ)) :=
        mul_le_mul hm1 hbaΔ hbaΔ_nn (by positivity)
      have hm3 : 120 * Cp * ((c1 : ℝ) * c2) * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 ≤
          120 * Cp * deR ^ 2 * (3 * H ^ (1 / 50 : ℝ)) * H ^ (51 / 25 : ℝ) :=
        mul_le_mul hm2 hR4 (by positivity) (by positivity)
      have hm4 : 120 * Cp * ((c1 : ℝ) * c2) * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
            ((M : ℝ) ^ 3 * c1 * c2 * (c1 + c2) * (R₀ : ℝ) ^ 3) ^ (1 / 500 : ℝ) ≤
          120 * Cp * deR ^ 2 * (3 * H ^ (1 / 50 : ℝ)) * H ^ (51 / 25 : ℝ) *
            ((2 * deR ^ 3) ^ (1 / 500 : ℝ) * H ^ (753 / 50000 : ℝ)) :=
        mul_le_mul hm3 hη_bd (by positivity) (by positivity)
      have hm5 : 120 * Cp * ((c1 : ℝ) * c2) * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
            ((M : ℝ) ^ 3 * c1 * c2 * (c1 + c2) * (R₀ : ℝ) ^ 3) ^ (1 / 500 : ℝ) *
            ((Nat.log 2 R₀ + 1 : ℕ) : ℝ) ^ 2 ≤
          120 * Cp * deR ^ 2 * (3 * H ^ (1 / 50 : ℝ)) * H ^ (51 / 25 : ℝ) *
            ((2 * deR ^ 3) ^ (1 / 500 : ℝ) * H ^ (753 / 50000 : ℝ)) *
            (Clog2 ^ 2 * H ^ (1 / 250 : ℝ)) :=
        mul_le_mul hm4 hlogR (sq_nonneg _) (by positivity)
      calc _ = 120 * Cp * ((c1 : ℝ) * c2) * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
              ((M : ℝ) ^ 3 * c1 * c2 * (c1 + c2) * (R₀ : ℝ) ^ 3) ^ (1 / 500 : ℝ) *
              ((Nat.log 2 R₀ + 1 : ℕ) : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 := by ring
        _ ≤ (120 * Cp * deR ^ 2 * (3 * H ^ (1 / 50 : ℝ)) * H ^ (51 / 25 : ℝ) *
              ((2 * deR ^ 3) ^ (1 / 500 : ℝ) * H ^ (753 / 50000 : ℝ)) *
              (Clog2 ^ 2 * H ^ (1 / 250 : ℝ)) * (501 ^ 2 * H ^ (1 / 125 : ℝ))) :=
            mul_le_mul hm5 hlogM (sq_nonneg _) (by positivity)
        _ = (360 * Cp * deR ^ 2 * (2 * deR ^ 3) ^ (1 / 500 : ℝ) * Clog2 ^ 2 * 501 ^ 2) *
              (H ^ (1 / 50 : ℝ) * H ^ (51 / 25 : ℝ) * H ^ (753 / 50000 : ℝ) * H ^ (1 / 250 : ℝ) * H ^ (1 / 125 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hH_comb (by positivity)
    have hE_split : E = X * Real.sqrt H * H ^ (-(1 / 50 : ℝ)) + X * Real.sqrt H * X ^ (-(1 / 10 : ℝ)) := by
      dsimp only [E]; ring
    have h12 : X * Real.sqrt H * H ^ (-(1 / 50 : ℝ)) ≤ E := by linarith only [hE_split, hE2_nn]
    have h22 : X * Real.sqrt H * X ^ (-(1 / 10 : ℝ)) ≤ E := by linarith only [hE_split, hE1_nn]
    have hc_E : 4 * (R₀ : ℝ) ^ 2 * (b - a + 2 * Δ + (c1 + c2 : ℕ) * (R₀ : ℝ) ^ 2) / Real.sqrt (M : ℝ) +
        (b - a) * (R₀ : ℝ) ^ 2 * (2 / Real.sqrt (M : ℝ)) +
        2 * (c1 : ℝ) ^ 2 * (c2 : ℝ) ^ 2 * (R₀ : ℝ) ^ 8 / Δ ^ 2 +
        120 * Cp * (c1 : ℝ) * c2 * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
          ((M : ℝ) ^ 3 * c1 * c2 * (c1 + c2) * (R₀ : ℝ) ^ 3) ^ (1 / 500 : ℝ) *
          ((Nat.log 2 R₀ + 1 : ℕ) : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 ≤ C1 * E := by
      have ht1' := hterm1.trans (mul_le_mul_of_nonneg_left h12 (by positivity))
      have ht2' := hterm2.trans (mul_le_mul_of_nonneg_left h12 (by positivity))
      have ht3' := hterm3.trans (mul_le_mul_of_nonneg_left h22 (by positivity))
      have ht4' := hterm4.trans (mul_le_mul_of_nonneg_left h22 (by positivity))
      have hC1_eq : C1 * E = 8 * (3 + 2 * deR) * E + 8 * E + 2 * deR ^ 4 * E +
          360 * Cp * deR ^ 2 * (2 * deR ^ 3) ^ (1 / 500 : ℝ) * Clog2 ^ 2 * 501 ^ 2 * E := by
        dsimp only [C1]; ring
      linarith only [ht1', ht2', ht3', ht4', hC1_eq]
    rw [show ((c1 + c2 : ℕ) : ℝ) = (c1 : ℝ) + c2 from Nat.cast_add c1 c2] at hc_E
    exact hwb.trans hc_E

set_option maxHeartbeats 800000 in
lemma fr4_main : (let μ : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n:ℝ)
let J := fun (A B : ℕ) (H : ℝ) =>
  let g : ℝ := Nat.gcd A B
  let t := Int.fract (H/g)
  g^2/((A:ℝ)*B)*t*(1-t)
let K := fun (d e : ℕ) (H : ℝ) =>
  let R := Finset.Icc 1 ⌊H^(51/100:ℝ)⌋₊
  ∑ r ∈ R, ∑ s ∈ R, μ r * μ s * J (d*r^2) (e*s^2) H
let S := fun (d : ℕ) (H x : ℝ) =>
  ∑ r ∈ Finset.Icc 1 ⌊H^(51/100:ℝ)⌋₊,
    let A : ℝ := (d:ℝ)*r^2
    μ r * ((⌊(x+H)/A⌋:ℝ) - (⌊x/A⌋:ℝ) - H/A)
∀ d e : ℕ, 1 ≤ d → 1 ≤ e →
∀ δ ε : ℝ, 0 < δ → δ < 3/11 → 0 < ε →
∃ U : ℝ, 2 ≤ U ∧ ∀ X H : ℝ, U ≤ X → X^δ ≤ H → H ≤ X^(6/11-δ) →
|(∫ x in Set.Icc X (2*X), S d H x * S e H x)/X - K d e H| ≤ ε*Real.sqrt H) := by
  intro μ J K S d e hd he δ ε hδ0 hδ1 hε0
  obtain ⟨Cp, hCp_pos, hpell⟩ := pell_count_bound (1 / 500 : ℝ) (by norm_num)
  let c2_eps : ℝ := (2 : ℝ) ^ (1 / 500 : ℝ) - 1
  have hc2 : 0 < c2_eps := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
  let Clog2 : ℝ := max 1 (1 / c2_eps)
  let deR : ℝ := (d : ℝ) + e
  have hde2 : (2 : ℝ) ≤ deR := by dsimp only [deR]; exact_mod_cast (by omega : 2 ≤ d + e)
  let C1 : ℝ := 8 * (3 + 2 * deR) + 8 + 2 * deR ^ 4 +
    360 * Cp * deR ^ 2 * (2 * deR ^ 3) ^ (1 / 500 : ℝ) * Clog2 ^ 2 * 501 ^ 2
  have hC1_pos : 0 < C1 := by positivity
  let Ctot : ℝ := 3 * C1 + 160
  have hCtot_pos : 0 < Ctot := by positivity
  let α : ℝ := min (δ / 50) (1 / 10)
  have hα : 0 < α := lt_min (by positivity) (by norm_num)
  let U : ℝ := max (2 ^ (50 / δ)) (max 4 ((2 * Ctot / ε) ^ (1 / α)))
  refine ⟨U, le_max_of_le_right (le_trans (by norm_num) (le_max_left _ _)), fun X H hXU hHX1 hHX2 => ?_⟩
  have hX4 : 4 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hXU)
  have hX_pos : 0 < X := by linarith
  have hH_ge_2_50 : (2 : ℝ) ^ 50 ≤ H := by
    have h2 : (2 : ℝ) ^ (50 / δ) ≤ X := (le_max_left _ _).trans hXU
    calc (2 : ℝ) ^ 50 = ((2 : ℝ) ^ (50 / δ)) ^ δ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; field_simp; norm_num
      _ ≤ X ^ δ := Real.rpow_le_rpow (by positivity) h2 hδ0.le
      _ ≤ H := hHX1
  have hH2 : 2 ≤ H := le_trans (by norm_num) hH_ge_2_50
  have hH_pos : 0 < H := by linarith
  have hH6 : H ≤ X ^ (6 / 11 : ℝ) := hHX2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  let Δ : ℝ := X * H ^ (-(1 / 50 : ℝ))
  have hΔ_pos : 0 < Δ := by positivity
  have hH_pow_le : H ^ (-(1 / 50 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg (by linarith), inv_eq_one_div]
    refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
    have h1 : (2 : ℝ) ≤ (2 ^ 50 : ℝ) ^ (1 / 50 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact h1.trans (Real.rpow_le_rpow (by norm_num) hH_ge_2_50 (by norm_num))
  have hΔ_le : Δ ≤ X / 2 := by nlinarith
  let R₀ : ℕ := ⌊H ^ (51 / 100 : ℝ)⌋₊
  let M : ℕ := ⌊H ^ (2 : ℝ)⌋₊
  have hR₀_pos : 1 ≤ R₀ := Nat.le_floor (by
    change (1 : ℝ) ≤ H ^ (51 / 100 : ℝ)
    exact Real.one_le_rpow (by linarith) (by norm_num))
  have hM_pos : 1 ≤ M := Nat.le_floor (by
    change (1 : ℝ) ≤ H ^ (2 : ℝ)
    exact Real.one_le_rpow (by linarith) (by norm_num))
  have hR₀_le : (R₀ : ℝ) ≤ H ^ (51 / 100 : ℝ) := Nat.floor_le (by positivity)
  have hM_le : (M : ℝ) ≤ H ^ (2 : ℝ) := Nat.floor_le (by positivity)
  have hM_ge : H ^ (2 : ℝ) / 2 ≤ (M : ℝ) := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    linarith [Nat.lt_floor_add_one (H ^ (2 : ℝ))]
  have hR2_le : (R₀ : ℝ) ^ 2 ≤ H ^ (51 / 50 : ℝ) := by
    calc (R₀ : ℝ) ^ 2 ≤ (H ^ (51 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR₀_le 2
      _ = H ^ (51 / 50 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; congr 1; norm_num
  have hR₀_sq_le_X : (R₀ : ℝ) ^ 2 ≤ X := by
    have h2 : H ^ (51 / 50 : ℝ) ≤ (X ^ (6 / 11 : ℝ)) ^ (51 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) hH6 (by norm_num)
    have h3 : (X ^ (6 / 11 : ℝ)) ^ (51 / 50 : ℝ) ≤ X := by
      rw [← Real.rpow_mul hX_pos.le]; exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one X)
    exact hR2_le.trans (h2.trans h3)
  let E : ℝ := X * Real.sqrt H * (H ^ (-(1 / 50 : ℝ)) + X ^ (-(1 / 10 : ℝ)))
  have hE1_nn : 0 ≤ X * Real.sqrt H * H ^ (-(1 / 50 : ℝ)) := by positivity
  have hE2_nn : 0 ≤ X * Real.sqrt H * X ^ (-(1 / 10 : ℝ)) := by positivity
  have hwin_err : ∀ (c1 c2 : ℕ) (hc1 : 1 ≤ c1) (hc2' : 1 ≤ c2) (hc1_le : c1 ≤ d + e) (hc2_le : c2 ≤ d + e)
      (a b : ℝ), a ≤ b → b - a ≤ 2 * X →
      |(∫ x in Set.Icc (a - Δ) (b + Δ), tentW a b Δ x * (sawS c1 R₀ H x * sawS c2 R₀ H x)) -
        (b - a) * ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, μ r * μ s * J (c1 * r ^ 2) (c2 * s ^ 2) H| ≤ C1 * E :=
    fun c1 c2 hc1 hc2' hc1_le hc2_le a b hab hba =>
      fr4_win_err d e c1 c2 hd he hc1 hc2' hc1_le hc2_le Cp X H a b hCp_pos hpell hX4 hH_ge_2_50 hH6 hab hba
  have hSd_eq : ∀ x : ℝ, S d H x = sawS d R₀ H x := fun x =>
    sum_congr rfl fun r _ => by simp only [saw, μ]; push_cast; rfl
  have hSe_eq : ∀ x : ℝ, S e H x = sawS e R₀ H x := fun x =>
    sum_congr rfl fun r _ => by simp only [saw, μ]; push_cast; rfl
  have hK_eq : K d e H = ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, μ r * μ s * J (d * r ^ 2) (e * s ^ 2) H := rfl
  have hmain_tent : |(∫ x in Set.Icc (X - Δ) (2 * X + Δ), tentW X (2 * X) Δ x * (sawS d R₀ H x * sawS e R₀ H x)) -
      X * K d e H| ≤ C1 * E := by
    have h1 := hwin_err d e hd he (by omega) (by omega) X (2 * X) (by linarith only [hX_pos]) (by linarith only [hX_pos])
    rwa [show 2 * X - X = X by ring, ← hK_eq] at h1
  have hbnd : ∀ (c : ℕ) (hc : 1 ≤ c) (hc_le : c ≤ d + e) (m : ℝ),
      ∫ x in Set.Icc (m - 3 * Δ) (m + 3 * Δ), tentW (m - 2 * Δ) (m + 2 * Δ) Δ x * (sawS c R₀ H x * sawS c R₀ H x) ≤
        80 * (X * Real.sqrt H * H ^ (-(1 / 50 : ℝ))) + C1 * E := by
    intro c hc hc_le m
    have h1 := hwin_err c c hc hc hc_le hc_le (m - 2 * Δ) (m + 2 * Δ) (by linarith only [hΔ_pos]) (by linarith only [hΔ_le])
    rw [show (m - 2 * Δ) - Δ = m - 3 * Δ by ring, show (m + 2 * Δ) + Δ = m + 3 * Δ by ring,
      show (m + 2 * Δ) - (m - 2 * Δ) = 4 * Δ by ring] at h1
    have hk := K_diag_bound c hc (H := H) (by linarith only [hH2]) R₀
    have hK_abs : |∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, μ r * μ s * J (c * r ^ 2) (c * s ^ 2) H| ≤ 20 * Real.sqrt H := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => abs_sum_le_sum_abs _ _).trans ?_)
      simpa [μ, J] using hk
    have h4ΔK : 4 * Δ * |∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, μ r * μ s * J (c * r ^ 2) (c * s ^ 2) H| ≤
        80 * (X * Real.sqrt H * H ^ (-(1 / 50 : ℝ))) := by
      calc 4 * Δ * |_| ≤ 4 * Δ * (20 * Real.sqrt H) := mul_le_mul_of_nonneg_left hK_abs (by positivity)
        _ = 80 * (X * Real.sqrt H * H ^ (-(1 / 50 : ℝ))) := by simp only [Δ]; ring
    linarith only [(le_abs_self _).trans h1,
      mul_le_mul_of_nonneg_left (le_abs_self (∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, μ r * μ s * J (c * r ^ 2) (c * s ^ 2) H)) (by positivity : 0 ≤ 4 * Δ),
      h4ΔK]
  have hS_meas (c : ℕ) : Measurable (sawS c R₀ H) :=
    Finset.measurable_sum _ fun r _ => Measurable.const_mul (measurable_saw H _) _
  have hS_bdd (c : ℕ) (hc : 1 ≤ c) : ∀ x, ‖sawS c R₀ H x‖ ≤ (R₀ : ℝ) := fun x => by
    rw [Real.norm_eq_abs]; unfold sawS
    calc |∑ r ∈ Icc 1 R₀, (ArithmeticFunction.moebius r : ℝ) * saw H (c * r ^ 2) x|
        ≤ ∑ r ∈ Icc 1 R₀, |(ArithmeticFunction.moebius r : ℝ) * saw H (c * r ^ 2) x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Icc 1 R₀, (1 : ℝ) := sum_le_sum fun r hr => by
          rw [abs_mul]
          exact mul_le_one₀ (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)) (abs_nonneg _)
            (abs_saw_le_one H (by have := (mem_Icc.mp hr).1; positivity) x)
      _ = (R₀ : ℝ) := by simp
  let Aset := Set.Icc (X - Δ) (2 * X + Δ)
  let Bbig := Set.Icc (X - 3 * Δ) (2 * X + 3 * Δ)
  have hA_sub : Aset ⊆ Bbig := Set.Icc_subset_Icc (by linarith) (by linarith)
  have hIX_sub : Set.Icc X (2 * X) ⊆ Aset := Set.Icc_subset_Icc (by linarith) (by linarith)
  have hmain_ind : ∫ x in Set.Icc X (2 * X), S d H x * S e H x =
      ∫ x in Aset, Set.indicator (Set.Icc X (2 * X)) (fun _ => (1 : ℝ)) x * (sawS d R₀ H x * sawS e R₀ H x) := by
    have hfun : (fun x => S d H x * S e H x) = fun x => sawS d R₀ H x * sawS e R₀ H x := by
      ext x; rw [hSd_eq x, hSe_eq x]
    conv_lhs => rw [hfun, ← Set.inter_eq_right.mpr hIX_sub, ← setIntegral_indicator measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    by_cases hx : x ∈ Set.Icc X (2 * X)
    · simp [hx]
    · simp [hx]
  have hdiff_bdd : IntegrableOn (fun x => (Set.indicator (Set.Icc X (2 * X)) (fun _ => (1 : ℝ)) x - tentW X (2 * X) Δ x) *
      (sawS d R₀ H x * sawS e R₀ H x)) Aset :=
    int_bdd (((Measurable.indicator measurable_const measurableSet_Icc).sub (measurable_tentW X (2 * X) Δ)).mul
      ((hS_meas d).mul (hS_meas e))) (C := 1 * ((R₀ : ℝ) * R₀)) fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |Set.indicator (Set.Icc X (2 * X)) (fun _ => (1 : ℝ)) x - tentW X (2 * X) Δ x| ≤ 1 := by
        have hw0 := tentW_nonneg X (2 * X) Δ x; have hw1 := tentW_le_one X (2 * X) hΔ_pos x
        by_cases hx : x ∈ Set.Icc X (2 * X)
        · rw [Set.indicator_of_mem hx]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · rw [Set.indicator_of_notMem hx]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul h1 (mul_le_mul (by simpa [Real.norm_eq_abs] using hS_bdd d hd x)
        (by simpa [Real.norm_eq_abs] using hS_bdd e he x) (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
  have hint_piece (c : ℕ) (hc : 1 ≤ c) (m : ℝ) :
      IntegrableOn (fun x => (1 / 2 : ℝ) * (tentW (m - 2 * Δ) (m + 2 * Δ) Δ x * (sawS c R₀ H x * sawS c R₀ H x))) Bbig :=
    int_bdd (Measurable.const_mul ((measurable_tentW _ _ _).mul ((hS_meas c).mul (hS_meas c))) _)
      (C := (1 / 2 : ℝ) * (1 * ((R₀ : ℝ) * R₀))) fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg (tentW_nonneg _ _ _ x) (mul_self_nonneg _)))]
        calc (1 / 2 : ℝ) * (tentW (m - 2 * Δ) (m + 2 * Δ) Δ x * (sawS c R₀ H x * sawS c R₀ H x))
            ≤ (1 / 2 : ℝ) * (1 * (|sawS c R₀ H x| * |sawS c R₀ H x|)) := by
              rw [← abs_mul_abs_self]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (tentW_le_one _ _ hΔ_pos x) (by positivity)) (by norm_num)
          _ ≤ (1 / 2 : ℝ) * (1 * ((R₀ : ℝ) * R₀)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul (by simpa [Real.norm_eq_abs] using hS_bdd c hc x)
                (by simpa [Real.norm_eq_abs] using hS_bdd c hc x) (abs_nonneg _) (by positivity)) zero_le_one) (by norm_num)
  have hpiece_bd (c : ℕ) (hc : 1 ≤ c) (hc_le : c ≤ d + e) (m : ℝ)
      (hm_sub : Set.Icc (m - 3 * Δ) (m + 3 * Δ) ⊆ Bbig) :
      ∫ x in Aset, (1 / 2 : ℝ) * (tentW (m - 2 * Δ) (m + 2 * Δ) Δ x * (sawS c R₀ H x * sawS c R₀ H x)) ≤
        (1 / 2 : ℝ) * (80 * (X * Real.sqrt H * H ^ (-(1 / 50 : ℝ))) + C1 * E) := by
    have h1 : ∫ x in Aset, (1 / 2 : ℝ) * (tentW (m - 2 * Δ) (m + 2 * Δ) Δ x * (sawS c R₀ H x * sawS c R₀ H x)) ≤
        ∫ x in Bbig, (1 / 2 : ℝ) * (tentW (m - 2 * Δ) (m + 2 * Δ) Δ x * (sawS c R₀ H x * sawS c R₀ H x)) :=
      setIntegral_mono_set (hint_piece c hc m) (ae_of_all _ fun x => mul_nonneg (by norm_num) (mul_nonneg (tentW_nonneg _ _ _ x) (mul_self_nonneg _)))
        (Filter.Eventually.of_forall fun x hx => hA_sub hx)
    have h2 : ∫ x in Bbig, (1 / 2 : ℝ) * (tentW (m - 2 * Δ) (m + 2 * Δ) Δ x * (sawS c R₀ H x * sawS c R₀ H x)) =
        ∫ x in Set.Icc (m - 3 * Δ) (m + 3 * Δ), (1 / 2 : ℝ) * (tentW (m - 2 * Δ) (m + 2 * Δ) Δ x * (sawS c R₀ H x * sawS c R₀ H x)) := by
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hx' : x ∉ Set.Icc ((m - 2 * Δ) - Δ) ((m + 2 * Δ) + Δ) := fun h => hx (hm_sub ⟨by linarith [h.1], by linarith [h.2]⟩)
        rw [tentW_eq_zero_of_not_mem hx', zero_mul, mul_zero]).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          have hx' : x ∉ Set.Icc ((m - 2 * Δ) - Δ) ((m + 2 * Δ) + Δ) := fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
          rw [tentW_eq_zero_of_not_mem hx', zero_mul, mul_zero]).symm
    rw [h2] at h1
    simp_rw [integral_const_mul] at h1
    rw [integral_const_mul]
    exact h1.trans (mul_le_mul_of_nonneg_left (hbnd c hc hc_le m) (by norm_num))
  have hm_pt : ∀ x, |(Set.indicator (Set.Icc X (2 * X)) (fun _ => (1 : ℝ)) x - tentW X (2 * X) Δ x) *
        (sawS d R₀ H x * sawS e R₀ H x)| ≤
      ((1 / 2 : ℝ) * (tentW (X - 2 * Δ) (X + 2 * Δ) Δ x * (sawS d R₀ H x * sawS d R₀ H x)) +
        (1 / 2 : ℝ) * (tentW (X - 2 * Δ) (X + 2 * Δ) Δ x * (sawS e R₀ H x * sawS e R₀ H x))) +
      ((1 / 2 : ℝ) * (tentW (2 * X - 2 * Δ) (2 * X + 2 * Δ) Δ x * (sawS d R₀ H x * sawS d R₀ H x)) +
        (1 / 2 : ℝ) * (tentW (2 * X - 2 * Δ) (2 * X + 2 * Δ) Δ x * (sawS e R₀ H x * sawS e R₀ H x))) := fun x => by
    rw [abs_mul, abs_mul]
    have h1 := abs_ind_sub_tentW_le hΔ_pos (by linarith : X ≤ 2 * X) x
    have h2 : |sawS d R₀ H x| * |sawS e R₀ H x| ≤
        (1 / 2 : ℝ) * (sawS d R₀ H x * sawS d R₀ H x + sawS e R₀ H x * sawS e R₀ H x) := by
      generalize sawS d R₀ H x = u; generalize sawS e R₀ H x = v
      nlinarith [sq_abs u, sq_abs v, sq_nonneg (|u| - |v|)]
    have h3 : 0 ≤ tentW (X - 2 * Δ) (X + 2 * Δ) Δ x + tentW (2 * X - 2 * Δ) (2 * X + 2 * Δ) Δ x :=
      (add_nonneg (tentW_nonneg _ _ _ x) (tentW_nonneg _ _ _ x))
    calc _ ≤ (tentW (X - 2 * Δ) (X + 2 * Δ) Δ x + tentW (2 * X - 2 * Δ) (2 * X + 2 * Δ) Δ x) *
          ((1 / 2 : ℝ) * (sawS d R₀ H x * sawS d R₀ H x + sawS e R₀ H x * sawS e R₀ H x)) :=
          mul_le_mul h1 h2 (by positivity) h3
      _ = _ := by ring
  have hdiff_I : |(∫ x in Set.Icc X (2 * X), S d H x * S e H x) -
      (∫ x in Aset, tentW X (2 * X) Δ x * (sawS d R₀ H x * sawS e R₀ H x))| ≤
      160 * (X * Real.sqrt H * H ^ (-(1 / 50 : ℝ))) + 2 * C1 * E := by
    have ht1 : IntegrableOn (fun x => tentW X (2 * X) Δ x * (sawS d R₀ H x * sawS e R₀ H x)) Aset :=
      int_bdd (((measurable_tentW X (2 * X) Δ).mul ((hS_meas d).mul (hS_meas e))))
        (C := 1 * ((R₀ : ℝ) * R₀)) fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (tentW_nonneg _ _ _ x)]
        exact mul_le_mul (tentW_le_one _ _ hΔ_pos x)
          (mul_le_mul (by simpa [Real.norm_eq_abs] using hS_bdd d hd x) (by simpa [Real.norm_eq_abs] using hS_bdd e he x)
            (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
    have hind_int : IntegrableOn (fun x => Set.indicator (Set.Icc X (2 * X)) (fun _ => (1 : ℝ)) x * (sawS d R₀ H x * sawS e R₀ H x)) Aset :=
      int_bdd ((Measurable.indicator measurable_const measurableSet_Icc).mul ((hS_meas d).mul (hS_meas e)))
        (C := 1 * ((R₀ : ℝ) * R₀)) fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 : |Set.indicator (Set.Icc X (2 * X)) (fun _ => (1 : ℝ)) x| ≤ 1 := by
            by_cases hx : x ∈ Set.Icc X (2 * X) <;> simp [hx]
          exact mul_le_mul h1 (mul_le_mul (by simpa [Real.norm_eq_abs] using hS_bdd d hd x)
            (by simpa [Real.norm_eq_abs] using hS_bdd e he x) (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
    rw [hmain_ind, ← integral_sub hind_int ht1]
    have hsub_eq : (fun x => Set.indicator (Set.Icc X (2 * X)) (fun _ => (1 : ℝ)) x * (sawS d R₀ H x * sawS e R₀ H x) -
        tentW X (2 * X) Δ x * (sawS d R₀ H x * sawS e R₀ H x)) =
        fun x => (Set.indicator (Set.Icc X (2 * X)) (fun _ => (1 : ℝ)) x - tentW X (2 * X) Δ x) * (sawS d R₀ H x * sawS e R₀ H x) := by
      ext x; ring
    rw [hsub_eq]
    have hi1 : IntegrableOn (fun x => (1 / 2 : ℝ) * (tentW (X - 2 * Δ) (X + 2 * Δ) Δ x * (sawS d R₀ H x * sawS d R₀ H x))) Aset :=
      (hint_piece d hd X).mono_set hA_sub
    have hi2 : IntegrableOn (fun x => (1 / 2 : ℝ) * (tentW (X - 2 * Δ) (X + 2 * Δ) Δ x * (sawS e R₀ H x * sawS e R₀ H x))) Aset :=
      (hint_piece e he X).mono_set hA_sub
    have hi3 : IntegrableOn (fun x => (1 / 2 : ℝ) * (tentW (2 * X - 2 * Δ) (2 * X + 2 * Δ) Δ x * (sawS d R₀ H x * sawS d R₀ H x))) Aset :=
      (hint_piece d hd (2 * X)).mono_set hA_sub
    have hi4 : IntegrableOn (fun x => (1 / 2 : ℝ) * (tentW (2 * X - 2 * Δ) (2 * X + 2 * Δ) Δ x * (sawS e R₀ H x * sawS e R₀ H x))) Aset :=
      (hint_piece e he (2 * X)).mono_set hA_sub
    have hmono : ∫ x in Aset, |(Set.indicator (Set.Icc X (2 * X)) (fun _ => (1 : ℝ)) x - tentW X (2 * X) Δ x) *
          (sawS d R₀ H x * sawS e R₀ H x)| ≤
        ((∫ x in Aset, (1 / 2 : ℝ) * (tentW (X - 2 * Δ) (X + 2 * Δ) Δ x * (sawS d R₀ H x * sawS d R₀ H x))) +
          (∫ x in Aset, (1 / 2 : ℝ) * (tentW (X - 2 * Δ) (X + 2 * Δ) Δ x * (sawS e R₀ H x * sawS e R₀ H x)))) +
        ((∫ x in Aset, (1 / 2 : ℝ) * (tentW (2 * X - 2 * Δ) (2 * X + 2 * Δ) Δ x * (sawS d R₀ H x * sawS d R₀ H x))) +
          (∫ x in Aset, (1 / 2 : ℝ) * (tentW (2 * X - 2 * Δ) (2 * X + 2 * Δ) Δ x * (sawS e R₀ H x * sawS e R₀ H x)))) := by
      calc _ ≤ ∫ x in Aset, (((1 / 2 : ℝ) * (tentW (X - 2 * Δ) (X + 2 * Δ) Δ x * (sawS d R₀ H x * sawS d R₀ H x)) +
              (1 / 2 : ℝ) * (tentW (X - 2 * Δ) (X + 2 * Δ) Δ x * (sawS e R₀ H x * sawS e R₀ H x))) +
            ((1 / 2 : ℝ) * (tentW (2 * X - 2 * Δ) (2 * X + 2 * Δ) Δ x * (sawS d R₀ H x * sawS d R₀ H x)) +
              (1 / 2 : ℝ) * (tentW (2 * X - 2 * Δ) (2 * X + 2 * Δ) Δ x * (sawS e R₀ H x * sawS e R₀ H x)))) :=
            setIntegral_mono_on hdiff_bdd.norm ((hi1.add hi2).add (hi3.add hi4)) measurableSet_Icc fun x _ => hm_pt x
        _ = _ := (integral_add (hi1.add hi2) (hi3.add hi4)).trans
              (congr_arg₂ (· + ·) (integral_add hi1 hi2) (integral_add hi3 hi4))
    have hnorm := (norm_integral_le_integral_norm (fun x => (Set.indicator (Set.Icc X (2 * X)) (fun _ => (1 : ℝ)) x - tentW X (2 * X) Δ x) *
      (sawS d R₀ H x * sawS e R₀ H x)) (μ := volume.restrict Aset)).trans hmono
    rw [Real.norm_eq_abs] at hnorm
    have hXsub : Set.Icc (X - 3 * Δ) (X + 3 * Δ) ⊆ Bbig := Set.Icc_subset_Icc (by linarith) (by linarith)
    have h2Xsub : Set.Icc (2 * X - 3 * Δ) (2 * X + 3 * Δ) ⊆ Bbig := Set.Icc_subset_Icc (by linarith) (by linarith)
    have hp1 := hpiece_bd d hd (by omega) X hXsub
    have hp2 := hpiece_bd e he (by omega) X hXsub
    have hp3 := hpiece_bd d hd (by omega) (2 * X) h2Xsub
    have hp4 := hpiece_bd e he (by omega) (2 * X) h2Xsub
    linarith
  have htot_diff : |(∫ x in Set.Icc X (2 * X), S d H x * S e H x) - X * K d e H| ≤ Ctot * E := by
    have h1 := (abs_add_le _ _).trans (add_le_add hdiff_I hmain_tent)
    rw [sub_add_sub_cancel] at h1
    have h160 : 160 * (X * Real.sqrt H * H ^ (-(1 / 50 : ℝ))) ≤ 160 * E := by nlinarith
    linarith
  have hdiv : |(∫ x in Set.Icc X (2 * X), S d H x * S e H x) / X - K d e H| ≤
      Ctot * Real.sqrt H * (H ^ (-(1 / 50 : ℝ)) + X ^ (-(1 / 10 : ℝ))) := by
    have heq : (∫ x in Set.Icc X (2 * X), S d H x * S e H x) / X - K d e H =
        ((∫ x in Set.Icc X (2 * X), S d H x * S e H x) - X * K d e H) / X := by field_simp
    rw [heq, abs_div, abs_of_pos hX_pos, div_le_iff₀ hX_pos]
    calc _ ≤ Ctot * E := htot_diff
      _ = Ctot * Real.sqrt H * (H ^ (-(1 / 50 : ℝ)) + X ^ (-(1 / 10 : ℝ))) * X := by simp only [E]; ring
  have hα_sum : H ^ (-(1 / 50 : ℝ)) + X ^ (-(1 / 10 : ℝ)) ≤ 2 * X ^ (-α) := by
    have hH_α : H ^ (-(1 / 50 : ℝ)) ≤ X ^ (-α) := by
      calc H ^ (-(1 / 50 : ℝ)) ≤ (X ^ δ) ^ (-(1 / 50 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hX_pos _) hHX1 (by norm_num)
        _ = X ^ (-(δ / 50)) := by rw [← Real.rpow_mul hX_pos.le]; congr 1; ring
        _ ≤ X ^ (-α) := Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (min_le_left _ _))
    have hX_α : X ^ (-(1 / 10 : ℝ)) ≤ X ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (min_le_right _ _))
    linarith
  have hCtot_X : Ctot * (2 * X ^ (-α)) ≤ ε := by
    have hU3 : (2 * Ctot / ε) ^ (1 / α) ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hXU)
    have hXα : 2 * Ctot / ε ≤ X ^ α := by
      calc 2 * Ctot / ε = ((2 * Ctot / ε) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
        _ ≤ X ^ α := Real.rpow_le_rpow (by positivity) hU3 hα.le
    rw [Real.rpow_neg hX_pos.le]
    calc Ctot * (2 * (X ^ α)⁻¹) = (2 * Ctot) / X ^ α := by ring
      _ ≤ (2 * Ctot) / (2 * Ctot / ε) := div_le_div_of_nonneg_left (by positivity) (by positivity) hXα
      _ = ε := by field_simp
  calc |(∫ x in Set.Icc X (2 * X), S d H x * S e H x) / X - K d e H|
      ≤ Ctot * Real.sqrt H * (H ^ (-(1 / 50 : ℝ)) + X ^ (-(1 / 10 : ℝ))) := hdiv
    _ ≤ Ctot * Real.sqrt H * (2 * X ^ (-α)) := mul_le_mul_of_nonneg_left hα_sum (by positivity)
    _ = (Ctot * (2 * X ^ (-α))) * Real.sqrt H := by ring
    _ ≤ ε * Real.sqrt H := mul_le_mul_of_nonneg_right hCtot_X (Real.sqrt_nonneg _)

end
end Conjectures.TriangleLogSaving.Fr4Aux

theorem Conjectures.TriangleLogSaving.Fr4 : (let μ : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n:ℝ)
let J := fun (A B : ℕ) (H : ℝ) =>
  let g : ℝ := Nat.gcd A B
  let t := Int.fract (H/g)
  g^2/((A:ℝ)*B)*t*(1-t)
let K := fun (d e : ℕ) (H : ℝ) =>
  let R := Finset.Icc 1 ⌊H^(51/100:ℝ)⌋₊
  ∑ r ∈ R, ∑ s ∈ R, μ r * μ s * J (d*r^2) (e*s^2) H
let S := fun (d : ℕ) (H x : ℝ) =>
  ∑ r ∈ Finset.Icc 1 ⌊H^(51/100:ℝ)⌋₊,
    let A : ℝ := (d:ℝ)*r^2
    μ r * ((⌊(x+H)/A⌋:ℝ) - (⌊x/A⌋:ℝ) - H/A)
∀ d e : ℕ, 1 ≤ d → 1 ≤ e →
∀ δ ε : ℝ, 0 < δ → δ < 3/11 → 0 < ε →
∃ U : ℝ, 2 ≤ U ∧ ∀ X H : ℝ, U ≤ X → X^δ ≤ H → H ≤ X^(6/11-δ) →
|(∫ x in Set.Icc X (2*X), S d H x * S e H x)/X - K d e H| ≤ ε*Real.sqrt H) :=
  Conjectures.TriangleLogSaving.Fr4Aux.fr4_main



