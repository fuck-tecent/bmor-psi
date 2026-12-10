import Mathlib
import Main
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.MertensPnt
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.VaughanSplit
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.TypeIEngine
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.TypeIIEngine

/-!
# Typical-shifted von Mangoldt cancellation for Moebius and Liouville

Combines `VaughanSplit`, `TypeIEngine`, `TypeIIEngine`, and the GRH major/minor-arc Type II
bilinear engine (`ChowlaMajor.major_arc_chowla_bound`, `ChowlaMinor.minor_arc_chowla_bound`,
`ChowlaLiouvilleTop.build_pool_data_of_3k`) to prove arbitrary log-power cancellation for both
`moebius` and `liouville` on typical shifts `N - n`.
-/

namespace KcOmegaParityExceptionalIntervalV2.TypicalBound

open Finset ArithmeticFunction KcOmegaParityExceptionalIntervalV2.MertensPnt
  KcOmegaParityExceptionalIntervalV2.VaughanSplit KcOmegaParityExceptionalIntervalV2.TypeIEngine
  KcOmegaParityExceptionalIntervalV2.TypeIIEngine
open scoped BigOperators Classical

set_option maxHeartbeats 800000 in
/-- Pure real algebraic assembly of the three Vaughan error bounds into `N / L ^ (A_eff + 5)`. -/
private lemma vaughan_bounds_combine
    {N L W K κ A_eff A_box A_pos A_t ε fl logW N85 : ℝ} {k : ℕ}
    (hAeff10 : 10 ≤ A_eff)
    (hAbox_eq : A_box = A_eff + 15)
    (hApos_eq : A_pos = 2 * (A_box + A_eff + 20))
    (hAt_eq : A_t = A_eff + 15)
    (hNpos : 0 < N) (hL10000 : 10000 ≤ L)
    (hW1 : 1 ≤ W) (hK1 : 1 ≤ K)
    (hκ_eq : κ = 1 / L ^ A_box)
    (hN_eq_exp : N = Real.exp L)
    (hW_le_rpow : W ≤ Real.exp (L / 40))
    (hW_ge_half : Real.exp (L / 40) / 2 ≤ W)
    (hK_le : K ≤ 4 * L ^ (A_box + 1))
    (hL_3k : 4000 * (3 : ℝ) ^ k ≤ L)
    (hlogW_nn : 0 ≤ logW) (hlogW_le_L : logW ≤ L)
    (hfl_nn : 0 ≤ fl) (hfl_le : fl ≤ 3 * L)
    (hN85_eq : N85 = Real.exp (85 / 100 * L))
    (hexp_1_40 : 1024 * L ^ (A_box + A_eff + 12) ≤ Real.exp (L / 40))
    (hexp_eps8 : (1024 * (k : ℝ) + 16) * L ^ (A_box + A_eff + 12) ≤ Real.exp (L ^ (ε / 8))) :
    (2 * L * (N * (1 + logW) / L ^ A_t + W * N85)) +
    (logW * (N * (1 + logW) ^ 2 / L ^ A_t + W ^ 2 * N85)) +
    ((9 * L * N * κ ^ 2 * K + 4 * L * N / W) +
     (K * (2 * L) *
       (6 * fl * (3 : ℝ) ^ k * N * L ^ (-A_pos / 2) +
        8 * (k : ℝ) * L * N / Real.exp (L ^ (ε / 8)) +
        N * L ^ (1 - A_pos - 5))) +
     (2 * L ^ 2 * N / W) +
     (2 * L * (N * (1 + L) / L ^ A_t + (2 * W) * K * N85) +
      L * (N * (1 + L) ^ 2 / L ^ A_t + (2 * W) * W * K * N85))) ≤
    N / L ^ (A_eff + 5) := by
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hWpos : 0 < W := by linarith
  have hKpos : 0 < K := by linarith
  have hN85_nn : 0 ≤ N85 := by rw [hN85_eq]; positivity
  set target : ℝ := N / L ^ (A_eff + 5)
  have htarget_nn : 0 ≤ target := by dsimp [target]; positivity
  -- Shared power-saving helper bounds
  have hN85_small : (2 * W) * W * K * L * N85 ≤ target / 16 := by
    have h1 : (2 * W) * W * N85 ≤ 2 * N * Real.exp (-(L / 10)) := by
      rw [hN85_eq, hN_eq_exp]
      have hsq : W * W ≤ Real.exp (L / 40) * Real.exp (L / 40) :=
        mul_le_mul hW_le_rpow hW_le_rpow (by linarith) (Real.exp_nonneg _)
      calc (2 * W) * W * Real.exp (85 / 100 * L)
          ≤ 2 * (Real.exp (L / 40) * Real.exp (L / 40)) * Real.exp (85 / 100 * L) := by
            nlinarith [Real.exp_pos (85 / 100 * L)]
        _ = 2 * Real.exp (9 / 10 * L) := by
            rw [← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
        _ = 2 * Real.exp L * Real.exp (-(L / 10)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h2 : 128 * L ^ (A_box + A_eff + 7) ≤ Real.exp (L / 10) := by
      have ha : 128 * L ^ (A_box + A_eff + 7) ≤ 1024 * L ^ (A_box + A_eff + 12) := by
        have := Real.rpow_le_rpow_of_exponent_le hL1 (show A_box + A_eff + 7 ≤ A_box + A_eff + 12 by linarith)
        nlinarith [Real.rpow_nonneg hLpos.le (A_box + A_eff + 7)]
      exact ha.trans (hexp_1_40.trans (Real.exp_le_exp.mpr (by linarith)))
    have h3 : K * L * (2 * Real.exp (-(L / 10))) ≤ 1 / (16 * L ^ (A_eff + 5)) := by
      rw [le_div_iff₀ (by positivity)]
      have h4 : K * L * 2 * (16 * L ^ (A_eff + 5)) ≤ 128 * L ^ (A_box + A_eff + 7) := by
        have hKL : K * L ≤ 4 * L ^ (A_box + 2) := by
          calc K * L ≤ (4 * L ^ (A_box + 1)) * L := mul_le_mul_of_nonneg_right hK_le hLpos.le
            _ = 4 * L ^ (A_box + 2) := by
                rw [mul_assoc]; conv_lhs => arg 2; arg 2; rw [← Real.rpow_one L]
                rw [← Real.rpow_add hLpos]; congr 2; ring
        have hmul := mul_le_mul_of_nonneg_right hKL (show (0 : ℝ) ≤ 32 * L ^ (A_eff + 5) by positivity)
        have hpow : L ^ (A_box + 2) * L ^ (A_eff + 5) = L ^ (A_box + A_eff + 7) := by
          rw [← Real.rpow_add hLpos]; congr 1; ring
        linarith [show (4 * L ^ (A_box + 2)) * (32 * L ^ (A_eff + 5)) = 128 * L ^ (A_box + A_eff + 7) by rw [← hpow]; ring]
      have h5 : K * L * (2 * Real.exp (-(L / 10))) * (16 * L ^ (A_eff + 5)) =
          (K * L * 2 * (16 * L ^ (A_eff + 5))) * Real.exp (-(L / 10)) := by ring
      rw [h5]
      calc _ ≤ Real.exp (L / 10) * Real.exp (-(L / 10)) :=
            mul_le_mul_of_nonneg_right (h4.trans h2) (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add]; simp
    calc (2 * W) * W * K * L * N85
        = K * L * ((2 * W) * W * N85) := by ring
      _ ≤ K * L * (2 * N * Real.exp (-(L / 10))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = N * (K * L * (2 * Real.exp (-(L / 10)))) := by ring
      _ ≤ N * (1 / (16 * L ^ (A_eff + 5))) := mul_le_mul_of_nonneg_left h3 hNpos.le
      _ = target / 16 := by dsimp [target]; ring
  have hNW_small : 4 * L ^ 2 * N / W ≤ target / 16 := by
    have h1 : 128 * L ^ (A_eff + 7) ≤ Real.exp (L / 40) := by
      have h2 : L ^ (A_eff + 7) ≤ L ^ (A_box + A_eff + 12) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      linarith [hexp_1_40, Real.rpow_nonneg hLpos.le (A_eff + 7)]
    have h2 : 4 * L ^ 2 * N / W ≤ 8 * L ^ 2 * N / Real.exp (L / 40) := by
      have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 * L ^ 2 * N by positivity)
        (by positivity : 0 < Real.exp (L / 40) / 2) hW_ge_half
      linarith [show 4 * L ^ 2 * N / (Real.exp (L / 40) / 2) = 8 * L ^ 2 * N / Real.exp (L / 40) by ring]
    refine h2.trans ?_
    dsimp only [target]
    rw [div_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hpow : L ^ 2 * L ^ (A_eff + 5) = L ^ (A_eff + 7) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left h1 hNpos.le
    linarith [show 8 * L ^ 2 * N * (L ^ (A_eff + 5) * 16) = N * (128 * L ^ (A_eff + 7)) by rw [← hpow]; ring]
  -- Shared log-power helpers
  have h4L2_At : 4 * L ^ 2 * N / L ^ A_t ≤ target / 16 := by
    dsimp only [target]
    rw [div_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos A_t) (by positivity)]
    have hpow : L ^ 2 * L ^ (A_eff + 5) = L ^ (A_eff + 7) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]; congr 1; ring
    have h64 : 64 * L ^ (A_eff + 7) ≤ L ^ A_t := by
      have heq : L ^ A_t = L ^ (8 : ℝ) * L ^ (A_eff + 7) := by
        rw [← Real.rpow_add hLpos]; congr 1; rw [hAt_eq]; ring
      rw [heq]
      have hL8 : (64 : ℝ) ≤ L ^ (8 : ℝ) :=
        (by linarith : (64 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
      exact mul_le_mul_of_nonneg_right hL8 (by positivity)
    have hmul := mul_le_mul_of_nonneg_left h64 hNpos.le
    linarith [show 4 * L ^ 2 * N * (L ^ (A_eff + 5) * 16) = N * (64 * L ^ (A_eff + 7)) by rw [← hpow]; ring]
  have h4L3_At : 4 * L ^ 3 * N / L ^ A_t ≤ target / 16 := by
    dsimp only [target]
    rw [div_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos A_t) (by positivity)]
    have hpow : L ^ 3 * L ^ (A_eff + 5) = L ^ (A_eff + 8) := by
      rw [← Real.rpow_natCast L 3, ← Real.rpow_add hLpos]; congr 1; ring
    have h64 : 64 * L ^ (A_eff + 8) ≤ L ^ A_t := by
      have heq : L ^ A_t = L ^ (7 : ℝ) * L ^ (A_eff + 8) := by
        rw [← Real.rpow_add hLpos]; congr 1; rw [hAt_eq]; ring
      rw [heq]
      have hL7 : (64 : ℝ) ≤ L ^ (7 : ℝ) :=
        (by linarith : (64 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
      exact mul_le_mul_of_nonneg_right hL7 (by positivity)
    have hmul := mul_le_mul_of_nonneg_left h64 hNpos.le
    linarith [show 4 * L ^ 3 * N * (L ^ (A_eff + 5) * 16) = N * (64 * L ^ (A_eff + 8)) by rw [← hpow]; ring]
  -- Bound Term 1 ≤ target / 8
  have hT1_le : 2 * L * (N * (1 + logW) / L ^ A_t + W * N85) ≤ target / 8 := by
    have hpart1 : 2 * L * (N * (1 + logW) / L ^ A_t) ≤ target / 16 := by
      have h1 : 1 + logW ≤ 2 * L := by linarith
      have h2 : 2 * L * (N * (1 + logW) / L ^ A_t) ≤ 4 * L ^ 2 * N / L ^ A_t := by
        have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 hNpos.le) (Real.rpow_pos_of_pos hLpos A_t).le) (by positivity : (0 : ℝ) ≤ 2 * L)
        linarith [show 2 * L * (N * (2 * L) / L ^ A_t) = 4 * L ^ 2 * N / L ^ A_t by ring]
      exact h2.trans h4L2_At
    have hpart2 : 2 * L * (W * N85) ≤ target / 16 := by
      have h1 : W ≤ W * W * K := by nlinarith
      have hle : 2 * L * (W * N85) ≤ (2 * W) * W * K * L * N85 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * L)) hN85_nn
        linarith [show 2 * L * (W * W * K) * N85 = (2 * W) * W * K * L * N85 by ring]
      exact hle.trans hN85_small
    linarith [show 2 * L * (N * (1 + logW) / L ^ A_t + W * N85) =
      2 * L * (N * (1 + logW) / L ^ A_t) + 2 * L * (W * N85) by ring]
  -- Bound Term 2 ≤ target / 8
  have hT2_le : logW * (N * (1 + logW) ^ 2 / L ^ A_t + W ^ 2 * N85) ≤ target / 8 := by
    have hpart1 : L * (N * (1 + L) ^ 2 / L ^ A_t) ≤ target / 16 := by
      have h1 : (1 + L) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
      have h2 : L * (N * (1 + L) ^ 2 / L ^ A_t) ≤ 4 * L ^ 3 * N / L ^ A_t := by
        have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 hNpos.le) (Real.rpow_pos_of_pos hLpos A_t).le) hLpos.le
        linarith [show L * (N * (4 * L ^ 2) / L ^ A_t) = 4 * L ^ 3 * N / L ^ A_t by ring]
      exact h2.trans h4L3_At
    have hpart2 : L * (W ^ 2 * N85) ≤ target / 16 := by
      have h1 : W ^ 2 ≤ (2 * W) * W * K := by nlinarith
      have hle : L * (W ^ 2 * N85) ≤ (2 * W) * W * K * L * N85 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hLpos.le) hN85_nn
        linarith [show L * ((2 * W) * W * K) * N85 = (2 * W) * W * K * L * N85 by ring]
      exact hle.trans hN85_small
    have hmono : logW * (N * (1 + logW) ^ 2 / L ^ A_t + W ^ 2 * N85) ≤
        L * (N * (1 + L) ^ 2 / L ^ A_t + W ^ 2 * N85) := by
      refine mul_le_mul hlogW_le_L ?_ (by positivity) hLpos.le
      exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) 2) hNpos.le) (Real.rpow_pos_of_pos hLpos A_t).le) le_rfl
    linarith [hmono, hpart1, hpart2,
      show L * (N * (1 + L) ^ 2 / L ^ A_t + W ^ 2 * N85) =
        L * (N * (1 + L) ^ 2 / L ^ A_t) + L * (W ^ 2 * N85) by ring]
  -- Bound Term 3a: Boundary strip ≤ target / 8
  have h3a_1 : 9 * L * N * κ ^ 2 * K ≤ target / 16 := by
    have hκK : κ ^ 2 * K ≤ 4 * L ^ (1 - A_box) := by
      have hκ2 : κ ^ 2 = L ^ (-2 * A_box) := by
        rw [hκ_eq, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_neg hLpos.le]
        congr 1; ring
      rw [hκ2]
      calc L ^ (-2 * A_box) * K
          ≤ L ^ (-2 * A_box) * (4 * L ^ (A_box + 1)) := mul_le_mul_of_nonneg_left hK_le (by positivity)
        _ = 4 * (L ^ (-2 * A_box) * L ^ (A_box + 1)) := by ring
        _ = 4 * L ^ (1 - A_box) := by rw [← Real.rpow_add hLpos]; congr 2; ring
    have h1 : 9 * L * N * (κ ^ 2 * K) ≤ 36 * N * L ^ (2 - A_box) := by
      calc _ ≤ 9 * L * N * (4 * L ^ (1 - A_box)) := mul_le_mul_of_nonneg_left hκK (by positivity)
        _ = 36 * N * (L * L ^ (1 - A_box)) := by ring
        _ = 36 * N * L ^ (2 - A_box) := by
            conv_lhs => arg 2; arg 1; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hLpos]; congr 2; ring
    have h2 : 36 * N * L ^ (2 - A_box) ≤ target / 16 := by
      dsimp only [target]
      rw [div_div, le_div_iff₀ (by positivity)]
      have hpow : L ^ (2 - A_box) * L ^ (A_eff + 5) = L ^ (-8 : ℝ) := by
        rw [← Real.rpow_add hLpos]; congr 1; rw [hAbox_eq]; ring
      have h576 : 576 * L ^ (-8 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
        exact (by linarith : (576 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
      have hmul := mul_le_mul_of_nonneg_left h576 hNpos.le
      linarith [show 36 * N * L ^ (2 - A_box) * (L ^ (A_eff + 5) * 16) =
        N * (576 * L ^ (-8 : ℝ)) by rw [← hpow]; ring]
    linarith [show 9 * L * N * κ ^ 2 * K = 9 * L * N * (κ ^ 2 * K) by ring]
  have h3a_2 : 4 * L * N / W ≤ target / 16 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith only [hL1] : 4 * L ≤ 4 * L ^ 2) hNpos.le) hWpos.le).trans hNW_small
  -- Bound Term 3b: Interior dyadic boxes ≤ 3 * target / 16
  have hKL2 : K * (2 * L) ≤ 8 * L ^ (A_box + 2) := by
    calc K * (2 * L) ≤ (4 * L ^ (A_box + 1)) * (2 * L) := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = 8 * (L ^ (A_box + 1) * L) := by ring
      _ = 8 * L ^ (A_box + 2) := by
          conv_lhs => arg 2; arg 2; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos]; congr 2; ring
  have h3b_1 : K * (2 * L) * (6 * fl * (3 : ℝ) ^ k * N * L ^ (-A_pos / 2)) ≤ target / 16 := by
    have h1 : K * (2 * L) * (6 * fl * (3 : ℝ) ^ k * N * L ^ (-A_pos / 2)) ≤
        144 * (3 : ℝ) ^ k * N * L ^ (A_box + 3 - A_pos / 2) := by
      have hmul : K * (2 * L) * (6 * fl) ≤ 144 * L ^ (A_box + 3) := by
        have h := mul_le_mul hKL2 (mul_le_mul_of_nonneg_left hfl_le (by norm_num : (0 : ℝ) ≤ 6)) (by positivity) (by positivity)
        have hpow : L ^ (A_box + 2) * L = L ^ (A_box + 3) := by
          conv_lhs => arg 2; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos]; congr 1; ring
        linarith [show 8 * L ^ (A_box + 2) * (6 * (3 * L)) = 144 * L ^ (A_box + 3) by rw [← hpow]; ring]
      have h2 := mul_le_mul_of_nonneg_right hmul (show (0 : ℝ) ≤ (3 : ℝ) ^ k * N * L ^ (-A_pos / 2) by positivity)
      have hpow2 : L ^ (A_box + 3) * L ^ (-A_pos / 2) = L ^ (A_box + 3 - A_pos / 2) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      linarith [show 144 * L ^ (A_box + 3) * ((3 : ℝ) ^ k * N * L ^ (-A_pos / 2)) =
        144 * (3 : ℝ) ^ k * N * L ^ (A_box + 3 - A_pos / 2) by rw [← hpow2]; ring]
    refine h1.trans ?_
    dsimp only [target]
    rw [div_div, le_div_iff₀ (by positivity)]
    have hpow : L ^ (A_box + 3 - A_pos / 2) * L ^ (A_eff + 5) = L ^ (-12 : ℝ) := by
      rw [← Real.rpow_add hLpos]; congr 1; rw [hApos_eq]; ring
    have hsmall : (144 * 16 * (3 : ℝ) ^ k) * L ^ (-12 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
      calc 144 * 16 * (3 : ℝ) ^ k ≤ 4000 * (3 : ℝ) ^ k := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k]
        _ ≤ L := hL_3k
        _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hsmall hNpos.le
    linarith [show 144 * (3 : ℝ) ^ k * N * L ^ (A_box + 3 - A_pos / 2) * (L ^ (A_eff + 5) * 16) =
      N * ((144 * 16 * (3 : ℝ) ^ k) * L ^ (-12 : ℝ)) by rw [← hpow]; ring]
  have h3b_2 : K * (2 * L) * (8 * (k : ℝ) * L * N / Real.exp (L ^ (ε / 8))) ≤ target / 16 := by
    have h1 : K * (2 * L) * (8 * (k : ℝ) * L) * (16 * L ^ (A_eff + 5)) ≤ Real.exp (L ^ (ε / 8)) := by
      have h2 : K * (2 * L) * (8 * (k : ℝ) * L) * (16 * L ^ (A_eff + 5)) ≤
          (1024 * (k : ℝ) + 16) * L ^ (A_box + A_eff + 12) := by
        have hKL : K * (2 * L) * L * L ^ (A_eff + 5) ≤ 8 * L ^ (A_box + A_eff + 12) := by
          have h3 := mul_le_mul_of_nonneg_right hKL2 (show (0 : ℝ) ≤ L * L ^ (A_eff + 5) by positivity)
          have hpow : L ^ (A_box + 2) * (L * L ^ (A_eff + 5)) = L ^ (A_box + A_eff + 8) := by
            rw [← mul_assoc]
            conv_lhs => arg 1; arg 2; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
          have h4 : L ^ (A_box + A_eff + 8) ≤ L ^ (A_box + A_eff + 12) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          linarith [show 8 * L ^ (A_box + 2) * (L * L ^ (A_eff + 5)) = 8 * L ^ (A_box + A_eff + 8) by rw [← hpow]; ring]
        have := mul_le_mul_of_nonneg_left hKL (show (0 : ℝ) ≤ 128 * (k : ℝ) by positivity)
        linarith [Real.rpow_nonneg hLpos.le (A_box + A_eff + 12),
          show 128 * (k : ℝ) * (K * (2 * L) * L * L ^ (A_eff + 5)) =
            K * (2 * L) * (8 * (k : ℝ) * L) * (16 * L ^ (A_eff + 5)) by ring,
          show 128 * (k : ℝ) * (8 * L ^ (A_box + A_eff + 12)) =
            1024 * (k : ℝ) * L ^ (A_box + A_eff + 12) by ring]
      exact h2.trans hexp_eps8
    dsimp only [target]
    rw [mul_div_assoc', div_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h1 hNpos.le
    linarith [show K * (2 * L) * (8 * (k : ℝ) * L * N) * (L ^ (A_eff + 5) * 16) =
      N * (K * (2 * L) * (8 * (k : ℝ) * L) * (16 * L ^ (A_eff + 5))) by ring]
  have h3b_3 : K * (2 * L) * (N * L ^ (1 - A_pos - 5)) ≤ target / 16 := by
    have h1 : K * (2 * L) * (N * L ^ (1 - A_pos - 5)) ≤
        8 * N * L ^ (A_box + 2 + (1 - A_pos - 5)) := by
      have := mul_le_mul_of_nonneg_right hKL2 (show (0 : ℝ) ≤ N * L ^ (1 - A_pos - 5) by positivity)
      have hpow : L ^ (A_box + 2) * L ^ (1 - A_pos - 5) = L ^ (A_box + 2 + (1 - A_pos - 5)) :=
        (Real.rpow_add hLpos _ _).symm
      linarith [show 8 * L ^ (A_box + 2) * (N * L ^ (1 - A_pos - 5)) =
        8 * N * L ^ (A_box + 2 + (1 - A_pos - 5)) by rw [← hpow]; ring]
    refine h1.trans ?_
    dsimp only [target]
    rw [div_div, le_div_iff₀ (by positivity)]
    have hpow : L ^ (A_box + 2 + (1 - A_pos - 5)) * L ^ (A_eff + 5) = L ^ (-(A_box + A_eff + 37)) := by
      rw [← Real.rpow_add hLpos]; congr 1; rw [hApos_eq]; ring
    have hsmall : 128 * L ^ (-(A_box + A_eff + 37)) ≤ 1 := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
      exact (by linarith : (128 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)))
    have hmul := mul_le_mul_of_nonneg_left hsmall hNpos.le
    linarith [show 8 * N * L ^ (A_box + 2 + (1 - A_pos - 5)) * (L ^ (A_eff + 5) * 16) =
      N * (128 * L ^ (-(A_box + A_eff + 37))) by rw [← hpow]; ring]
  -- Bound Term 3c: Odd singletons ≤ target / 16
  have h3c : 2 * L ^ 2 * N / W ≤ target / 16 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith only [hL1] : 2 * L ^ 2 ≤ 4 * L ^ 2) hNpos.le) hWpos.le).trans hNW_small
  -- Bound Term 3d: Bottom remainder ≤ target / 4
  have h3d_1 : 2 * L * (N * (1 + L) / L ^ A_t) ≤ target / 16 := by
    have h1 : 1 + L ≤ 2 * L := by linarith
    have h2 : 2 * L * (N * (1 + L) / L ^ A_t) ≤ 4 * L ^ 2 * N / L ^ A_t := by
      have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 hNpos.le) (Real.rpow_pos_of_pos hLpos A_t).le) (by positivity : (0 : ℝ) ≤ 2 * L)
      linarith [show 2 * L * (N * (2 * L) / L ^ A_t) = 4 * L ^ 2 * N / L ^ A_t by ring]
    exact h2.trans h4L2_At
  have h3d_2 : 2 * L * ((2 * W) * K * N85) ≤ target / 8 := by
    have h1 : 2 * W ≤ (2 * W) * W := by nlinarith
    have hle : 2 * L * ((2 * W) * K * N85) ≤ 2 * ((2 * W) * W * K * L * N85) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * L))
        (show (0 : ℝ) ≤ K * N85 by positivity)
      linarith [show 2 * L * (2 * W) * (K * N85) = 2 * L * ((2 * W) * K * N85) by ring,
        show 2 * L * ((2 * W) * W) * (K * N85) = 2 * ((2 * W) * W * K * L * N85) by ring]
    linarith [hle, hN85_small]
  have h3d_3 : L * (N * (1 + L) ^ 2 / L ^ A_t) ≤ target / 16 := by
    have h1 : (1 + L) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
    have h2 : L * (N * (1 + L) ^ 2 / L ^ A_t) ≤ 4 * L ^ 3 * N / L ^ A_t := by
      have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 hNpos.le) (Real.rpow_pos_of_pos hLpos A_t).le) hLpos.le
      linarith [show L * (N * (4 * L ^ 2) / L ^ A_t) = 4 * L ^ 3 * N / L ^ A_t by ring]
    exact h2.trans h4L3_At
  have h3d_4 : L * ((2 * W) * W * K * N85) ≤ target / 16 := by
    linarith [hN85_small, show L * ((2 * W) * W * K * N85) = (2 * W) * W * K * L * N85 by ring]
  -- Sum all pieces: 1/8 + 1/8 + 11/16 = 15/16 ≤ 1
  linarith only [htarget_nn, hT1_le, hT2_le, h3a_1, h3a_2, h3b_1, h3b_2, h3b_3, h3c, h3d_1, h3d_2, h3d_3, h3d_4,
    show K * (2 * L) *
      (6 * fl * (3 : ℝ) ^ k * N * L ^ (-A_pos / 2) +
       8 * (k : ℝ) * L * N / Real.exp (L ^ (ε / 8)) +
       N * L ^ (1 - A_pos - 5)) =
      K * (2 * L) * (6 * fl * (3 : ℝ) ^ k * N * L ^ (-A_pos / 2)) +
      K * (2 * L) * (8 * (k : ℝ) * L * N / Real.exp (L ^ (ε / 8))) +
      K * (2 * L) * (N * L ^ (1 - A_pos - 5)) by ring,
    show 2 * L * (N * (1 + L) / L ^ A_t + (2 * W) * K * N85) =
      2 * L * (N * (1 + L) / L ^ A_t) + 2 * L * ((2 * W) * K * N85) by ring,
    show L * (N * (1 + L) ^ 2 / L ^ A_t + (2 * W) * W * K * N85) =
      L * (N * (1 + L) ^ 2 / L ^ A_t) + L * ((2 * W) * W * K * N85) by ring]

set_option maxHeartbeats 1600000 in
/-- Main theorem of this module: unified GRH log-power cancellation for both `moebius` and
`liouville` on typical shifted `z`-rough coprime von Mangoldt sums. -/
theorem typical_vonMangoldt_bound
    {ε A : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 1 ≤ A) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let L : ℝ := Real.log (N : ℝ)
      let B : ℕ := ChowlaPoolTypeI.poolB ε N
      let z : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
      let W : ℕ := ⌊(N : ℝ) ^ (1 / 40 : ℝ)⌋₊
      let typ : ℕ → Prop := fun v =>
        3 * k ≤ ((Finset.range B).filter (fun j => ChowlaPoolTypeI.hitH ε N j v)).card
      ∀ isLiou : Bool,
        |∑ n ∈ (Finset.Ioo W N).filter (fun n => n.Coprime N ∧ ChowlaCore.isRough z n ∧ typ (N - n)),
          ArithmeticFunction.vonMangoldt n * (targetFn isLiou (N - n) : ℝ)| ≤
          (N : ℝ) / L ^ A := by
  -- Step 0: Derive GRH (GoldbachQuasiRh.q7f (1 / 2)) from Main
  have hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := fun Q _ χ s _ hpos hlt hzero =>
    (LFunction_eq_zero_re Q χ s hpos hlt hzero).le
  -- Step 1: Non-circular exponent hierarchy
  let A_eff : ℝ := max A 10
  have hA_le : A ≤ A_eff := le_max_left _ _
  have hAeff10 : 10 ≤ A_eff := le_max_right _ _
  let A_box : ℝ := A_eff + 15
  let A_pos : ℝ := 2 * (A_box + A_eff + 20)
  let A_t : ℝ := A_eff + 15
  -- Step 2: Instantiate minor arc (obtains k, A0, H_min), major arc, Type I (both), Mertens
  obtain ⟨k, hk1, A0, hA0, H_min, hHmin100, hMin_all⟩ :=
    ChowlaMinor.minor_arc_chowla_bound (ε := ε) (A_pos := A_pos) (C_alpha := 1) (C_beta := 1)
      hε0 hε1 (by dsimp [A_pos, A_box]; linarith) (by norm_num) (by norm_num)
  obtain ⟨H_maj, hHmaj100, hMaj_all⟩ :=
    ChowlaMajor.major_arc_chowla_bound hGRH (ε := ε) (A0 := A0) (C_beta := 1) (A_maj := A_pos)
      hε0 hε1 hA0 (by norm_num) (by dsimp [A_pos, A_box]; linarith) hk1
  obtain ⟨H_tIm, hHtIm100, hTypeI_m⟩ :=
    unified_typeI_phiJ_bound false hGRH (ε := ε) (A_t := A_t) hε0 hε1 (by dsimp [A_t]; linarith) k
  obtain ⟨H_tIl, hHtIl100, hTypeI_l⟩ :=
    unified_typeI_phiJ_bound true hGRH (ε := ε) (A_t := A_t) hε0 hε1 (by dsimp [A_t]; linarith) k
  obtain ⟨H_m, hHm16, hMertens_all⟩ := ChowlaPoolTypeI.poolH_mertens hGRH hε0
  -- Step 3: Exponential-beats-polynomial thresholds for L = log N
  obtain ⟨L_e1, _, hLe1⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 1024 * (k : ℝ) + 16) (α := A_box + A_eff + 12) (c := 1) (β := ε / 8)
    (by positivity) (by norm_num) (by positivity)
  obtain ⟨L_e2, _, hLe2⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 1024) (α := A_box + A_eff + 12) (c := 1 / 40) (β := 1)
    (by positivity) (by norm_num) (by norm_num)
  obtain ⟨L_e3, _, hLe3⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := (2 : ℝ) ^ (3 * k)) (α := ((3 * k : ℕ) : ℝ)) (c := 1) (β := 1)
    (by positivity) (by norm_num) (by norm_num)
  let L_c : ℝ := max (max 10000 ((400 + 4 * (k : ℝ)) ^ 2)) (max (4000 * (3 : ℝ) ^ k) (Real.exp L_e3))
  let L₀ : ℝ := max (max L_e1 L_e2) (max L_c ((4 : ℝ) ^ (8 / ε)))
  let N₀ : ℕ := max (max (max H_min H_maj) (max H_tIm H_tIl)) (max H_m (⌈Real.exp L₀⌉₊ + 1))
  refine ⟨k, hk1, N₀, ?_, ?_⟩
  · exact le_trans hHmin100 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  intro N hN
  dsimp only
  set L : ℝ := Real.log (N : ℝ)
  set B : ℕ := ChowlaPoolTypeI.poolB ε N
  set z : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
  set W : ℕ := ⌊(N : ℝ) ^ (1 / 40 : ℝ)⌋₊
  set typ : ℕ → Prop := fun v =>
    3 * k ≤ ((Finset.range B).filter (fun j => ChowlaPoolTypeI.hitH ε N j v)).card
  have hN_min : H_min ≤ N := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hN
  have hN_maj : H_maj ≤ N := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hN
  have hN_tIm : H_tIm ≤ N := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hN
  have hN_tIl : H_tIl ≤ N := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hN
  have hN_m : H_m ≤ N := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hN
  have hN100 : 100 ≤ N := hHmin100.trans hN_min
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp L₀⌉₊ ≤ N by
        have := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hN; omega))
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp L₀).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos L₀) h1
  have hL_e1 : L_e1 ≤ L := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hL_ge
  have hL_e2 : L_e2 ≤ L := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hL_ge
  have hL_c : L_c ≤ L := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL_ge
  have hL10000 : 10000 ≤ L := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hL_c
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL_eps8 : 4 ≤ L ^ (ε / 8) := by
    have h1 : (4 : ℝ) ^ (8 / ε) ≤ L := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL_ge
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ ε / 8 by positivity)
    rw [← Real.rpow_mul (by norm_num), show (8 / ε) * (ε / 8) = 1 by field_simp [hε0.ne'],
      Real.rpow_one] at h2
    exact h2
  have hL_sqrt : 400 + 4 * (k : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
    have h1 : (400 + 4 * (k : ℝ)) ^ 2 ≤ L := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hL_c
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have hL_3k : 4000 * (3 : ℝ) ^ k ≤ L := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL_c
  have hN_eq_exp : (N : ℝ) = Real.exp L := (Real.exp_log hNpos).symm
  have hexp_1_40 : 1024 * L ^ (A_box + A_eff + 12) ≤ Real.exp (L / 40) := by
    have h := hLe2 L hL_e2
    rw [Real.rpow_one] at h
    simpa only [show (1 / 40 : ℝ) * L = L / 40 by ring] using h
  have hexp_eps8 : (1024 * (k : ℝ) + 16) * L ^ (A_box + A_eff + 12) ≤ Real.exp (L ^ (ε / 8)) := by
    have h := hLe1 L hL_e1
    rwa [one_mul] at h
  have hW_rpow : (N : ℝ) ^ (1 / 40 : ℝ) = Real.exp (L / 40) := by
    rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
  have hW_ge_half : Real.exp (L / 40) / 2 ≤ (W : ℝ) := by
    have hfl : Real.exp (L / 40) - 1 < (W : ℝ) := by
      rw [← hW_rpow]; linarith [Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 40 : ℝ))]
    have h10 : 10 ≤ Real.exp (L / 40) := by
      have hLpow : (1 : ℝ) ≤ L ^ (A_box + A_eff + 12) :=
        Real.one_le_rpow hL1 (by dsimp [A_box]; linarith)
      linarith
    linarith
  have hW4 : 4 ≤ W := by
    have hLpow : (1 : ℝ) ≤ L ^ (A_box + A_eff + 12) :=
      Real.one_le_rpow hL1 (by dsimp [A_box]; linarith)
    have : (4 : ℝ) ≤ (W : ℝ) := by linarith
    exact_mod_cast this
  have hW_le_rpow : (W : ℝ) ≤ Real.exp (L / 40) := by
    rw [← hW_rpow]; exact Nat.floor_le (by positivity)
  have h2W_le_N : 2 * W ≤ N := by
    have h1 : 2 * Real.exp (L / 40) ≤ Real.exp L := by
      have h2 : (2 : ℝ) ≤ Real.exp (39 / 40 * L) := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact this.trans (Real.exp_le_exp.mpr (by linarith))
      calc 2 * Real.exp (L / 40) ≤ Real.exp (39 / 40 * L) * Real.exp (L / 40) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
        _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
    have : (2 * W : ℝ) ≤ (N : ℝ) := by rw [hN_eq_exp]; linarith
    exact_mod_cast this
  have hW_ge_50 : (N : ℝ) ^ (1 / 50 : ℝ) ≤ (W : ℝ) := by
    have h1 : (N : ℝ) ^ (1 / 50 : ℝ) = Real.exp (L / 50) := by
      rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
    rw [h1]
    have h2 : 2 * Real.exp (L / 50) ≤ Real.exp (L / 40) := by
      have h3 : (2 : ℝ) ≤ Real.exp (L / 200) := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact this.trans (Real.exp_le_exp.mpr (by linarith))
      calc 2 * Real.exp (L / 50) ≤ Real.exp (L / 200) * Real.exp (L / 50) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
        _ = Real.exp (L / 40) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have h2W2_le : ((2 * W * W : ℕ) : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) := by
    have h1 : (N : ℝ) ^ (3 / 50 : ℝ) = Real.exp (3 / 50 * L) := by
      rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
    rw [h1]
    push_cast
    have h2 : (2 : ℝ) ≤ Real.exp (L / 100) := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact this.trans (Real.exp_le_exp.mpr (by linarith))
    calc 2 * (W : ℝ) * (W : ℝ)
        ≤ Real.exp (L / 100) * Real.exp (L / 40) * Real.exp (L / 40) := by
          have hsq : (W : ℝ) * (W : ℝ) ≤ Real.exp (L / 40) * Real.exp (L / 40) :=
            mul_le_mul hW_le_rpow hW_le_rpow (Nat.cast_nonneg W) (Real.exp_nonneg _)
          have := mul_le_mul h2 hsq (by positivity) (Real.exp_nonneg _)
          linarith
      _ = Real.exp (3 / 50 * L) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hW_le_3_50 : (W : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) := by
    have : (W : ℝ) ≤ ((2 * W * W : ℕ) : ℝ) := by exact_mod_cast (show W ≤ 2 * W * W by nlinarith only [hW4])
    exact this.trans h2W2_le
  have hW2_le_3_50 : ((W * W : ℕ) : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) := by
    have : ((W * W : ℕ) : ℝ) ≤ ((2 * W * W : ℕ) : ℝ) := by exact_mod_cast (show W * W ≤ 2 * W * W by nlinarith only [hW4])
    exact this.trans h2W2_le
  set κ : ℝ := 1 / L ^ A_box
  set K : ℕ := ⌈L / Real.log (1 + κ)⌉₊ + 1
  have hκ0 : 0 < κ := by dsimp [κ]; positivity
  have hκ_le_1 : κ ≤ 1 := by
    dsimp [κ]; rw [div_le_one (Real.rpow_pos_of_pos hLpos _)]
    exact Real.one_le_rpow hL1 (by dsimp [A_box]; linarith)
  have hκW : 2 / (W : ℝ) ≤ κ := by
    dsimp only [κ]
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Real.rpow_pos_of_pos hLpos _), one_mul]
    have h1 : 4 * L ^ A_box ≤ Real.exp (L / 40) := by
      have h2 : L ^ A_box ≤ L ^ (A_box + A_eff + 12) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      linarith
    linarith
  have hK_le : (K : ℝ) ≤ 4 * L ^ (A_box + 1) := by
    have hlog_ge : κ / 2 ≤ Real.log (1 + κ) := by
      have h1 : 1 - (1 + κ)⁻¹ ≤ Real.log (1 + κ) := Real.one_sub_inv_le_log_of_pos (by linarith)
      have h2 : κ / 2 ≤ 1 - (1 + κ)⁻¹ := by
        have hpos : 0 < 1 + κ := by linarith
        rw [show 1 - (1 + κ)⁻¹ = κ / (1 + κ) by field_simp [hpos.ne']; ring]
        exact div_le_div_of_nonneg_left hκ0.le hpos (by linarith)
      exact h2.trans h1
    have hceil : (⌈L / Real.log (1 + κ)⌉₊ : ℝ) ≤ L / (κ / 2) + 1 := by
      have h1 : (⌈L / Real.log (1 + κ)⌉₊ : ℝ) < L / Real.log (1 + κ) + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hLpos.le (Real.log_nonneg (by linarith)))
      have h2 : L / Real.log (1 + κ) ≤ L / (κ / 2) :=
        div_le_div_of_nonneg_left hLpos.le (by positivity) hlog_ge
      linarith
    have hdiv_eq : L / (κ / 2) = 2 * L ^ (A_box + 1) := by
      dsimp only [κ]
      rw [div_div_eq_mul_div, one_div, div_inv_eq_mul, Real.rpow_add hLpos A_box 1, Real.rpow_one]
      ring
    have hL_ge2 : 2 ≤ L ^ (A_box + 1) := by
      calc (2 : ℝ) ≤ L := by linarith
        _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (A_box + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [A_box]; linarith)
    have hKcast : (K : ℝ) = (⌈L / Real.log (1 + κ)⌉₊ : ℝ) + 1 := by dsimp [K]; push_cast; ring
    linarith
  have hpMin4 : 4 ≤ Real.exp (L ^ (ε / 8)) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    exact h4.trans (Real.exp_le_exp.mpr (by linarith))
  have hJ_card_le_L : (((Finset.range B).powersetCard (3 * k)).card : ℝ) ≤ L := by
    rw [Finset.card_powersetCard, Finset.card_range]
    have hchoose : (B.choose (3 * k) : ℝ) ≤ (B : ℝ) ^ (3 * k) := by
      exact_mod_cast Nat.choose_le_pow B (3 * k)
    have hB_le : (B : ℝ) ≤ 2 * Real.log L := by
      unfold B ChowlaPoolTypeI.poolB
      have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
      have h2 := log_two_gt_half
      have h1 : (1 / 2 - ε / 4) * Real.log L / Real.log 2 ≤ 2 * Real.log L := by
        rw [div_le_iff₀ (by linarith only [h2])]; nlinarith only [hlogL, h2, hε0, hε1]
      exact (Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hlogL) (by linarith))).trans h1
    have hlogL_ge : L_e3 ≤ Real.log L := by
      have h1 : Real.exp L_e3 ≤ L := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL_c
      calc L_e3 = Real.log (Real.exp L_e3) := (Real.log_exp L_e3).symm
        _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) h1
    have h3 := hLe3 (Real.log L) hlogL_ge
    rw [one_mul, Real.rpow_one, Real.rpow_natCast, Real.exp_log hLpos] at h3
    calc (B.choose (3 * k) : ℝ) ≤ (B : ℝ) ^ (3 * k) := hchoose
      _ ≤ (2 * Real.log L) ^ (3 * k) := pow_le_pow_left₀ (Nat.cast_nonneg B) hB_le (3 * k)
      _ = (2 : ℝ) ^ (3 * k) * (Real.log L) ^ (3 * k) := mul_pow _ _ _
      _ ≤ L := h3
  -- Precompute pure-real assembly bound (independent of isLiou and J)
  have hlogW_le_L : Real.log (W : ℝ) ≤ L :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : W ≤ N))
  have hW_ge1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (show 1 ≤ W by omega)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by dsimp [K]; omega)
  have hComb := vaughan_bounds_combine
    (N := (N : ℝ)) (L := L) (W := (W : ℝ)) (K := (K : ℝ)) (κ := κ)
    (A_eff := A_eff) (A_box := A_box) (A_pos := A_pos) (A_t := A_t) (ε := ε)
    (fl := ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ)) (logW := Real.log (W : ℝ)) (N85 := (N : ℝ) ^ (85 / 100 : ℝ))
    (k := k) hAeff10 rfl rfl rfl hNpos hL10000 hW_ge1 hK_ge1 rfl hN_eq_exp
    hW_le_rpow hW_ge_half hK_le hL_3k (Real.log_nonneg hW_ge1) hlogW_le_L
    (Nat.cast_nonneg _) (by push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * L)])
    (by rw [Real.rpow_def_of_pos hNpos]; congr 1; ring) hexp_1_40 hexp_eps8
  -- Step 4: Prove for both isLiou = false (moebius) and isLiou = true (liouville)
  intro isLiou
  set S_tot := (Finset.Ioo W N).filter (fun n => n.Coprime N ∧ ChowlaCore.isRough z n ∧ typ (N - n))
  set S_base := (Finset.Ioo W N).filter (fun n => n.Coprime N ∧ ChowlaCore.isRough z n)
  have hpart_J :
      (∑ n ∈ S_tot, ArithmeticFunction.vonMangoldt n * (targetFn isLiou (N - n) : ℝ)) =
      ∑ J ∈ (Finset.range B).powersetCard (3 * k),
        ∑ n ∈ S_base, ArithmeticFunction.vonMangoldt n *
          (if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε N) J (N - n)
           then (targetFn isLiou (N - n) : ℝ) else 0) := by
    rw [Finset.sum_comm]
    have hfilt : S_tot = S_base.filter (fun n => typ (N - n)) := by
      ext n; simp [S_tot, S_base, and_assoc]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hex := ChowlaCore.exists_unique_phiJ B (3 * k) (by omega) (ChowlaPoolTypeI.hitH ε N) (N - n)
    by_cases ht : typ (N - n)
    · rw [if_pos ht]
      obtain ⟨J₀, hJ₀mem, hJ₀phi⟩ := hex.1.mp ht
      have huniq : ∀ J ∈ (Finset.range B).powersetCard (3 * k),
          (if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε N) J (N - n)
           then (targetFn isLiou (N - n) : ℝ) else 0) =
          if J = J₀ then (targetFn isLiou (N - n) : ℝ) else 0 := by
        intro J hJ
        by_cases hphi : ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε N) J (N - n)
        · have heq : J = J₀ := hex.2 J hJ J₀ hJ₀mem hphi hJ₀phi
          rw [if_pos hphi, if_pos heq]
        · have hne : J ≠ J₀ := fun heq => hphi (heq ▸ hJ₀phi)
          rw [if_neg hphi, if_neg hne]
      rw [← Finset.mul_sum, Finset.sum_congr rfl huniq, Finset.sum_ite_eq', if_pos hJ₀mem]
    · rw [if_neg ht]
      symm
      refine Finset.sum_eq_zero fun J hJ => ?_
      have hnot : ¬ ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε N) J (N - n) := fun hphi =>
        ht (hex.1.mpr ⟨J, hJ, hphi⟩)
      rw [if_neg hnot, mul_zero]
  have hper_J : ∀ J ∈ (Finset.range B).powersetCard (3 * k),
      |∑ n ∈ S_base, ArithmeticFunction.vonMangoldt n *
        (if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε N) J (N - n)
         then (targetFn isLiou (N - n) : ℝ) else 0)| ≤ (N : ℝ) / L ^ (A_eff + 5) := by
    intro J hJ
    rcases Finset.mem_powersetCard.mp hJ with ⟨hJsub, hJcard⟩
    have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
    set m_max := J.max' hJne
    set Avoid : Finset ℕ := (Finset.range m_max) \ J
    have hAvoid_sub : Avoid ⊆ Finset.range B := fun j hj => by
      have hlt : j < m_max := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
      have hmB : m_max < B := Finset.mem_range.mp (hJsub (Finset.max'_mem J hJne))
      exact Finset.mem_range.mpr (by omega)
    have hDisj : Disjoint J Avoid := Finset.disjoint_sdiff
    have hphi_iff : ∀ v : ℕ,
        ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε N) J v ↔
        ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε N j v) ∧
         (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j v)) := fun v => by
      unfold ChowlaCore.phiJ; constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun j hj => ?_⟩
        rcases Finset.mem_sdiff.mp hj with ⟨hjr, hjnot⟩
        exact h2 j ⟨m_max, Finset.max'_mem J hJne, Finset.mem_range.mp hjr⟩ hjnot
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun j ⟨m, hm, hjm⟩ hjnot => ?_⟩
        have hle : m ≤ m_max := Finset.le_max' J m hm
        exact h2 j (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hjnot⟩)
    let F_J_R : ℕ → ℝ := fun v =>
      if (∀ j ∈ J, ChowlaPoolTypeI.hitH ε N j v) ∧
         (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j v)
      then (targetFn isLiou v : ℝ) else 0
    have hcongr_phi :
        (∑ n ∈ S_base, ArithmeticFunction.vonMangoldt n *
          (if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε N) J (N - n)
           then (targetFn isLiou (N - n) : ℝ) else 0)) =
        ∑ n ∈ S_base, ArithmeticFunction.vonMangoldt n * F_J_R (N - n) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [F_J_R]
      rw [if_congr (hphi_iff (N - n)) rfl rfl]
    rw [hcongr_phi, vaughan_rough_sum_decomp (by omega) (by omega) F_J_R]
    have hTypeI_J : ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q.Coprime N → (q : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) →
        N₁ ≤ N₂ → q * N₂ < N →
        |∑ c ∈ Finset.Ioc N₁ N₂,
          if c.Coprime N ∧ ChowlaCore.isRough z c then F_J_R (N - q * c) else 0| ≤
          ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ) := by
      intro q N₁ N₂ hq hqN hq_le hN12 hqN2
      have hcongr :
          (∑ c ∈ Finset.Ioc N₁ N₂,
            if c.Coprime N ∧ ChowlaCore.isRough z c then F_J_R (N - q * c) else 0) =
          ∑ c ∈ Finset.Ioc N₁ N₂,
            if c.Coprime N ∧ ChowlaCore.isRough z c ∧
               ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε N j (N - q * c)) ∧
                (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j (N - q * c)))
            then (targetFn isLiou (N - q * c) : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun c _ => by dsimp only [F_J_R]; split_ifs <;> simp_all
      rw [hcongr]
      cases isLiou
      · exact hTypeI_m N hN_tIm J Avoid hJsub hJcard hAvoid_sub q N₁ N₂ hq hqN hq_le hN12 hqN2
      · exact hTypeI_l N hN_tIl J Avoid hJsub hJcard hAvoid_sub q N₁ N₂ hq hqN hq_le hN12 hqN2
    obtain ⟨P, lam, J_ram, _hJram_sub, hV_eq, hV_bd, hpool, hlam_lo, hsep, hcard_lam, hlam_p, hFac_all⟩ :=
      ChowlaLiouvilleTop.build_pool_data_of_3k hε0 hε1 (by omega) (dvd_refl N) hk1 J hJ (hMertens_all N hN_m)
    have hFac_liou := hFac_all ∅ (by simp) Avoid hDisj
    have hFac := unified_pool_factorization P J Avoid J_ram hFac_liou isLiou
    dsimp only at hFac
    let F_J : ℕ → ℂ := fun v =>
      if (∀ j ∈ J, ChowlaPoolTypeI.hitH ε N j v) ∧
         (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j v)
      then ((targetFn isLiou v : ℤ) : ℂ) else 0
    let F_q : ℕ → ℂ := fun q =>
      if (∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH ε N j q) ∧
         (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j q)
      then ((-1 : ℂ) ^ k) * ((targetFn isLiou q : ℤ) : ℂ) else 0
    have hp2_le_W : ∀ i : Fin k, ∀ p ∈ P.pool i, p ^ 2 ≤ W := fun i p hp => by
      have hpb := hpool i p hp
      have h1 : 2 * L ^ (1 / 2 - ε / 8) ≤ L / 100 := by
        have h200 : (200 : ℝ) ≤ L ^ (1 / 2 + ε / 8) := by
          calc (200 : ℝ) ≤ 400 + 4 * (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
            _ ≤ L ^ (1 / 2 : ℝ) := hL_sqrt
            _ ≤ L ^ (1 / 2 + ε / 8) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have hmul := mul_le_mul_of_nonneg_left h200 (Real.rpow_nonneg hLpos.le (1 / 2 - ε / 8))
        rw [← Real.rpow_add hLpos, show (1 / 2 - ε / 8) + (1 / 2 + ε / 8) = 1 by ring, Real.rpow_one] at hmul
        linarith
      have h2 : ((p ^ 2 : ℕ) : ℝ) ≤ (W : ℝ) := by
        push_cast
        have h100_50 : Real.exp (L / 100) ≤ (N : ℝ) ^ (1 / 50 : ℝ) := by
          rw [Real.rpow_def_of_pos hNpos]
          exact Real.exp_le_exp.mpr (by linarith)
        calc (p : ℝ) ^ 2 ≤ (Real.exp (L ^ (1 / 2 - ε / 8))) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg p) hpb.2.2 2
          _ = Real.exp (2 * L ^ (1 / 2 - ε / 8)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
          _ ≤ Real.exp (L / 100) := Real.exp_le_exp.mpr h1
          _ ≤ (N : ℝ) ^ (1 / 50 : ℝ) := h100_50
          _ ≤ (W : ℝ) := hW_ge_50
      exact_mod_cast h2
    have ha_lt : ∀ a ∈ ChowlaMinor.prodSet P, a < 2 ^ (⌊2 * L⌋₊ + 1) := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨tup, htup, rfl⟩
      have hmem := Fintype.mem_piFinset.mp htup
      have hprod_R : ((∏ i : Fin k, tup i : ℕ) : ℝ) ≤ Real.exp (L / 2) := by
        rw [Nat.cast_prod]
        have hle : ∏ i : Fin k, (tup i : ℝ) ≤ ∏ _i : Fin k, Real.exp (L ^ (1 / 2 - ε / 8)) :=
          Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hpool i (tup i) (hmem i)).2.2)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at hle
        refine hle.trans (Real.exp_le_exp.mpr ?_)
        have hk2 : 2 * (k : ℝ) ≤ L ^ (1 / 2 + ε / 8) := by
          calc 2 * (k : ℝ) ≤ 400 + 4 * (k : ℝ) := by linarith
            _ ≤ L ^ (1 / 2 : ℝ) := hL_sqrt
            _ ≤ L ^ (1 / 2 + ε / 8) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hk2 (Real.rpow_nonneg hLpos.le (1 / 2 - ε / 8))
        rw [← Real.rpow_add hLpos, show (1 / 2 - ε / 8) + (1 / 2 + ε / 8) = 1 by ring, Real.rpow_one] at hmul
        linarith
      have h2pow : Real.exp (L / 2) < ((2 ^ (⌊2 * L⌋₊ + 1) : ℕ) : ℝ) := by
        push_cast
        have hfl : 2 * L < ((⌊2 * L⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (2 * L)
        have h2 := log_two_gt_half
        calc Real.exp (L / 2) < Real.exp (((⌊2 * L⌋₊ + 1 : ℕ) : ℝ) * Real.log 2) := by
              refine Real.exp_lt_exp.mpr ?_; nlinarith only [hfl, h2, hLpos]
          _ = (2 : ℝ) ^ (⌊2 * L⌋₊ + 1) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      exact_mod_cast lt_of_le_of_lt hprod_R h2pow
    have hT1 := typeI_log_vaughan_bound (by omega) (by omega) hW_le_3_50 F_J_R hTypeI_J
    have hT2 := typeI_bilinear_vaughan_bound (by omega) (by omega) hW2_le_3_50 F_J_R hTypeI_J
    have hh_lo_N : (N : ℝ) * Real.exp (-(L ^ (3 / 5 : ℝ))) ≤ (N : ℝ) :=
      mul_le_of_le_one_right hNpos.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hLpos.le _)))
    have hT3 := typeII_vaughan_bound (ε := ε) (A0 := A0) (A_pos := A_pos) (A_t := A_t) (A_box := A_box)
      hε0 hN100 hW4 h2W_le_N hW_ge_50 h2W2_le (by dsimp [A_pos, A_box]; linarith)
      (by dsimp [A_box]; linarith) (by linarith) hκW rfl P hV_bd
      (fun i p hp => ⟨(hpool i p hp).1, (hpool i p hp).2.1, hp2_le_W i p hp⟩)
      hpMin4 ha_lt F_J_R F_J F_q
      (fun v => by dsimp only [F_J, F_J_R]; split_ifs <;> simp)
      (fun v => by dsimp only [F_J_R]; split_ifs; exact abs_targetFn_le_one isLiou v; simp)
      hFac.2.1 hFac.2.2.1 hFac.2.2.2 hTypeI_J
      (fun M N' β j hMW hNW hMN hβ_bd hβ_cop _ => by
        exact hMaj_all N N M N' P β j hN_maj (dvd_refl N) hh_lo_N (by omega) (by omega) hMN
          (hW_ge_50.trans (by exact_mod_cast hMW)) (hW_ge_50.trans (by exact_mod_cast hNW))
          hV_eq (fun i => (hV_bd i).1) hpool hβ_bd hβ_cop)
      (fun M N' β j hMW hNW hMN hMN_big hβ_bd hβ_cop _ => by
        refine hMin_all N N M N' P lam _ β j hN_min (dvd_refl N) hh_lo_N (by omega) (by omega)
          hMN_big (by omega) (hW_ge_50.trans (by exact_mod_cast hMW))
          (hW_ge_50.trans (by exact_mod_cast hNW)) hV_eq hV_bd hpool hlam_lo hsep hcard_lam hlam_p
          (fun m _ => by
            rw [norm_mul, norm_mul]
            have h1 : ‖if m.Coprime N then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
            have h2 : ‖((ArithmeticFunction.moebius m : ℤ) : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
            have h3 : ‖GoldbachQuasiRh.q25 z m‖ ≤ 1 := by unfold GoldbachQuasiRh.q25; split_ifs <;> simp
            exact (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
          (fun m _ hne => by
            have hcop : m.Coprime N := by by_contra hc; exact hne (by simp [hc])
            have hq : GoldbachQuasiRh.q25 z m ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
            unfold GoldbachQuasiRh.q25 at hq
            have hr : ∀ p ∈ m.primeFactors, z < p := by by_contra hnr; rw [if_neg hnr] at hq; exact hq rfl
            exact ⟨hcop, hr⟩)
          hβ_bd hβ_cop)
    dsimp only at hT1 hT2 hT3
    have htri : ∀ a b c : ℝ, |a - b + c| ≤ |a| + |b| + |c| := fun a b c =>
      (abs_add_le (a - b) c).trans (add_le_add (abs_sub a b) le_rfl)
    exact (htri _ _ _).trans ((add_le_add (add_le_add hT1 hT2) hT3).trans hComb)
  -- Step 5: Sum hper_J over J ∈ (range B).powersetCard (3 * k)
  rw [hpart_J]
  calc |∑ J ∈ (Finset.range B).powersetCard (3 * k),
          ∑ n ∈ S_base, ArithmeticFunction.vonMangoldt n *
            (if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε N) J (N - n)
             then (targetFn isLiou (N - n) : ℝ) else 0)|
      ≤ ∑ J ∈ (Finset.range B).powersetCard (3 * k),
          |∑ n ∈ S_base, ArithmeticFunction.vonMangoldt n *
            (if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε N) J (N - n)
             then (targetFn isLiou (N - n) : ℝ) else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _J ∈ (Finset.range B).powersetCard (3 * k), ((N : ℝ) / L ^ (A_eff + 5)) :=
        Finset.sum_le_sum hper_J
    _ = (((Finset.range B).powersetCard (3 * k)).card : ℝ) * ((N : ℝ) / L ^ (A_eff + 5)) := by simp
    _ ≤ L * ((N : ℝ) / L ^ (A_eff + 5)) :=
        mul_le_mul_of_nonneg_right hJ_card_le_L (by positivity)
    _ = (N : ℝ) / L ^ (A_eff + 4) := by
        have heq : L ^ (A_eff + 5) = L * L ^ (A_eff + 4) := by
          conv_rhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos]; congr 1; ring
        rw [heq]; field_simp [hLpos.ne', (Real.rpow_pos_of_pos hLpos (A_eff + 4)).ne']
    _ ≤ (N : ℝ) / L ^ A :=
        div_le_div_of_nonneg_left hNpos.le (Real.rpow_pos_of_pos hLpos A)
          (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))

end KcOmegaParityExceptionalIntervalV2.TypicalBound
