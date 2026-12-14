import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI2i
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI3

/-!
# Type I Dispersion Core (Part 2j): Parameter Calibration and Unconditional `X^(74/100)` Closure

Calibrates all polylog parameters in `fixedZ_normalized_master_le` to prove:
1. `fixedZJacobiCancellation : FixedZJacobiCancellationProp`,
2. `boxRoughCount_typeI_74`: unconditional Type I level-of-distribution bound at
   `D = floor(X^(74/100))` for `boxRoughCount X (floor ((log X)^30))`.
-/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-! ## Section 3: Parameter Calibration and Final Theorem `fixedZJacobiCancellation` -/

/-- Helper: for `x >= 2`, `x / 2 <= floor x <= x` as reals. -/
private lemma half_le_floor_cast {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (Nat.floor x : ℝ) ∧ (Nat.floor x : ℝ) ≤ x := by
  have h1 : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
  have h2 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
  exact ⟨by linarith, h2⟩

/-- Helper: for `1 <= A`, `1 <= B`, `(A / B : ℕ) <= A / B` in `ℝ`. -/
private lemma nat_div_cast_le_div (A B : ℕ) : ((A / B : ℕ) : ℝ) ≤ (A : ℝ) / (B : ℝ) := by
  by_cases hB : B = 0
  · subst hB; simp
  · rw [le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hB)]
    exact_mod_cast Nat.div_mul_le_self A B

/-- Helper: for `B <= A`, `(A : ℝ) / (2 * (B : ℝ)) <= ((A / B : ℕ) : ℝ)`. -/
private lemma half_div_le_nat_div_cast {A B : ℕ} (hB : 1 ≤ B) (hBA : B ≤ A) :
    (A : ℝ) / (2 * (B : ℝ)) ≤ ((A / B : ℕ) : ℝ) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hq1 : 1 ≤ A / B := Nat.div_pos hBA hB
  have hmod : A < (A / B + 1) * B := by
    have := Nat.lt_div_mul_add (a := A) (b := B) (by omega)
    nlinarith
  have hmodR : (A : ℝ) ≤ (((A / B : ℕ) : ℝ) + 1) * (B : ℝ) := by
    have : (A : ℝ) ≤ ((A / B + 1 : ℕ) : ℝ) * (B : ℝ) := by exact_mod_cast hmod.le
    push_cast at this; linarith
  have hq1R : (1 : ℝ) ≤ ((A / B : ℕ) : ℝ) := by exact_mod_cast hq1
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Helper: `log(y) + 1 <= y` for all `y >= 1`. -/
private lemma log_add_one_le_self {y : ℝ} (hy : 1 ≤ y) : Real.log y + 1 ≤ y := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < y)]

/-- Helper: `Nat.log 2 n + 1 <= 2 * Real.log (n + 1) + 2` for `n >= 1`. -/
private lemma nat_log2_add_one_le {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) + 2 := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1; push_cast at h1; exact h1
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnl_nn : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  have h2 : (Nat.log 2 n : ℝ) / 2 ≤ Real.log (n : ℝ) := by nlinarith
  push_cast; linarith

set_option maxHeartbeats 800000 in
/-- Extracted Regime C total bound (`Block 3`) keeping per-declaration heartbeats small. -/
private lemma fixedZ_block3_le
    (C_qls lx : ℝ) (H G₀ M L E_2 B_sq R_small L_sq : ℕ)
    (hC_pos : C_qls > 0) (hlx_ge10 : 10 ≤ lx) (hlx_pos : 0 < lx)
    (hlx_big : 10 ^ 15 * (C_qls + 1) ≤ lx)
    (hM_pos : (0 : ℝ) < (M : ℝ)) (hM100 : (10 ^ 25 : ℝ) ≤ (M : ℝ))
    (hL1 : 1 ≤ L) (hG₀_pos : 1 ≤ G₀) (hRs_pos : 1 ≤ R_small)
    (hH_hi : (H : ℝ) ≤ lx ^ 14) (hG₀_hi : (G₀ : ℝ) ≤ lx ^ 25)
    (hBsq_hi : (B_sq : ℝ) ≤ lx ^ 35) (hRs_hi : (R_small : ℝ) ≤ lx ^ 640)
    (hL_le : (L : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2))
    (hL_sq_le : (L : ℝ) ^ 2 ≤ 2 * (M : ℝ))
    (hLsq_hi : (L_sq : ℝ) ≤ 2 * (L : ℝ) / lx ^ 200)
    (hlogG_le : Real.log (G₀ : ℝ) + 1 ≤ lx)
    (hlogM_hi : Real.log (M : ℝ) ≤ lx)
    (hlog2M_nn : 0 ≤ Real.log (2 * (M : ℝ)) + 1)
    (hlog2M_le : Real.log (2 * (M : ℝ)) + 1 ≤ 2 * lx)
    (hemax_le : ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) ≤ 2 * lx)
    (h2emax_le : ((2 ^ (Nat.log 2 E_2) : ℕ) : ℝ) ≤ lx ^ 25)
    (hN_le : (gridCount L L_sq : ℝ) ≤ 8 * lx ^ 200)
    (hM14_poly : ∀ k : ℕ, k ≤ 5000 → 10 ^ 25 * (C_qls + 1) * lx ^ k ≤ (M : ℝ) ^ ((1 : ℝ) / 4))
    (hM_eq_34_14 : (M : ℝ) ^ ((3 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) = (M : ℝ))
    (hM_pow_mono : ∀ {a b : ℝ}, a ≤ b → (M : ℝ) ^ a ≤ (M : ℝ) ^ b) :
    16 * (M : ℝ) *
      (4 * (B_sq : ℝ) ^ 2 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (12 * Real.sqrt ((6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
          (Real.log (2 * (M : ℝ)) + 1) ^ 2 +
         18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) +
       8 * ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (B_sq : ℝ) ^ 2 * (R_small : ℝ) ^ 2 *
        (8 * (L : ℝ) * ((2 ^ (Nat.log 2 E_2 + 3) * G₀ * B_sq ^ 4 * R_small ^ 2 : ℕ) : ℝ) *
            ((Nat.sqrt (2 * L) + 1 : ℕ) : ℝ) +
         8 * (gridCount L L_sq : ℝ) *
            ((2 ^ (Nat.log 2 E_2 + 3) * G₀ * B_sq ^ 4 * R_small ^ 2 : ℕ) : ℝ) *
            ((R_small : ℝ) ^ 2) * (L : ℝ) *
            Real.sqrt (2 * (L : ℝ) * (R_small : ℝ)) *
            (Real.log (2 * (L : ℝ) * (R_small : ℝ)) + 1) ^ 3)) ≤
    (1 / 4) * ((M : ℝ) ^ 2 / lx ^ 10) := by
  have h4B2G : 4 * (B_sq : ℝ) ^ 2 * (Real.log (G₀ : ℝ) + 1) ^ 2 ≤ 4 * lx ^ 72 := by
    have h1 : (B_sq : ℝ) ^ 2 ≤ lx ^ 70 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hBsq_hi 2; linarith [show (lx ^ 35) ^ 2 = lx ^ 70 by ring]
    have hlogG_nn : 0 ≤ Real.log (G₀ : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG₀_pos
      linarith [Real.log_nonneg h1]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4))
      (pow_le_pow_left₀ hlogG_nn hlogG_le 2) (by positivity) (by positivity)
    linarith [show 4 * lx ^ 70 * lx ^ 2 = 4 * lx ^ 72 by ring]
  -- Part C1 (`PartA` + `PartB`)
  have hc1 : 4 * (B_sq : ℝ) ^ 2 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
      (12 * Real.sqrt ((6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 +
       18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) ≤
      (1 / 128) * ((M : ℝ) / lx ^ 10) := by
    have hsqrtA : Real.sqrt ((6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) ≤ 8 * (M : ℝ) / lx ^ 93 := by
      have hH42 : 6 * (H : ℝ) + 42 ≤ 8 * lx ^ 14 := by
        have : lx ≤ lx ^ 14 := le_self_pow₀ (by linarith) (by norm_num); linarith
      have hLLsq : (L : ℝ) * (L_sq : ℝ) ≤ 4 * (M : ℝ) / lx ^ 200 := by
        calc (L : ℝ) * (L_sq : ℝ) ≤ (L : ℝ) * (2 * (L : ℝ) / lx ^ 200) := mul_le_mul_of_nonneg_left hLsq_hi (Nat.cast_nonneg _)
          _ = 2 * (L : ℝ) ^ 2 / lx ^ 200 := by ring
          _ ≤ 2 * (2 * (M : ℝ)) / lx ^ 200 := div_le_div_of_nonneg_right (by linarith [hL_sq_le]) (by positivity)
          _ = 4 * (M : ℝ) / lx ^ 200 := by ring
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc (6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)
          = (6 * (H : ℝ) + 42) * ((L : ℝ) * (L_sq : ℝ)) * (M : ℝ) := by ring
        _ ≤ (8 * lx ^ 14) * (4 * (M : ℝ) / lx ^ 200) * (M : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hH42 hLLsq (by positivity) (by positivity)) hM_pos.le
        _ = 32 * (M : ℝ) ^ 2 / lx ^ 186 := by field_simp [hlx_pos.ne']; ring
        _ ≤ 64 * (M : ℝ) ^ 2 / lx ^ 186 := div_le_div_of_nonneg_right (by linarith only [sq_nonneg (M : ℝ), hM_pos]) (by positivity)
        _ = (8 * (M : ℝ) / lx ^ 93) ^ 2 := by ring
    have hsqrtB : Real.sqrt ((L : ℝ) * (M : ℝ)) ≤ (M : ℝ) / lx ^ 93 := by
      have h1 : Real.sqrt ((L : ℝ) * (M : ℝ)) ≤ 2 * (M : ℝ) ^ ((3 : ℝ) / 4) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have ha : (L : ℝ) * (M : ℝ) ≤ (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) * (M : ℝ) :=
          mul_le_mul_of_nonneg_right hL_le hM_pos.le
        have hb : (2 * (M : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = 4 * (M : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hM_pos.le,
            show ((3 : ℝ) / 4) * (2 : ℕ) = (3 : ℝ) / 2 by norm_num]; ring
        have hc : (M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) = (M : ℝ) ^ ((3 : ℝ) / 2) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (M : ℝ)]
          rw [← Real.rpow_add hM_pos]; norm_num
        linarith [show (0 : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 2) by positivity]
      refine h1.trans ?_
      rw [le_div_iff₀ (by positivity)]
      have hle : 2 * lx ^ 93 ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := by
        have h0 := hM14_poly 93 (by norm_num); nlinarith only [h0, hC_pos, pow_nonneg hlx_pos.le 93]
      have hm := mul_le_mul_of_nonneg_left hle (show 0 ≤ (M : ℝ) ^ ((3 : ℝ) / 4) by positivity)
      linarith [hm, hM_eq_34_14]
    have hin : 12 * Real.sqrt ((6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 +
          18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 ≤
        456 * (M : ℝ) / lx ^ 91 := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hsqrtA (by norm_num : (0 : ℝ) ≤ 12))
        (pow_le_pow_left₀ hlog2M_nn hlog2M_le 2) (by positivity) (by positivity)
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hsqrtB (by norm_num : (0 : ℝ) ≤ 18))
        (pow_le_pow_left₀ hlog2M_nn hlog2M_le 2) (by positivity) (by positivity)
      have hs1 : 12 * (8 * (M : ℝ) / lx ^ 93) * (2 * lx) ^ 2 = 384 * ((M : ℝ) / lx ^ 91) := by
        field_simp [hlx_pos.ne']; ring
      have hs2 : 18 * ((M : ℝ) / lx ^ 93) * (2 * lx) ^ 2 = 72 * ((M : ℝ) / lx ^ 91) := by
        field_simp [hlx_pos.ne']; ring
      have hs3 : 456 * (M : ℝ) / lx ^ 91 = 456 * ((M : ℝ) / lx ^ 91) := by ring
      linarith only [h1, h2, hs1, hs2, hs3]
    have hm := mul_le_mul h4B2G hin (by positivity) (by positivity)
    refine hm.trans ?_
    have heq : (4 * lx ^ 72) * (456 * (M : ℝ) / lx ^ 91) = (1824 / lx ^ 9) * ((M : ℝ) / lx ^ 10) := by
      field_simp [hlx_pos.ne']; ring
    rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have : lx ≤ lx ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  -- Part C2 (power-saving `M^(3/4) * polylog <= (1/128) * M / lx^10`)
  have hc2 : 8 * ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
      (B_sq : ℝ) ^ 2 * (R_small : ℝ) ^ 2 *
      (8 * (L : ℝ) * ((2 ^ (Nat.log 2 E_2 + 3) * G₀ * B_sq ^ 4 * R_small ^ 2 : ℕ) : ℝ) *
          ((Nat.sqrt (2 * L) + 1 : ℕ) : ℝ) +
       8 * (gridCount L L_sq : ℝ) *
          ((2 ^ (Nat.log 2 E_2 + 3) * G₀ * B_sq ^ 4 * R_small ^ 2 : ℕ) : ℝ) *
          ((R_small : ℝ) ^ 2) * (L : ℝ) *
          Real.sqrt (2 * (L : ℝ) * (R_small : ℝ)) *
          (Real.log (2 * (L : ℝ) * (R_small : ℝ)) + 1) ^ 3) ≤
      (1 / 128) * ((M : ℝ) / lx ^ 10) := by
    have hqim_le : ((2 ^ (Nat.log 2 E_2 + 3) * G₀ * B_sq ^ 4 * R_small ^ 2 : ℕ) : ℝ) ≤ 8 * lx ^ 1470 := by
      push_cast
      have hpow3 : ((2 ^ (Nat.log 2 E_2 + 3) : ℕ) : ℝ) = 8 * ((2 ^ (Nat.log 2 E_2) : ℕ) : ℝ) := by
        rw [pow_add]; push_cast; ring
      rw [show (2 : ℝ) ^ (Nat.log 2 E_2 + 3) = ((2 ^ (Nat.log 2 E_2 + 3) : ℕ) : ℝ) by push_cast; ring, hpow3]
      have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left h2emax_le (by norm_num : (0 : ℝ) ≤ 8))
        hG₀_hi (Nat.cast_nonneg _) (by positivity)
      have hm2 := mul_le_mul hm1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hBsq_hi 4) (by positivity) (by positivity)
      have hm3 := mul_le_mul hm2 (pow_le_pow_left₀ (Nat.cast_nonneg _) hRs_hi 2) (by positivity) (by positivity)
      linarith only [hm3, show 8 * lx ^ 25 * lx ^ 25 * (lx ^ 35) ^ 4 * (lx ^ 640) ^ 2 = 8 * lx ^ 1470 by ring]
    have hsqrt2L : ((Nat.sqrt (2 * L) + 1 : ℕ) : ℝ) ≤ 4 * (M : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : (Nat.sqrt (2 * L) : ℝ) ≤ Real.sqrt (2 * (L : ℝ)) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity), sq]
        exact_mod_cast Nat.sqrt_le (2 * L)
      have h2 : Real.sqrt (2 * (L : ℝ)) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_le_left (by positivity)]
        have hsq : (2 * (M : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = 4 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hM_pos.le,
            show ((1 : ℝ) / 4) * (2 : ℕ) = (1 : ℝ) / 2 by norm_num]; ring
        linarith only [hL_le, hsq]
      have h3 : (1 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith only [hM100]) (by norm_num)
      push_cast; linarith only [h1, h2, h3]
    have hsqrt2LR : Real.sqrt (2 * (L : ℝ) * (R_small : ℝ)) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 4) * lx ^ 320 := by
      rw [Real.sqrt_le_left (by positivity)]
      have hsq : (2 * (M : ℝ) ^ ((1 : ℝ) / 4) * lx ^ 320) ^ 2 = 4 * (M : ℝ) ^ ((1 : ℝ) / 2) * lx ^ 640 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hM_pos.le,
          show ((1 : ℝ) / 4) * (2 : ℕ) = (1 : ℝ) / 2 by norm_num]; ring
      rw [hsq]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hL_le (by norm_num : (0 : ℝ) ≤ 2)) hRs_hi (Nat.cast_nonneg _) (by positivity)
      linarith only [hm]
    have hlog2LR_nn : 0 ≤ Real.log (2 * (L : ℝ) * (R_small : ℝ)) + 1 := by
      have h1 : (1 : ℝ) ≤ 2 * (L : ℝ) * (R_small : ℝ) := by
        have a : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        have b : (1 : ℝ) ≤ (R_small : ℝ) := by exact_mod_cast hRs_pos
        nlinarith only [a, b]
      linarith only [Real.log_nonneg h1]
    have hlog2LR_le : Real.log (2 * (L : ℝ) * (R_small : ℝ)) + 1 ≤ 4 * lx := by
      have h1 : 2 * (L : ℝ) * (R_small : ℝ) ≤ 2 * (M : ℝ) * (M : ℝ) := by
        have hRs_le_M : (R_small : ℝ) ≤ (M : ℝ) := by
          have h0 := hM14_poly 640 (by norm_num)
          have hge := hM_pow_mono (show (1 : ℝ) / 4 ≤ 1 by norm_num)
          rw [Real.rpow_one] at hge
          have hle : lx ^ 640 ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := by
            nlinarith only [h0, hC_pos, pow_nonneg hlx_pos.le 640]
          linarith only [hRs_hi, hle, hge]
        have hL_le_M : (L : ℝ) ≤ (M : ℝ) := by
          have hsq : (L : ℝ) ^ 2 ≤ 2 * (M : ℝ) := hL_sq_le
          nlinarith only [hsq, hM100, Nat.cast_nonneg (α := ℝ) L]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hL_le_M (by norm_num)) hRs_le_M (Nat.cast_nonneg _) (by positivity)
      have hlog := Real.log_le_log (by positivity) h1
      have hmul : Real.log (2 * (M : ℝ) * (M : ℝ)) = Real.log (2 * (M : ℝ)) + Real.log (M : ℝ) :=
        Real.log_mul (by positivity) hM_pos.ne'
      linarith only [hlog, hmul, hlog2M_le, hlogM_hi, hlx_pos]
    have hM12_14 : (M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 4) = (M : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    have hin1 : 8 * (L : ℝ) * ((2 ^ (Nat.log 2 E_2 + 3) * G₀ * B_sq ^ 4 * R_small ^ 2 : ℕ) : ℝ) *
          ((Nat.sqrt (2 * L) + 1 : ℕ) : ℝ) ≤ 512 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 1470 := by
      have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hL_le (by norm_num : (0 : ℝ) ≤ 8))
        hqim_le (Nat.cast_nonneg _) (by positivity)
      have hm2 := mul_le_mul hm1 hsqrt2L (Nat.cast_nonneg _) (by positivity)
      calc _ ≤ 8 * (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) * (8 * lx ^ 1470) * (4 * (M : ℝ) ^ ((1 : ℝ) / 4)) := hm2
        _ = 512 * ((M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 4)) * lx ^ 1470 := by ring
        _ = 512 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 1470 := by rw [hM12_14]
    have hin2 : 8 * (gridCount L L_sq : ℝ) *
          ((2 ^ (Nat.log 2 E_2 + 3) * G₀ * B_sq ^ 4 * R_small ^ 2 : ℕ) : ℝ) *
          ((R_small : ℝ) ^ 2) * (L : ℝ) * Real.sqrt (2 * (L : ℝ) * (R_small : ℝ)) *
          (Real.log (2 * (L : ℝ) * (R_small : ℝ)) + 1) ^ 3 ≤
        2 ^ 18 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 3273 := by
      have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hN_le (by norm_num : (0 : ℝ) ≤ 8))
        hqim_le (Nat.cast_nonneg _) (by positivity)
      have hm2 := mul_le_mul hm1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hRs_hi 2) (by positivity) (by positivity)
      have hm3 := mul_le_mul hm2 hL_le (Nat.cast_nonneg _) (by positivity)
      have hm4 := mul_le_mul hm3 hsqrt2LR (Real.sqrt_nonneg _) (by positivity)
      have hm5 := mul_le_mul hm4 (pow_le_pow_left₀ hlog2LR_nn hlog2LR_le 3) (by positivity) (by positivity)
      calc _ ≤ 8 * (8 * lx ^ 200) * (8 * lx ^ 1470) * (lx ^ 640) ^ 2 *
            (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) * (2 * (M : ℝ) ^ ((1 : ℝ) / 4) * lx ^ 320) * (4 * lx) ^ 3 := hm5
        _ = 131072 * ((M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 4)) * lx ^ 3273 := by ring
        _ = 131072 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 3273 := by rw [hM12_14]
        _ ≤ 2 ^ 18 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 3273 := by
            have : (131072 : ℝ) ≤ 2 ^ 18 := by norm_num
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) (by positivity)
    have hin_tot := (add_le_add hin1 hin2).trans (show 512 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 1470 +
        2 ^ 18 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 3273 ≤ 2 ^ 19 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 3273 by
      have h1' : 512 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 1470 ≤ 512 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 3273 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hlx_ge10]) (by norm_num)) (by positivity)
      have hnn : 0 ≤ (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 3273 := by positivity
      linarith only [h1', hnn, show (2 : ℝ) ^ 19 = 524288 by norm_num, show (2 : ℝ) ^ 18 = 262144 by norm_num])
    have houter : 8 * ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (B_sq : ℝ) ^ 2 * (R_small : ℝ) ^ 2 ≤ 16 * lx ^ 1353 := by
      have hlogG_nn : 0 ≤ Real.log (G₀ : ℝ) + 1 := by
        have h1 : (1 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG₀_pos
        linarith only [Real.log_nonneg h1]
      have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hemax_le (by norm_num : (0 : ℝ) ≤ 8))
        (pow_le_pow_left₀ hlogG_nn hlogG_le 2) (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hBsq_hi 2) (by positivity) (by positivity)
      have hm3 := mul_le_mul hm2 (pow_le_pow_left₀ (Nat.cast_nonneg _) hRs_hi 2) (by positivity) (by positivity)
      linarith only [hm3, show 8 * (2 * lx) * lx ^ 2 * (lx ^ 35) ^ 2 * (lx ^ 640) ^ 2 = 16 * lx ^ 1353 by ring]
    have htot := mul_le_mul houter hin_tot (by positivity) (by positivity)
    refine htot.trans ?_
    have heq : (16 * lx ^ 1353) * (2 ^ 19 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 3273) =
        ((16 * 2 ^ 19 * lx ^ 4636) * (M : ℝ) ^ ((3 : ℝ) / 4)) / lx ^ 10 := by field_simp [hlx_pos.ne']
    rw [heq, show (1 / 128 : ℝ) * ((M : ℝ) / lx ^ 10) = ((1 / 128 : ℝ) * (M : ℝ)) / lx ^ 10 by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hle : 16 * 2 ^ 19 * lx ^ 4636 ≤ (1 / 128) * (M : ℝ) ^ ((1 : ℝ) / 4) := by
      have h0 := hM14_poly 4636 (by norm_num); nlinarith only [h0, hC_pos, pow_nonneg hlx_pos.le 4636]
    have hm := mul_le_mul_of_nonneg_right hle (show 0 ≤ (M : ℝ) ^ ((3 : ℝ) / 4) by positivity)
    nlinarith only [hm, hM_eq_34_14]
  have hsumC := (add_le_add hc1 hc2).trans (show
      (1 / 128) * ((M : ℝ) / lx ^ 10) + (1 / 128) * ((M : ℝ) / lx ^ 10) ≤ (1 / 64) * ((M : ℝ) / lx ^ 10) by
    linarith only [show (0 : ℝ) ≤ (M : ℝ) / lx ^ 10 by positivity])
  calc 16 * (M : ℝ) * _ ≤ 16 * (M : ℝ) * ((1 / 64) * ((M : ℝ) / lx ^ 10)) :=
        mul_le_mul_of_nonneg_left hsumC (by positivity)
    _ = (1 / 4) * ((M : ℝ) ^ 2 / lx ^ 10) := by ring

set_option maxHeartbeats 800000 in
/-- Extracted Regime B total bound (`Block 4`) keeping per-declaration heartbeats small. -/
private lemma fixedZ_block4_le
    (C_qls lx : ℝ) (G₀ M L E_2 B_re B_sq R_small R_cut T_B D₀ : ℕ)
    (hC_pos : C_qls > 0) (hlx_ge10 : 10 ≤ lx) (hlx_pos : 0 < lx)
    (hlx_big : 10 ^ 15 * (C_qls + 1) ≤ lx)
    (hM_pos : (0 : ℝ) < (M : ℝ)) (hM100 : (10 ^ 25 : ℝ) ≤ (M : ℝ))
    (hL1 : 1 ≤ L) (hG₀_pos : 1 ≤ G₀) (hBre_pos : 1 ≤ B_re)
    (hBsq_pos : 1 ≤ B_sq) (hD₀_pos : 1 ≤ D₀)
    (hRmin_ge : D₀ * (B_re * B_sq ^ 2) ≤ R_small)
    (hRcut_le_L : R_cut ≤ L)
    (hBre_hi : (B_re : ℝ) ≤ lx ^ 100)
    (hBsq_hi : (B_sq : ℝ) ≤ lx ^ 35)
    (hTB_hi : (T_B : ℝ) ≤ lx ^ 120)
    (hD₀_lo : lx ^ 230 / 2 ≤ (D₀ : ℝ)) (hD₀_hi : (D₀ : ℝ) ≤ lx ^ 230)
    (hRs_lo : lx ^ 640 / 2 ≤ (R_small : ℝ))
    (hRcut_hi : (R_cut : ℝ) ≤ 2 * (L : ℝ) / lx ^ 230)
    (hL_le : (L : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2))
    (hL_sq_le : (L : ℝ) ^ 2 ≤ 2 * (M : ℝ))
    (hL_ge_poly : ∀ k : ℕ, k ≤ 5000 → 10 ^ 25 * (C_qls + 1) * lx ^ k ≤ (L : ℝ))
    (hlogG_le : Real.log (G₀ : ℝ) + 1 ≤ lx)
    (hlogBsq_le : Real.log (B_sq : ℝ) + 1 ≤ lx)
    (hlogBre_le : Real.log (B_re : ℝ) + 1 ≤ lx)
    (hlog4M_le : Real.log (4 * (M : ℝ)) + 1 ≤ 2 * lx)
    (hemax_le : ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) ≤ 2 * lx)
    (hlogRcut1_le : ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) ≤ 4 * lx)
    (hlogL1_le : ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ 4 * lx)
    (hM14_poly : ∀ k : ℕ, k ≤ 5000 → 10 ^ 25 * (C_qls + 1) * lx ^ k ≤ (M : ℝ) ^ ((1 : ℝ) / 4))
    (hM199_poly : ∀ k : ℕ, k ≤ 5000 → 10 ^ 25 * (C_qls + 1) * lx ^ k ≤ (M : ℝ) ^ ((199 : ℝ) / 1000))
    (hM_eq_12_12 : (M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) = (M : ℝ))
    (hM_pow_mono : ∀ {a b : ℝ}, a ≤ b → (M : ℝ) ^ a ≤ (M : ℝ) ^ b) :
    let L_f := 2 * L + 2
    let D_mid := max 1 (Nat.floor ((M : ℝ) ^ ((1 : ℝ) / 5)))
    let R_min := R_small / (B_re * B_sq ^ 2)
    let B_pv_max : ℝ :=
      8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
          48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
        ((D₀ : ℝ) * (2 * (L : ℝ) + 1) / ((R_min : ℝ) / 2) +
          16 * (T_B : ℝ) ^ 2 * (D_mid : ℝ) * (Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2))
    let K_max : ℝ := ((L : ℝ) * (2 * (R_cut : ℝ) + 2)) ^ ((1 : ℝ) / 1000)
    let B_qls_max : ℝ :=
      8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
          48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
        ((D₀ : ℝ) / ((R_min : ℝ) / 2) +
          4 * C_qls * K_max * (4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) +
            2 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ)))
    16 * ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
      ((B_sq : ℝ) ^ 2 * (Real.log (B_sq : ℝ) + 1) ^ 4) *
      ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) *
      ((Real.log (B_re : ℝ) + 1) * (B_pv_max + B_qls_max) * (16 * (M : ℝ)) +
       (B_re : ℝ) * (288 * (M : ℝ) * (R_cut : ℝ))) ≤
    (1 / 4) * ((M : ℝ) ^ 2 / lx ^ 10) := by
  dsimp only
  set L_f := 2 * L + 2
  set D_mid := max 1 (Nat.floor ((M : ℝ) ^ ((1 : ℝ) / 5)))
  set R_min := R_small / (B_re * B_sq ^ 2)
  have hLf_le : (L_f : ℝ) ≤ 6 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : (2 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := by
      have h := Real.rpow_le_rpow (by norm_num) (show (4 : ℝ) ≤ (M : ℝ) by linarith only [hM100]) (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
      have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith only [h, h4]
    dsimp only [L_f]; push_cast; linarith only [hL_le, h1]
  have hLf_ge : 2 * (L : ℝ) ≤ (L_f : ℝ) := by dsimp only [L_f]; push_cast; linarith
  have hLf12R : (L_f : ℝ) + 12 * (R_cut : ℝ) ≤ 8 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
    have h12 : 12 * (R_cut : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
      have h2 : 24 * (L : ℝ) / lx ^ 230 ≤ (L : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : (24 : ℝ) ≤ lx ^ 230 := by
          have := le_self_pow₀ (by linarith only [hlx_ge10] : (1 : ℝ) ≤ lx) (by norm_num : 230 ≠ 0)
          linarith only [this, hlx_ge10, hlx_big, hC_pos]
        nlinarith only [this, Nat.cast_nonneg (α := ℝ) L]
      have h3 : 12 * (R_cut : ℝ) ≤ 24 * (L : ℝ) / lx ^ 230 := by
        have hm := mul_le_mul_of_nonneg_left hRcut_hi (by norm_num : (0 : ℝ) ≤ 12)
        linarith only [hm, show 12 * (2 * (L : ℝ) / lx ^ 230) = 24 * (L : ℝ) / lx ^ 230 by ring]
      exact h3.trans (h2.trans hL_le)
    linarith only [hLf_le, h12]
  have hD6_le : (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ)) ≤ (L_f : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (D₀ : ℝ) ^ 6 ≤ lx ^ 1380 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hD₀_hi 6
      linarith only [this, show (lx ^ 230) ^ 6 = lx ^ 1380 by ring]
    have h2 : lx ^ 1380 ≤ (L : ℝ) := by
      have h0 := hL_ge_poly 1380 (by norm_num)
      nlinarith only [h0, hC_pos, pow_nonneg hlx_pos.le 1380]
    have h3 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    nlinarith only [h1, h2, h3, hLf_ge]
  have hRmin_lo : lx ^ 470 / 4 ≤ (R_min : ℝ) := by
    have hden_pos : 1 ≤ B_re * B_sq ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hden_le : B_re * B_sq ^ 2 ≤ R_small :=
      (Nat.le_mul_of_pos_left _ hD₀_pos).trans hRmin_ge
    have hden_hi : ((B_re * B_sq ^ 2 : ℕ) : ℝ) ≤ lx ^ 170 := by
      push_cast
      have hm := mul_le_mul hBre_hi (pow_le_pow_left₀ (Nat.cast_nonneg _) hBsq_hi 2) (by positivity) (by positivity)
      linarith only [hm, show lx ^ 100 * (lx ^ 35) ^ 2 = lx ^ 170 by ring]
    calc lx ^ 470 / 4 = (lx ^ 640 / 2) / (2 * lx ^ 170) := by field_simp [hlx_pos.ne']; ring
      _ ≤ (R_small : ℝ) / (2 * ((B_re * B_sq ^ 2 : ℕ) : ℝ)) :=
          div_le_div₀ (by positivity) hRs_lo (by positivity) (by linarith only [hden_hi])
      _ ≤ (R_min : ℝ) := half_div_le_nat_div_cast hden_pos hden_le
  have hDmid_lo : (M : ℝ) ^ ((1 : ℝ) / 5) / 2 ≤ (D_mid : ℝ) := by
    have h2 : (2 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 5) := by
      have h1 : (32 : ℝ) ≤ (M : ℝ) := by linarith only [hM100]
      have h := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 5)
      have h32 : (32 : ℝ) ^ ((1 : ℝ) / 5) = 2 := by
        rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith only [h, h32]
    exact (half_le_floor_cast h2).1.trans (by exact_mod_cast le_max_right 1 _)
  have hDmid_hi : (D_mid : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 5) := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 5) := Real.one_le_rpow (by linarith only [hM100]) (by norm_num)
    have h2 : (Nat.floor ((M : ℝ) ^ ((1 : ℝ) / 5)) : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
    dsimp only [D_mid]
    rcases max_cases 1 (Nat.floor ((M : ℝ) ^ ((1 : ℝ) / 5))) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; push_cast; exact h1
    · rw [heq]; exact h2
  -- Shared term in `B_pv_max` and `B_qls_max`: `<= 2^15 * M / lx^110`
  have hShared :
      8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
          48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) ≤ 2 ^ 15 * (M : ℝ) / lx ^ 110 := by
    have hsq : ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 ≤ 64 * (M : ℝ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hLf12R 2
      have h2 : (8 * (M : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 64 * (M : ℝ) := by
        rw [mul_pow, sq ((M : ℝ) ^ ((1 : ℝ) / 2)), hM_eq_12_12]; ring
      linarith only [h1, h2]
    have ht1 : (2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 ≤ 256 * (M : ℝ) / lx ^ 230 := by
      have h1 : 2 / (D₀ : ℝ) ≤ 4 / lx ^ 230 := by
        calc 2 / (D₀ : ℝ) ≤ 2 / (lx ^ 230 / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hD₀_lo
          _ = 4 / lx ^ 230 := by ring
      calc _ ≤ (4 / lx ^ 230) * (64 * (M : ℝ)) := mul_le_mul h1 hsq (by positivity) (by positivity)
        _ = 256 * (M : ℝ) / lx ^ 230 := by ring
    have ht2 : 48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ≤ 1536 * (M : ℝ) / lx ^ 230 := by
      have hR : (R_cut : ℝ) ≤ 4 * (M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 230 := by
        refine hRcut_hi.trans ?_
        exact div_le_div_of_nonneg_right (by linarith only [hL_le]) (by positivity)
      calc 48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))
          ≤ 48 * (4 * (M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 230) * (8 * (M : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num)) hLf12R (by positivity) (by positivity)
        _ = 1536 * ((M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2)) / lx ^ 230 := by ring
        _ = 1536 * (M : ℝ) / lx ^ 230 := by rw [hM_eq_12_12]
    have hsum12 : (2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
        48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ≤ 1792 * (M : ℝ) / lx ^ 230 := by
      have hs1 : 256 * (M : ℝ) / lx ^ 230 = 256 * ((M : ℝ) / lx ^ 230) := by ring
      have hs2 : 1536 * (M : ℝ) / lx ^ 230 = 1536 * ((M : ℝ) / lx ^ 230) := by ring
      have hs3 : 1792 * (M : ℝ) / lx ^ 230 = 1792 * ((M : ℝ) / lx ^ 230) := by ring
      linarith only [ht1, ht2, hs1, hs2, hs3]
    calc 8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
            48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ)))
        ≤ (8 * lx ^ 120) * (1792 * (M : ℝ) / lx ^ 230) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hTB_hi (by norm_num)) hsum12 (by positivity) (by positivity)
      _ = 14336 * (M : ℝ) / lx ^ 110 := by field_simp [hlx_pos.ne']; ring
      _ ≤ 2 ^ 15 * (M : ℝ) / lx ^ 110 := div_le_div_of_nonneg_right (by linarith only [hM_pos]) (by positivity)
  -- `B_pv_max` second term `<= 2^15 * M / lx^110`
  have hPV2 :
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
        ((D₀ : ℝ) * (2 * (L : ℝ) + 1) / ((R_min : ℝ) / 2) +
          16 * (T_B : ℝ) ^ 2 * (D_mid : ℝ) * (Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2)) ≤
      2 ^ 15 * (M : ℝ) / lx ^ 110 := by
    have hpref : 4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) ≤
        48 * (M : ℝ) ^ ((1 : ℝ) / 2) * lx ^ 120 := by
      have h1 : (L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ)) ≤ 12 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
        linarith only [hLf_le, hD6_le]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)) hTB_hi (Nat.cast_nonneg _) (by positivity)
      linarith only [hm]
    have h2L1 : 2 * (L : ℝ) + 1 ≤ 5 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith only [hM100]) (by norm_num)
      linarith only [hL_le, h1]
    have ht1 : (D₀ : ℝ) * (2 * (L : ℝ) + 1) / ((R_min : ℝ) / 2) ≤ 40 * (M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240 := by
      have h1 : (D₀ : ℝ) * (2 * (L : ℝ) + 1) / ((R_min : ℝ) / 2) ≤
          (lx ^ 230 * (5 * (M : ℝ) ^ ((1 : ℝ) / 2))) / (lx ^ 470 / 8) :=
        div_le_div₀ (by positivity) (mul_le_mul hD₀_hi h2L1 (by positivity) (by positivity))
          (by positivity) (by linarith only [hRmin_lo])
      refine h1.trans ?_
      have heq : (lx ^ 230 * (5 * (M : ℝ) ^ ((1 : ℝ) / 2))) / (lx ^ 470 / 8) =
          40 * (M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240 := by field_simp [hlx_pos.ne']; ring
      rw [heq]
    have hlogR2 : Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2 ≤ 4 * lx := by
      have hle : (2 * (R_cut : ℝ) + 2) ^ 2 ≤ (4 * (M : ℝ)) ^ 2 := by
        have h1 : (R_cut : ℝ) ≤ (M : ℝ) := (Nat.cast_le.mpr hRcut_le_L).trans (by
          have : (L : ℝ) ^ 2 ≤ 2 * (M : ℝ) := hL_sq_le; nlinarith only [this, hM100, Nat.cast_nonneg (α := ℝ) L])
        exact pow_le_pow_left₀ (by positivity) (by linarith only [h1, hM100]) 2
      have hlog := Real.log_le_log (by positivity) hle
      rw [Real.log_pow (4 * (M : ℝ)) 2] at hlog
      push_cast at hlog; linarith only [hlog, hlog4M_le]
    have hlogR2_nn : 0 ≤ Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2 := by
      have : (1 : ℝ) ≤ (2 * (R_cut : ℝ) + 2) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) R_cut]
      linarith only [Real.log_nonneg this]
    have ht2 : 16 * (T_B : ℝ) ^ 2 * (D_mid : ℝ) * (Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2) ≤
        (M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240 := by
      have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hTB_hi 2) (by norm_num : (0 : ℝ) ≤ 16))
        hDmid_hi (Nat.cast_nonneg _) (by positivity)
      have hm2 := mul_le_mul hm1 hlogR2 hlogR2_nn (by positivity)
      refine hm2.trans ?_
      have heq : 16 * (lx ^ 120) ^ 2 * (M : ℝ) ^ ((1 : ℝ) / 5) * (4 * lx) =
          (64 * lx ^ 241) * (M : ℝ) ^ ((1 : ℝ) / 5) := by ring
      rw [heq, le_div_iff₀ (by positivity)]
      have h310 : (M : ℝ) ^ ((1 : ℝ) / 5) * (M : ℝ) ^ ((3 : ℝ) / 10) = (M : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hM_pos]; norm_num
      have hle : 64 * lx ^ 241 * lx ^ 240 ≤ (M : ℝ) ^ ((3 : ℝ) / 10) := by
        have : 64 * lx ^ 241 * lx ^ 240 = 64 * lx ^ 481 := by ring
        rw [this]
        have h0 := hM14_poly 481 (by norm_num)
        have hge := hM_pow_mono (show (1 : ℝ) / 4 ≤ (3 : ℝ) / 10 by norm_num)
        nlinarith only [h0, hge, hC_pos, pow_nonneg hlx_pos.le 481]
      have hm := mul_le_mul_of_nonneg_left hle (show 0 ≤ (M : ℝ) ^ ((1 : ℝ) / 5) by positivity)
      linarith only [hm, h310]
    have hsum12 : (D₀ : ℝ) * (2 * (L : ℝ) + 1) / ((R_min : ℝ) / 2) +
        16 * (T_B : ℝ) ^ 2 * (D_mid : ℝ) * (Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2) ≤
        41 * (M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240 := by
      have hs1 : 40 * (M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240 = 40 * ((M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240) := by ring
      have hs2 : 41 * (M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240 = 41 * ((M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240) := by ring
      linarith only [ht1, ht2, hs1, hs2]
    calc _ ≤ (48 * (M : ℝ) ^ ((1 : ℝ) / 2) * lx ^ 120) * (41 * (M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240) :=
          mul_le_mul hpref hsum12 (by positivity) (by positivity)
      _ = 1968 * ((M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2)) / lx ^ 120 := by field_simp [hlx_pos.ne']; ring
      _ = 1968 * (M : ℝ) / lx ^ 120 := by rw [hM_eq_12_12]
      _ ≤ 2 ^ 15 * (M : ℝ) / lx ^ 110 := by
          have h1 : 1968 * (M : ℝ) / lx ^ 120 ≤ 1968 * (M : ℝ) / lx ^ 110 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hlx_ge10]) (by norm_num))
          have h2 : 1968 * (M : ℝ) / lx ^ 110 ≤ 2 ^ 15 * (M : ℝ) / lx ^ 110 :=
            div_le_div_of_nonneg_right (by linarith only [hM_pos]) (by positivity)
          exact h1.trans h2
  -- `B_qls_max` second term `<= 2^15 * M / lx^110`
  have hQLS2 :
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
        ((D₀ : ℝ) / ((R_min : ℝ) / 2) +
          4 * C_qls * (((L : ℝ) * (2 * (R_cut : ℝ) + 2)) ^ ((1 : ℝ) / 1000)) *
            (4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) +
              2 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ))) ≤
      2 ^ 15 * (M : ℝ) / lx ^ 110 := by
    have hpref : 4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) ≤
        48 * (M : ℝ) ^ ((1 : ℝ) / 2) * lx ^ 120 := by
      have h1 : (L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ)) ≤ 12 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
        linarith only [hLf_le, hD6_le]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)) hTB_hi (Nat.cast_nonneg _) (by positivity)
      linarith only [hm]
    have hK_le : ((L : ℝ) * (2 * (R_cut : ℝ) + 2)) ^ ((1 : ℝ) / 1000) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 1000) := by
      have hbase : (L : ℝ) * (2 * (R_cut : ℝ) + 2) ≤ 16 * (M : ℝ) := by
        have h1 : 2 * (R_cut : ℝ) + 2 ≤ 4 * (L : ℝ) := by
          have hR : (R_cut : ℝ) ≤ (L : ℝ) := by exact_mod_cast hRcut_le_L
          have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
          linarith only [hR, hL1R]
        have h2 : (L : ℝ) * (2 * (R_cut : ℝ) + 2) ≤ 4 * (L : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) L); linarith only [this]
        linarith only [h2, hL_sq_le]
      have h1 := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 1000)
      rw [Real.mul_rpow (by norm_num) hM_pos.le] at h1
      have h16 : (16 : ℝ) ^ ((1 : ℝ) / 1000) ≤ 2 := by
        have hlt : (16 : ℝ) ≤ (2 : ℝ) ^ 1000 := by
          have : (16 : ℝ) = 2 ^ 4 := by norm_num
          rw [this]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
        have hr := Real.rpow_le_rpow (by norm_num) hlt (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 1000)
        rw [← Real.rpow_natCast _ 1000, ← Real.rpow_mul (by norm_num)] at hr
        norm_num at hr; exact hr
      exact h1.trans (mul_le_mul_of_nonneg_right h16 (by positivity))
    have ht1 : (D₀ : ℝ) / ((R_min : ℝ) / 2) ≤ 8 * (M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240 := by
      have h1 : (D₀ : ℝ) / ((R_min : ℝ) / 2) ≤ lx ^ 230 / (lx ^ 470 / 8) :=
        div_le_div₀ (by positivity) hD₀_hi (by positivity) (by linarith only [hRmin_lo])
      have h2 : lx ^ 230 / (lx ^ 470 / 8) = 8 / lx ^ 240 := by field_simp [hlx_pos.ne']
      have hM12_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith only [hM100]) (by norm_num)
      refine h1.trans (h2.le.trans ?_)
      exact div_le_div_of_nonneg_right (by linarith only [hM12_ge1]) (by positivity)
    have htermA : 4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) ≤ 16 * lx ^ 230 * (M : ℝ) ^ ((3 : ℝ) / 10) := by
      have h1 : 4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) ≤
          (4 * lx ^ 230 * (2 * (M : ℝ) ^ ((1 : ℝ) / 2))) / ((M : ℝ) ^ ((1 : ℝ) / 5) / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hD₀_hi (by norm_num)) hL_le
          (Nat.cast_nonneg _) (by positivity)) (by positivity) hDmid_lo
      refine h1.trans ?_
      have hdiv : (M : ℝ) ^ ((1 : ℝ) / 2) / (M : ℝ) ^ ((1 : ℝ) / 5) = (M : ℝ) ^ ((3 : ℝ) / 10) := by
        rw [← Real.rpow_sub hM_pos]; norm_num
      have heq : (4 * lx ^ 230 * (2 * (M : ℝ) ^ ((1 : ℝ) / 2))) / ((M : ℝ) ^ ((1 : ℝ) / 5) / 2) =
          16 * lx ^ 230 * ((M : ℝ) ^ ((1 : ℝ) / 2) / (M : ℝ) ^ ((1 : ℝ) / 5)) := by ring
      rw [heq, hdiv]
    have htermB : 2 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) ≤ 16 * lx * (M : ℝ) ^ ((3 : ℝ) / 10) := by
      have hsqL : Real.sqrt (L : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_le_left (by positivity)]
        have hsq : (2 * (M : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = 4 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hM_pos.le,
            show ((1 : ℝ) / 4) * (2 : ℕ) = (1 : ℝ) / 2 by norm_num]; ring
        linarith only [hL_le, hsq]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hlogL1_le (by norm_num : (0 : ℝ) ≤ 2))
        hsqL (Real.sqrt_nonneg _) (by positivity)
      have h14_310 := hM_pow_mono (show (1 : ℝ) / 4 ≤ (3 : ℝ) / 10 by norm_num)
      calc _ ≤ 2 * (4 * lx) * (2 * (M : ℝ) ^ ((1 : ℝ) / 4)) := hm
        _ = 16 * lx * (M : ℝ) ^ ((1 : ℝ) / 4) := by ring
        _ ≤ 16 * lx * (M : ℝ) ^ ((3 : ℝ) / 10) := mul_le_mul_of_nonneg_left h14_310 (by positivity)
    have ht2 : 4 * C_qls * (((L : ℝ) * (2 * (R_cut : ℝ) + 2)) ^ ((1 : ℝ) / 1000)) *
          (4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) + 2 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ)) ≤
        (M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240 := by
      have hAB : 4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) + 2 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) ≤
          32 * lx ^ 230 * (M : ℝ) ^ ((3 : ℝ) / 10) := by
        have hpow : lx ≤ lx ^ 230 := le_self_pow₀ (by linarith only [hlx_ge10]) (by norm_num)
        have hB' : 16 * lx * (M : ℝ) ^ ((3 : ℝ) / 10) ≤ 16 * lx ^ 230 * (M : ℝ) ^ ((3 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_right (by linarith only [hpow]) (by positivity)
        linarith only [htermA, htermB, hB']
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ 4 * C_qls)) hAB (by positivity) (by positivity)
      refine hm.trans ?_
      have hpow301 : (M : ℝ) ^ ((1 : ℝ) / 1000) * (M : ℝ) ^ ((3 : ℝ) / 10) = (M : ℝ) ^ ((301 : ℝ) / 1000) := by
        rw [← Real.rpow_add hM_pos]; norm_num
      have heq : 4 * C_qls * (2 * (M : ℝ) ^ ((1 : ℝ) / 1000)) * (32 * lx ^ 230 * (M : ℝ) ^ ((3 : ℝ) / 10)) =
          (256 * C_qls * lx ^ 230) * ((M : ℝ) ^ ((1 : ℝ) / 1000) * (M : ℝ) ^ ((3 : ℝ) / 10)) := by ring
      rw [heq, hpow301, le_div_iff₀ (by positivity)]
      have h199 : (M : ℝ) ^ ((301 : ℝ) / 1000) * (M : ℝ) ^ ((199 : ℝ) / 1000) = (M : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hM_pos]; norm_num
      have hle : 256 * C_qls * lx ^ 230 * lx ^ 240 ≤ (M : ℝ) ^ ((199 : ℝ) / 1000) := by
        have : 256 * C_qls * lx ^ 230 * lx ^ 240 = 256 * C_qls * lx ^ 470 := by ring
        rw [this]
        have h0 := hM199_poly 470 (by norm_num)
        have hC : 256 * C_qls ≤ 10 ^ 25 * (C_qls + 1) := by linarith only [hC_pos]
        exact (mul_le_mul_of_nonneg_right hC (pow_nonneg hlx_pos.le 470)).trans h0
      have hm1 := mul_le_mul_of_nonneg_left hle (show 0 ≤ (M : ℝ) ^ ((301 : ℝ) / 1000) by positivity)
      linarith only [hm1, h199]
    have hsum12 : (D₀ : ℝ) / ((R_min : ℝ) / 2) +
        4 * C_qls * (((L : ℝ) * (2 * (R_cut : ℝ) + 2)) ^ ((1 : ℝ) / 1000)) *
          (4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) + 2 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ)) ≤
        9 * (M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240 := by
      have hs1 : 8 * (M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240 = 8 * ((M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240) := by ring
      have hs2 : 9 * (M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240 = 9 * ((M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240) := by ring
      linarith only [ht1, ht2, hs1, hs2]
    calc _ ≤ (48 * (M : ℝ) ^ ((1 : ℝ) / 2) * lx ^ 120) * (9 * (M : ℝ) ^ ((1 : ℝ) / 2) / lx ^ 240) :=
          mul_le_mul hpref hsum12 (by positivity) (by positivity)
      _ = 432 * ((M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2)) / lx ^ 120 := by field_simp [hlx_pos.ne']; ring
      _ = 432 * (M : ℝ) / lx ^ 120 := by rw [hM_eq_12_12]
      _ ≤ 2 ^ 15 * (M : ℝ) / lx ^ 110 := by
          have h1 : 432 * (M : ℝ) / lx ^ 120 ≤ 432 * (M : ℝ) / lx ^ 110 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hlx_ge10]) (by norm_num))
          have h2 : 432 * (M : ℝ) / lx ^ 110 ≤ 2 ^ 15 * (M : ℝ) / lx ^ 110 :=
            div_le_div_of_nonneg_right (by linarith only [hM_pos]) (by positivity)
          exact h1.trans h2
  -- Combine `hShared`, `hPV2`, `hQLS2` and outer Regime B factor `<= 128 * lx^78`!
  have houterB :
      16 * ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        ((B_sq : ℝ) ^ 2 * (Real.log (B_sq : ℝ) + 1) ^ 4) *
        ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) ≤ 128 * lx ^ 78 := by
    have hlogG_nn : 0 ≤ Real.log (G₀ : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG₀_pos
      linarith only [Real.log_nonneg h1]
    have hlogBsq_nn : 0 ≤ Real.log (B_sq : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ (B_sq : ℝ) := by exact_mod_cast hBsq_pos
      linarith only [Real.log_nonneg h1]
    have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hemax_le (by norm_num : (0 : ℝ) ≤ 16))
      (pow_le_pow_left₀ hlogG_nn hlogG_le 2) (by positivity) (by positivity)
    have hm2 := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hBsq_hi 2)
      (pow_le_pow_left₀ hlogBsq_nn hlogBsq_le 4) (by positivity) (by positivity)
    have hm3 := mul_le_mul hm1 hm2 (by positivity) (by positivity)
    have hm4 := mul_le_mul hm3 hlogRcut1_le (Nat.cast_nonneg _) (by positivity)
    linarith only [hm4, show 16 * (2 * lx) * lx ^ 2 * ((lx ^ 35) ^ 2 * lx ^ 4) * (4 * lx) = 128 * lx ^ 78 by ring]
  have hinnerB :
      (Real.log (B_re : ℝ) + 1) *
        ((8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
            48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
          4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
            ((D₀ : ℝ) * (2 * (L : ℝ) + 1) / ((R_min : ℝ) / 2) +
              16 * (T_B : ℝ) ^ 2 * (D_mid : ℝ) * (Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2))) +
         (8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
            48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
          4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
            ((D₀ : ℝ) / ((R_min : ℝ) / 2) +
              4 * C_qls * (((L : ℝ) * (2 * (R_cut : ℝ) + 2)) ^ ((1 : ℝ) / 1000)) *
                (4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) +
                  2 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ))))) * (16 * (M : ℝ)) +
      (B_re : ℝ) * (288 * (M : ℝ) * (R_cut : ℝ)) ≤ 2 ^ 22 * (M : ℝ) ^ 2 / lx ^ 109 := by
    have hlogR2_nn : 0 ≤ Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2 := by
      have : (1 : ℝ) ≤ (2 * (R_cut : ℝ) + 2) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) R_cut]
      linarith only [Real.log_nonneg this]
    have hsum_B := (add_le_add (add_le_add hShared hPV2) (add_le_add hShared hQLS2)).trans (show
        2 ^ 15 * (M : ℝ) / lx ^ 110 + 2 ^ 15 * (M : ℝ) / lx ^ 110 +
          (2 ^ 15 * (M : ℝ) / lx ^ 110 + 2 ^ 15 * (M : ℝ) / lx ^ 110) ≤
        4 * 2 ^ 15 * (M : ℝ) / lx ^ 110 by
      have hring : 2 ^ 15 * (M : ℝ) / lx ^ 110 + 2 ^ 15 * (M : ℝ) / lx ^ 110 +
          (2 ^ 15 * (M : ℝ) / lx ^ 110 + 2 ^ 15 * (M : ℝ) / lx ^ 110) =
          4 * 2 ^ 15 * (M : ℝ) / lx ^ 110 := by ring
      exact hring.le)
    have hpart1 := (mul_le_mul_of_nonneg_right
        (mul_le_mul hlogBre_le hsum_B (by positivity) hlx_pos.le) (by positivity : 0 ≤ 16 * (M : ℝ))).trans (show
        lx * (4 * 2 ^ 15 * (M : ℝ) / lx ^ 110) * (16 * (M : ℝ)) ≤ 2 ^ 21 * (M : ℝ) ^ 2 / lx ^ 109 by
      have heq : lx * (4 * 2 ^ 15 * (M : ℝ) / lx ^ 110) * (16 * (M : ℝ)) =
          2 ^ 21 * (M : ℝ) ^ 2 / lx ^ 109 := by field_simp [hlx_pos.ne']; ring
      exact heq.le)
    have hpart2 : (B_re : ℝ) * (288 * (M : ℝ) * (R_cut : ℝ)) ≤ (M : ℝ) ^ 2 / lx ^ 109 := by
      have hR : (R_cut : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) := (Nat.cast_le.mpr hRcut_le_L).trans hL_le
      have hm := mul_le_mul hBre_hi (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 288 * (M : ℝ)))
        (by positivity) (by positivity)
      refine hm.trans ?_
      rw [le_div_iff₀ (by positivity)]
      have heq : lx ^ 100 * (288 * (M : ℝ) * (2 * (M : ℝ) ^ ((1 : ℝ) / 2))) * lx ^ 109 =
          (576 * lx ^ 209) * ((M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      rw [heq]
      have hle : 576 * lx ^ 209 ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := by
        have h0 := hM14_poly 209 (by norm_num)
        have hge := hM_pow_mono (show (1 : ℝ) / 4 ≤ (1 : ℝ) / 2 by norm_num)
        nlinarith only [h0, hge, hC_pos, pow_nonneg hlx_pos.le 209]
      have hm2 := mul_le_mul_of_nonneg_right hle (show 0 ≤ (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) by positivity)
      have hMsq : (M : ℝ) ^ ((1 : ℝ) / 2) * ((M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2)) = (M : ℝ) ^ 2 := by
        calc _ = (M : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2)) := by ring
          _ = (M : ℝ) * (M : ℝ) := by rw [hM_eq_12_12]
          _ = (M : ℝ) ^ 2 := by ring
      linarith only [hm2, hMsq]
    have hnn : 0 ≤ (M : ℝ) ^ 2 / lx ^ 109 := by positivity
    have hs1 : 2 ^ 21 * (M : ℝ) ^ 2 / lx ^ 109 = 2 ^ 21 * ((M : ℝ) ^ 2 / lx ^ 109) := by ring
    have hs2 : 2 ^ 22 * (M : ℝ) ^ 2 / lx ^ 109 = 2 ^ 22 * ((M : ℝ) ^ 2 / lx ^ 109) := by ring
    linarith only [hpart1, hpart2, hnn, hs1, hs2, show (2 : ℝ) ^ 22 = 2 * 2 ^ 21 by norm_num]
  have hlogR2_nn : 0 ≤ Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2 := by
    have : (1 : ℝ) ≤ (2 * (R_cut : ℝ) + 2) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) R_cut]
    linarith only [Real.log_nonneg this]
  have hlogBre_nn : 0 ≤ Real.log (B_re : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ (B_re : ℝ) := by exact_mod_cast hBre_pos
    linarith only [Real.log_nonneg h1]
  have hm := mul_le_mul houterB hinnerB (by positivity) (by positivity)
  refine hm.trans ?_
  have heq : (128 * lx ^ 78) * (2 ^ 22 * (M : ℝ) ^ 2 / lx ^ 109) =
      (128 * 2 ^ 22 / lx ^ 21) * ((M : ℝ) ^ 2 / lx ^ 10) := by field_simp [hlx_pos.ne']
  rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have hpow : lx ≤ lx ^ 21 := le_self_pow₀ (by linarith only [hlx_ge10]) (by norm_num)
  linarith only [hpow, hlx_big, hC_pos]

set_option maxHeartbeats 1200000 in
/-- **Main Theorem (`fixedZJacobiCancellation`)**:
proves the locked `FixedZJacobiCancellationProp` from `RoughFIDispersionTypeI3`
for all `X^(25/100) <= M <= X^(46/100)` and all `z != (0, 0)`. -/
theorem fixedZJacobiCancellation : FixedZJacobiCancellationProp := by
  obtain ⟨C_qls, hC_pos, hMaster⟩ := fixedZ_normalized_master_le
  -- Single polylog-vs-power threshold `X^(1/25)` killing all power-saving terms (`M^(-199/1000) <= X^(-4/100)`)
  obtain ⟨X₁, hX₁, hPow⟩ := eventually_mul_log_add_one_pow_le_rpow
    (10 ^ 25 * (C_qls + 1)) 5000 (by norm_num : (0 : ℝ) < (1 : ℝ) / 25)
  -- Single log threshold `lx >= 10^15 * (C_qls + 1)` killing all log-saving terms (`lx^(-14)` vs `lx^(-10)`)
  have hev_log : ∀ᶠ x : ℝ in Filter.atTop, (10 ^ 15 * (C_qls + 1) : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  rw [Filter.eventually_atTop] at hev_log
  obtain ⟨R₀, hR₀⟩ := hev_log
  set X₀ : ℕ := max (max 100000 X₁) (Nat.ceil R₀ + 1)
  refine ⟨X₀, le_trans (le_max_left _ _) (le_max_left _ _), fun X hX => ?_⟩
  dsimp only
  set lx : ℝ := Real.log (X : ℝ)
  set z₀ : ℕ := Nat.floor (lx ^ 30)
  set H : ℕ := Nat.floor (lx ^ 14)
  set G₀ : ℕ := Nat.floor (lx ^ 25)
  have hX100 : 100000 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX_ge1 : X₁ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlx_big : 10 ^ 15 * (C_qls + 1) ≤ lx := by
    apply hR₀
    have h1 : (Nat.ceil R₀ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast le_trans (le_trans (Nat.le_succ _) (le_max_right _ _)) hX
    exact (Nat.le_ceil R₀).trans h1
  have hlx_ge10 : (10 ^ 15 : ℝ) ≤ lx := by nlinarith
  have hlx_pos : 0 < lx := by linarith
  have hPolyX : ∀ k : ℕ, k ≤ 5000 → 10 ^ 25 * (C_qls + 1) * lx ^ k ≤ (X : ℝ) ^ ((1 : ℝ) / 25) := fun k hk => by
    have h1 : lx ^ k ≤ (lx + 1) ^ 5000 :=
      (pow_le_pow_left₀ hlx_pos.le (by linarith only []) k).trans (pow_le_pow_right₀ (by linarith only [hlx_pos]) hk)
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (hPow X hX_ge1)
  intro M hM_lo hM_hi
  set T_τ : ℕ := Nat.floor ((Real.log (M : ℝ)) ^ 20)
  intro z hz
  -- Basic bounds on `M`, `log M`, `L = sqrt(2M)`
  have hX14_ge : (10 ^ 25 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 25) := by
    have h0 := hPolyX 0 (by norm_num)
    simp only [pow_zero, mul_one] at h0
    nlinarith only [h0, hC_pos]
  have hX_pow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le hX1R h
  have hM_ge_pow : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (M : ℝ) := by
    have : ((25 : ℝ) / 100) = (1 : ℝ) / 4 := by norm_num
    rwa [← this]
  have hM_le_X : (M : ℝ) ≤ (X : ℝ) := hM_hi.trans (by
    have := hX_pow_mono (show (46 : ℝ) / 100 ≤ 1 by norm_num); simpa using this)
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_lo
  have hM100 : (10 ^ 25 : ℝ) ≤ (M : ℝ) :=
    hX14_ge.trans ((hX_pow_mono (by norm_num : (1 : ℝ) / 25 ≤ (1 : ℝ) / 4)).trans hM_ge_pow)
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hlogM_lo : lx / 4 ≤ Real.log (M : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hM_ge_pow
    rw [Real.log_rpow hX_pos] at h1
    linarith
  have hlogM_hi : Real.log (M : ℝ) ≤ lx := Real.log_le_log hM_pos hM_le_X
  have hlog2M_le : Real.log (2 * (M : ℝ)) + 1 ≤ 2 * lx := by
    have h1 : Real.log (2 * (M : ℝ)) = Real.log 2 + Real.log (M : ℝ) := Real.log_mul (by norm_num) hM_pos.ne'
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlog4M_le : Real.log (4 * (M : ℝ)) + 1 ≤ 2 * lx := by
    have h1 : Real.log (4 * (M : ℝ)) = Real.log 4 + Real.log (M : ℝ) := Real.log_mul (by norm_num) hM_pos.ne'
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; ring
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlog2M_nn : 0 ≤ Real.log (2 * (M : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (M : ℝ) := by linarith
    linarith [Real.log_nonneg this]
  -- Define all internal parameters
  set L : ℕ := Nat.sqrt (2 * M)
  set E_2 : ℕ := Nat.floor (lx ^ 25)
  set B_re : ℕ := Nat.floor (lx ^ 100)
  set B_sq : ℕ := Nat.floor (lx ^ 35)
  set T_B : ℕ := Nat.floor (lx ^ 120)
  set D₀ : ℕ := Nat.floor (lx ^ 230)
  set L_s : ℕ := Nat.floor (lx ^ 230)
  set R_cut : ℕ := L / L_s
  set R_small : ℕ := Nat.floor (lx ^ 640)
  set L_sq_div : ℕ := Nat.floor (lx ^ 200)
  set L_sq : ℕ := L / L_sq_div
  set K_prim : ℕ := Nat.floor (lx ^ 50)
  -- Bounds on `L = Nat.sqrt (2 * M)`
  have hL_sq_le : (L : ℝ) ^ 2 ≤ 2 * (M : ℝ) := by
    have h : L * L ≤ 2 * M := Nat.sqrt_le (2 * M)
    rw [sq]; exact_mod_cast h
  have hL_le : (L : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : (L : ℝ) ≤ Real.sqrt (2 * (M : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]; exact hL_sq_le
    have h2 : Real.sqrt (2 * (M : ℝ)) = Real.sqrt 2 * Real.sqrt (M : ℝ) := Real.sqrt_mul (by norm_num) _
    have h3 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h4 : Real.sqrt (M : ℝ) = (M : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    nlinarith [Real.sqrt_nonneg (M : ℝ)]
  have hL_ge : (M : ℝ) ^ ((1 : ℝ) / 2) ≤ (L : ℝ) := by
    have h2M : 2 * (M : ℝ) < ((L : ℝ) + 1) ^ 2 := by
      have : 2 * M < (L + 1) * (L + 1) := Nat.lt_succ_sqrt (2 * M)
      have hR : (2 * (M : ℝ)) < ((L + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR; nlinarith
    have hL10 : (10 : ℝ) ≤ (L : ℝ) := by
      have : 100 ≤ 2 * M := by
        have : (100 : ℝ) ≤ 2 * (M : ℝ) := by linarith
        exact_mod_cast this
      exact_mod_cast Nat.le_sqrt.mpr (by omega : 10 * 10 ≤ 2 * M)
    have hsq : (M : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hsq⟩
  have hL_ge_X18 : (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (L : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hM_ge_pow (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
    rw [← Real.rpow_mul hX_pos.le] at h1
    have h18 : (1 : ℝ) / 4 * ((1 : ℝ) / 2) = (1 : ℝ) / 8 := by norm_num
    rw [h18] at h1
    exact h1.trans hL_ge
  have hL_ge_poly : ∀ k : ℕ, k ≤ 5000 → 10 ^ 25 * (C_qls + 1) * lx ^ k ≤ (L : ℝ) := fun k hk =>
    (hPolyX k hk).trans ((hX_pow_mono (by norm_num : (1 : ℝ) / 25 ≤ (1 : ℝ) / 8)).trans hL_ge_X18)
  have hL1 : 1 ≤ L := by
    have h0 := hL_ge_poly 0 (by norm_num)
    simp only [pow_zero, mul_one] at h0
    have : (1 : ℝ) ≤ (L : ℝ) := by nlinarith only [h0, hC_pos]
    exact_mod_cast this
  -- Floor bounds helper for `lx ^ k` (`k >= 1`)
  have hfl : ∀ k : ℕ, 1 ≤ k → (lx ^ k) / 2 ≤ (Nat.floor (lx ^ k) : ℝ) ∧
      (Nat.floor (lx ^ k) : ℝ) ≤ lx ^ k ∧ 1 ≤ Nat.floor (lx ^ k) := fun k hk => by
    have h2 : (2 : ℝ) ≤ lx ^ k := by
      have h1 : lx ≤ lx ^ k := le_self_pow₀ (by linarith) (by omega)
      linarith
    have hb := half_le_floor_cast h2
    refine ⟨hb.1, hb.2, ?_⟩
    have : (1 : ℝ) ≤ (Nat.floor (lx ^ k) : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨hH_lo, hH_hi, _⟩ := hfl 14 (by norm_num)
  obtain ⟨hG₀_lo, hG₀_hi, hG₀_pos⟩ := hfl 25 (by norm_num)
  obtain ⟨hE2_lo, hE2_hi, hE2_pos⟩ := hfl 25 (by norm_num)
  obtain ⟨hBre_lo, hBre_hi, hBre_pos⟩ := hfl 100 (by norm_num)
  obtain ⟨hBsq_lo, hBsq_hi, hBsq_pos⟩ := hfl 35 (by norm_num)
  obtain ⟨hTB_lo, hTB_hi, hTB_pos⟩ := hfl 120 (by norm_num)
  obtain ⟨hD₀_lo, hD₀_hi, hD₀_pos⟩ := hfl 230 (by norm_num)
  obtain ⟨hLs_lo, hLs_hi, hLs_pos⟩ := hfl 230 (by norm_num)
  obtain ⟨hRs_lo, hRs_hi, hRs_pos⟩ := hfl 640 (by norm_num)
  obtain ⟨hLsqd_lo, hLsqd_hi, hLsqd_pos⟩ := hfl 200 (by norm_num)
  obtain ⟨hKp_lo, hKp_hi, hKp_pos⟩ := hfl 50 (by norm_num)
  -- `T_τ` lower bound
  have hTτ_lo : (lx / 4) ^ 20 / 2 ≤ (T_τ : ℝ) := by
    have h1 : (lx / 4) ^ 20 ≤ (Real.log (M : ℝ)) ^ 20 := pow_le_pow_left₀ (by positivity) hlogM_lo 20
    have h2 : (2 : ℝ) ≤ (Real.log (M : ℝ)) ^ 20 := by
      have h3 : (2 : ℝ) ≤ lx / 4 := by linarith
      have h4 : lx / 4 ≤ (lx / 4) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    exact (div_le_div_of_nonneg_right h1 (by norm_num)).trans (half_le_floor_cast h2).1
  have hTτ_pos : 1 ≤ T_τ := by
    have h1 : (1 : ℝ) ≤ (lx / 4) ^ 20 / 2 := by
      have h2 : (2 : ℝ) ≤ lx / 4 := by linarith
      have h3 : (2 : ℝ) ^ 20 ≤ (lx / 4) ^ 20 := pow_le_pow_left₀ (by norm_num) h2 20
      linarith [show (2 : ℝ) ^ 20 = 1048576 by norm_num]
    have : (1 : ℝ) ≤ (T_τ : ℝ) := h1.trans hTτ_lo
    exact_mod_cast this
  -- Ordering inequalities for `R_cut`, `L_sq`, `B_sq^2 * R_small <= R_cut`, `D₀ * (B_re * B_sq^2) <= R_small`
  have hLs_le_L : L_s ≤ L := by
    have h0 := hL_ge_poly 230 (by norm_num)
    have h1 : (L_s : ℝ) ≤ (L : ℝ) := hLs_hi.trans (by nlinarith only [h0, hC_pos, pow_nonneg hlx_pos.le 230])
    exact_mod_cast h1
  have hLsqd_le_L : L_sq_div ≤ L := by
    have h0 := hL_ge_poly 200 (by norm_num)
    have h1 : (L_sq_div : ℝ) ≤ (L : ℝ) := hLsqd_hi.trans (by nlinarith only [h0, hC_pos, pow_nonneg hlx_pos.le 200])
    exact_mod_cast h1
  have hRcut_pos : 1 ≤ R_cut := Nat.div_pos hLs_le_L hLs_pos
  have hLsq_pos : 1 ≤ L_sq := Nat.div_pos hLsqd_le_L hLsqd_pos
  have hLsq_le_L : L_sq ≤ L := Nat.div_le_self L L_sq_div
  have hRcut_hi : (R_cut : ℝ) ≤ 2 * (L : ℝ) / lx ^ 230 := by
    calc (R_cut : ℝ) ≤ (L : ℝ) / (L_s : ℝ) := nat_div_cast_le_div L L_s
      _ ≤ (L : ℝ) / (lx ^ 230 / 2) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hLs_lo
      _ = 2 * (L : ℝ) / lx ^ 230 := by ring
  have hRcut_lo : (L : ℝ) / (2 * lx ^ 230) ≤ (R_cut : ℝ) := by
    calc (L : ℝ) / (2 * lx ^ 230)
        ≤ (L : ℝ) / (2 * (L_s : ℝ)) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
      _ ≤ (R_cut : ℝ) := half_div_le_nat_div_cast hLs_pos hLs_le_L
  have hLsq_hi : (L_sq : ℝ) ≤ 2 * (L : ℝ) / lx ^ 200 := by
    calc (L_sq : ℝ) ≤ (L : ℝ) / (L_sq_div : ℝ) := nat_div_cast_le_div L L_sq_div
      _ ≤ (L : ℝ) / (lx ^ 200 / 2) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hLsqd_lo
      _ = 2 * (L : ℝ) / lx ^ 200 := by ring
  have hLsq_lo : (L : ℝ) / (2 * lx ^ 200) ≤ (L_sq : ℝ) := by
    calc (L : ℝ) / (2 * lx ^ 200)
        ≤ (L : ℝ) / (2 * (L_sq_div : ℝ)) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
      _ ≤ (L_sq : ℝ) := half_div_le_nat_div_cast hLsqd_pos hLsqd_le_L
  have hprod_le : B_sq ^ 2 * R_small ≤ R_cut := by
    have h1 : ((B_sq ^ 2 * R_small : ℕ) : ℝ) ≤ (R_cut : ℝ) := by
      push_cast
      have hlhs : (B_sq : ℝ) ^ 2 * (R_small : ℝ) ≤ lx ^ 710 := by
        calc (B_sq : ℝ) ^ 2 * (R_small : ℝ)
            ≤ (lx ^ 35) ^ 2 * lx ^ 640 :=
              mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hBsq_hi 2) hRs_hi (Nat.cast_nonneg _) (by positivity)
          _ = lx ^ 710 := by ring
      have hrhs : lx ^ 710 ≤ (L : ℝ) / (2 * lx ^ 230) := by
        rw [le_div_iff₀ (by positivity)]
        have h940 : lx ^ 710 * (2 * lx ^ 230) = 2 * lx ^ 940 := by ring
        rw [h940]
        have h0 := hL_ge_poly 940 (by norm_num)
        nlinarith only [h0, hC_pos, pow_nonneg hlx_pos.le 940]
      exact hlhs.trans (hrhs.trans hRcut_lo)
    exact_mod_cast h1
  have hRmin_ge : D₀ * (B_re * B_sq ^ 2) ≤ R_small := by
    have h1 : ((D₀ * (B_re * B_sq ^ 2) : ℕ) : ℝ) ≤ (R_small : ℝ) := by
      push_cast
      have hlhs : (D₀ : ℝ) * ((B_re : ℝ) * (B_sq : ℝ) ^ 2) ≤ lx ^ 400 := by
        calc (D₀ : ℝ) * ((B_re : ℝ) * (B_sq : ℝ) ^ 2)
            ≤ lx ^ 230 * (lx ^ 100 * (lx ^ 35) ^ 2) :=
              mul_le_mul hD₀_hi (mul_le_mul hBre_hi (pow_le_pow_left₀ (Nat.cast_nonneg _) hBsq_hi 2)
                (by positivity) (by positivity)) (by positivity) (by positivity)
          _ = lx ^ 400 := by ring
      have hrhs : lx ^ 400 ≤ lx ^ 640 / 2 := by
        have h240 : (2 : ℝ) ≤ lx ^ 240 := by
          have : lx ≤ lx ^ 240 := le_self_pow₀ (by linarith) (by norm_num)
          linarith
        have : lx ^ 400 * 2 ≤ lx ^ 400 * lx ^ 240 := mul_le_mul_of_nonneg_left h240 (by positivity)
        have hpow : lx ^ 400 * lx ^ 240 = lx ^ 640 := by ring
        linarith
      exact hlhs.trans (hrhs.trans hRs_lo)
    exact_mod_cast h1
  -- Reduce target to showing normalized RHS `<= (M : ℝ) ^ 2 / lx ^ 10`
  have hP1_ge4 : 4 ≤ boxP1 X := (box_params_ge hX100).1
  have hP1_pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  have hnorm_rel :
      |∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          let q := (detIm w₁ w₂).natAbs
          let q_odd := q / 2 ^ (q.factorization 2)
          if q_odd.divisors.card ≤ T_τ then
            boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z * dispC8 w₁ w₂ *
              (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
              (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
                (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ))
          else 0| =
      |∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          let q := (detIm w₁ w₂).natAbs
          let q_odd := q / 2 ^ (q.factorization 2)
          if q_odd.divisors.card ≤ T_τ then
            normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
              (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
              (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
                (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ))
          else 0| / (boxP1 X : ℝ) ^ 2 := by
    have hmul_eq :
        (∑ w₁ ∈ primaryPrimitiveSet M,
          ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            let q := (detIm w₁ w₂).natAbs
            let q_odd := q / 2 ^ (q.factorization 2)
            if q_odd.divisors.card ≤ T_τ then
              normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
                (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
                (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
                  (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ))
            else 0) =
        (boxP1 X : ℝ) ^ 2 *
          (∑ w₁ ∈ primaryPrimitiveSet M,
            ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
              let q := (detIm w₁ w₂).natAbs
              let q_odd := q / 2 ^ (q.factorization 2)
              if q_odd.divisors.card ≤ T_τ then
                boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z * dispC8 w₁ w₂ *
                  (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
                  (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
                    (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ))
              else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      dsimp only
      unfold normBoxF
      split_ifs <;> ring
    rw [hmul_eq, abs_mul, abs_of_nonneg (sq_nonneg (boxP1 X : ℝ)),
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hP1_pos.ne')]
  rw [hnorm_rel]
  suffices hnorm_goal :
      |∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          let q := (detIm w₁ w₂).natAbs
          let q_odd := q / 2 ^ (q.factorization 2)
          if q_odd.divisors.card ≤ T_τ then
            normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
              (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
              (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
                (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ))
          else 0| ≤ (M : ℝ) ^ 2 / lx ^ 10 by
    calc _ ≤ ((M : ℝ) ^ 2 / lx ^ 10) / (boxP1 X : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hnorm_goal (sq_nonneg _)
      _ = (M : ℝ) ^ 2 / ((boxP1 X : ℝ) ^ 2 * lx ^ 10) := by ring
  -- Now bound each of the 4 big blocks of `hMbd` by `(1 / 4) * M^2 / lx^10`!
  -- First collect simple upper bounds on all logarithms and auxiliary counts
  have hlogG_le : Real.log (G₀ : ℝ) + 1 ≤ lx := by
    have h1 : Real.log (G₀ : ℝ) ≤ 25 * Real.log lx := by
      have h := Real.log_le_log (by exact_mod_cast hG₀_pos) hG₀_hi
      rw [Real.log_pow] at h; push_cast at h; exact h
    have h2 : Real.log lx ≤ lx / 50 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < lx / 100 by positivity)
      rw [Real.log_div hlx_pos.ne' (by norm_num)] at h
      have h100 : Real.log 100 ≤ 5 := by
        have hlt : (100 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
        have hl := Real.log_le_log (by norm_num) hlt
        rw [Real.log_pow] at hl
        push_cast at hl; linarith only [hl, Real.log_two_lt_d9]
      linarith only [h, h100, hlx_ge10]
    linarith
  have hlogBsq_le : Real.log (B_sq : ℝ) + 1 ≤ lx := by
    have h1 : Real.log (B_sq : ℝ) ≤ 35 * Real.log lx := by
      have h := Real.log_le_log (by exact_mod_cast hBsq_pos) hBsq_hi
      rw [Real.log_pow] at h; push_cast at h; exact h
    have h2 : Real.log lx ≤ lx / 50 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < lx / 100 by positivity)
      rw [Real.log_div hlx_pos.ne' (by norm_num)] at h
      have h100 : Real.log 100 ≤ 5 := by
        have hlt : (100 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
        have hl := Real.log_le_log (by norm_num) hlt
        rw [Real.log_pow] at hl
        push_cast at hl; linarith only [hl, Real.log_two_lt_d9]
      linarith only [h, h100, hlx_ge10]
    linarith
  have hlogBre_le : Real.log (B_re : ℝ) + 1 ≤ lx := by
    have h1 : Real.log (B_re : ℝ) ≤ 100 * Real.log lx := by
      have h := Real.log_le_log (by exact_mod_cast hBre_pos) hBre_hi
      rw [Real.log_pow] at h; push_cast at h; exact h
    have h2 : Real.log lx ≤ lx / 150 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < lx / 200 by positivity)
      rw [Real.log_div hlx_pos.ne' (by norm_num)] at h
      have h200 : Real.log 200 ≤ 6 := by
        have hlt : (200 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
        have hl := Real.log_le_log (by norm_num) hlt
        rw [Real.log_pow] at hl
        push_cast at hl; linarith only [hl, Real.log_two_lt_d9]
      linarith only [h, h200, hlx_ge10]
    linarith
  have hemax_le : ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) ≤ 2 * lx := by
    have h1 := nat_log2_add_one_le hE2_pos
    have h2 : Real.log (E_2 : ℝ) ≤ lx - 1 := by
      have h := Real.log_le_log (by exact_mod_cast hE2_pos) hE2_hi
      rw [Real.log_pow] at h; push_cast at h
      have hll : Real.log lx ≤ lx / 50 := by
        have hb := Real.log_le_sub_one_of_pos (show 0 < lx / 100 by positivity)
        rw [Real.log_div hlx_pos.ne' (by norm_num)] at hb
        have h100 : Real.log 100 ≤ 5 := by
          have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 100) (by norm_num : (100 : ℝ) ≤ (2 : ℝ) ^ 7)
          rw [Real.log_pow] at hl; push_cast at hl; linarith only [hl, Real.log_two_lt_d9]
        linarith only [hb, h100, hlx_ge10]
      linarith
    linarith
  have h2emax_le : ((2 ^ (Nat.log 2 E_2) : ℕ) : ℝ) ≤ lx ^ 25 := by
    have : 2 ^ Nat.log 2 E_2 ≤ E_2 := Nat.pow_log_le_self 2 (by omega)
    exact (by exact_mod_cast this : ((2 ^ Nat.log 2 E_2 : ℕ) : ℝ) ≤ (E_2 : ℝ)).trans hE2_hi
  have hL_le_2M : L ≤ 2 * M := Nat.sqrt_le_self (2 * M)
  have hlogRcut1_le : ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) ≤ 4 * lx := by
    have h1 := nat_log2_add_one_le (Nat.succ_pos R_cut)
    have hRle : ((R_cut + 1 : ℕ) : ℝ) ≤ 4 * (M : ℝ) := by
      have hle1 : R_cut ≤ L := Nat.div_le_self _ _
      have : R_cut + 1 ≤ 4 * M := by omega
      exact_mod_cast this
    have hlog := Real.log_le_log (by positivity) hRle
    linarith only [h1, hlog, hlog4M_le]
  have hlogL1_le : ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ 4 * lx := by
    have h1 := nat_log2_add_one_le hL1
    have hLle : (L : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hL_le_2M
    have hlog := Real.log_le_log (by positivity) hLle
    linarith only [h1, hlog, hlog2M_le]
  -- Useful power-saving inequalities in terms of `M` and `X^(1/25)`:
  have hM14_ge : (X : ℝ) ^ ((1 : ℝ) / 16) ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (by positivity) hM_ge_pow (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
    rw [← Real.rpow_mul hX_pos.le] at h1
    have h16 : (1 : ℝ) / 4 * ((1 : ℝ) / 4) = (1 : ℝ) / 16 := by norm_num
    rwa [h16] at h1
  have hM14_poly : ∀ k : ℕ, k ≤ 5000 → 10 ^ 25 * (C_qls + 1) * lx ^ k ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := fun k hk =>
    (hPolyX k hk).trans ((hX_pow_mono (by norm_num : (1 : ℝ) / 25 ≤ (1 : ℝ) / 16)).trans hM14_ge)
  have hM199_ge : (X : ℝ) ^ ((1 : ℝ) / 25) ≤ (M : ℝ) ^ ((199 : ℝ) / 1000) := by
    have h1 := Real.rpow_le_rpow (by positivity) hM_ge_pow (by norm_num : (0 : ℝ) ≤ (199 : ℝ) / 1000)
    rw [← Real.rpow_mul hX_pos.le] at h1
    exact (hX_pow_mono (by norm_num : (1 : ℝ) / 25 ≤ (1 : ℝ) / 4 * ((199 : ℝ) / 1000))).trans h1
  have hM199_poly : ∀ k : ℕ, k ≤ 5000 → 10 ^ 25 * (C_qls + 1) * lx ^ k ≤ (M : ℝ) ^ ((199 : ℝ) / 1000) := fun k hk =>
    (hPolyX k hk).trans hM199_ge
  have hM_eq_34_14 : (M : ℝ) ^ ((3 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) = (M : ℝ) := by
    rw [← Real.rpow_add hM_pos]; norm_num
  have hM_eq_12_12 : (M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) = (M : ℝ) := by
    rw [← Real.rpow_add hM_pos]; norm_num
  have hM_pow_mono : ∀ {a b : ℝ}, a ≤ b → (M : ℝ) ^ a ≤ (M : ℝ) ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) h
  -- **BLOCK 1**: All 6 tail / add-back terms `<= (1 / 4) * M^2 / lx^10`
  have hBlock1 :
      4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_τ : ℝ) +
         (2 + 2 * (B_sq : ℝ) ^ 2) *
           (288 * (M : ℝ) * ((E_2 * R_cut : ℕ) : ℝ) * (Real.log ((E_2 * R_cut : ℕ) : ℝ) + 1) ^ 2 +
            2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ)) +
         1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ) +
         2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ) +
         1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_sq : ℝ) +
         (B_sq : ℝ) ^ 2 * (576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_B : ℝ))) ≤
      (1 / 4) * ((M : ℝ) ^ 2 / lx ^ 10) := by
    clear hMaster hPow hR₀ hX hX100 hX_ge1 hM_lo hM_hi hz hP1_ge4 hP1_pos hnorm_rel hprod_le hRmin_ge
    have h4G : 4 * (Real.log (G₀ : ℝ) + 1) ^ 2 ≤ 4 * lx ^ 2 := by
      have hnn : 0 ≤ Real.log (G₀ : ℝ) + 1 := by
        have h1 : (1 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG₀_pos
        linarith only [Real.log_nonneg h1]
      nlinarith only [hlogG_le, hnn]
    -- Each of the 7 subterms inside the parentheses is `<= (1 / 128) * M^2 / lx^12`
    have ht0 : 576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_τ : ℝ) ≤ (1 / 128) * ((M : ℝ) ^ 2 / lx ^ 12) := by
      have hnum : (Real.log (2 * (M : ℝ)) + 1) ^ 4 ≤ (2 * lx) ^ 4 := pow_le_pow_left₀ hlog2M_nn hlog2M_le 4
      have h1 : 576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_τ : ℝ) ≤
          576 * (M : ℝ) ^ 2 * (2 * lx) ^ 4 / ((lx / 4) ^ 20 / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity) hTτ_lo
      refine h1.trans ?_
      have heq : 576 * (M : ℝ) ^ 2 * (2 * lx) ^ 4 / ((lx / 4) ^ 20 / 2) =
          (576 * 16 * 2 * (4 : ℝ) ^ 20 / lx ^ 4) * ((M : ℝ) ^ 2 / lx ^ 12) := by field_simp [hlx_pos.ne']; ring
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have h4 : (10 ^ 15 : ℝ) ^ 4 ≤ lx ^ 4 := pow_le_pow_left₀ (by positivity) hlx_ge10 4
      linarith
    have ht1 : (2 + 2 * (B_sq : ℝ) ^ 2) *
        (288 * (M : ℝ) * ((E_2 * R_cut : ℕ) : ℝ) * (Real.log ((E_2 * R_cut : ℕ) : ℝ) + 1) ^ 2) ≤
        (1 / 128) * ((M : ℝ) ^ 2 / lx ^ 12) := by
      have hB2 : 2 + 2 * (B_sq : ℝ) ^ 2 ≤ 4 * lx ^ 70 := by
        have h1 : (B_sq : ℝ) ^ 2 ≤ (lx ^ 35) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hBsq_hi 2
        have h2 : (1 : ℝ) ≤ lx ^ 70 := one_le_pow₀ (by linarith only [hlx_ge10])
        linarith only [h1, h2, show (lx ^ 35) ^ 2 = lx ^ 70 by ring]
      have hER : ((E_2 * R_cut : ℕ) : ℝ) ≤ 4 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
        push_cast
        have h1 : (R_cut : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) := (Nat.cast_le.mpr (Nat.div_le_self L L_s)).trans hL_le
        have h2 : (E_2 : ℝ) * (R_cut : ℝ) ≤ lx ^ 25 * (2 * (L : ℝ) / lx ^ 230) :=
          mul_le_mul hE2_hi hRcut_hi (Nat.cast_nonneg _) (by positivity)
        have h3 : lx ^ 25 * (2 * (L : ℝ) / lx ^ 230) ≤ 2 * (L : ℝ) := by
          have : lx ^ 25 ≤ lx ^ 230 := pow_le_pow_right₀ (by linarith) (by norm_num)
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith only [this, Nat.cast_nonneg (α := ℝ) L]
        exact h2.trans (h3.trans (by linarith [hL_le]))
      have hlogER : Real.log ((E_2 * R_cut : ℕ) : ℝ) + 1 ≤ 2 * lx := by
        have hle : ((E_2 * R_cut : ℕ) : ℝ) ≤ 4 * (M : ℝ) := hER.trans (by
          have : (M : ℝ) ^ ((1 : ℝ) / 2) ≤ (M : ℝ) := by
            simpa using hM_pow_mono (show (1 : ℝ) / 2 ≤ 1 by norm_num)
          linarith)
        have hpos : (0 : ℝ) < ((E_2 * R_cut : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hE2_pos hRcut_pos
        linarith [Real.log_le_log hpos hle]
      have hlogER_nn : 0 ≤ Real.log ((E_2 * R_cut : ℕ) : ℝ) + 1 := by
        have : (1 : ℝ) ≤ ((E_2 * R_cut : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hE2_pos hRcut_pos
        linarith [Real.log_nonneg this]
      have h1 : (2 + 2 * (B_sq : ℝ) ^ 2) *
          (288 * (M : ℝ) * ((E_2 * R_cut : ℕ) : ℝ) * (Real.log ((E_2 * R_cut : ℕ) : ℝ) + 1) ^ 2) ≤
          (4 * lx ^ 70) * (288 * (M : ℝ) * (4 * (M : ℝ) ^ ((1 : ℝ) / 2)) * (2 * lx) ^ 2) := by
        refine mul_le_mul hB2 ?_ (by positivity) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hER (by positivity))
          (pow_le_pow_left₀ hlogER_nn hlogER 2) (by positivity) (by positivity)
      refine h1.trans ?_
      have heq : (4 * lx ^ 70) * (288 * (M : ℝ) * (4 * (M : ℝ) ^ ((1 : ℝ) / 2)) * (2 * lx) ^ 2) =
          ((18432 * lx ^ 84) * ((M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2))) / lx ^ 12 := by field_simp [hlx_pos.ne']; ring
      rw [heq, show (1 / 128 : ℝ) * ((M : ℝ) ^ 2 / lx ^ 12) = ((1 / 128 : ℝ) * (M : ℝ) ^ 2) / lx ^ 12 by ring]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hM12 : 18432 * lx ^ 84 ≤ (1 / 128) * (M : ℝ) ^ ((1 : ℝ) / 2) := by
        have h0 := hM14_poly 84 (by norm_num)
        have hge : (M : ℝ) ^ ((1 : ℝ) / 4) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := hM_pow_mono (by norm_num)
        nlinarith only [h0, hge, hC_pos, pow_nonneg hlx_pos.le 84]
      have hm := mul_le_mul_of_nonneg_right hM12 (show 0 ≤ (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) by positivity)
      have hMsq : (M : ℝ) ^ ((1 : ℝ) / 2) * ((M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2)) = (M : ℝ) ^ 2 := by
        calc _ = (M : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2)) := by ring
          _ = (M : ℝ) * (M : ℝ) := by rw [hM_eq_12_12]
          _ = (M : ℝ) ^ 2 := by ring
      linarith only [hm, hMsq]
    have ht3 : (2 + 2 * (B_sq : ℝ) ^ 2) *
        (2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ)) ≤
        (1 / 128) * ((M : ℝ) ^ 2 / lx ^ 12) := by
      have hB2 : 2 + 2 * (B_sq : ℝ) ^ 2 ≤ 4 * lx ^ 70 := by
        have h1 : (B_sq : ℝ) ^ 2 ≤ (lx ^ 35) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hBsq_hi 2
        have h2 : (1 : ℝ) ≤ lx ^ 70 := one_le_pow₀ (by linarith only [hlx_ge10])
        linarith only [h1, h2, show (lx ^ 35) ^ 2 = lx ^ 70 by ring]
      have h1 : (2 + 2 * (B_sq : ℝ) ^ 2) *
          (2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ)) ≤
          (4 * lx ^ 70) * (2304 * (M : ℝ) ^ 2 * (2 * lx) ^ 4 / (lx ^ 100 / 2)) :=
        mul_le_mul hB2 (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2M_nn hlog2M_le 4) (by positivity))
          (by positivity) hBre_lo) (by positivity) (by positivity)
      refine h1.trans ?_
      have heq : (4 * lx ^ 70) * (2304 * (M : ℝ) ^ 2 * (2 * lx) ^ 4 / (lx ^ 100 / 2)) =
          (294912 / lx ^ 14) * ((M : ℝ) ^ 2 / lx ^ 12) := by field_simp [hlx_pos.ne']; ring
      rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : lx ≤ lx ^ 14 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have ht2 : 1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ) ≤
        (1 / 128) * ((M : ℝ) ^ 2 / lx ^ 12) := by
      have h1 : 1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ) ≤
          1152 * (M : ℝ) ^ 2 * (2 * lx) ^ 2 / (lx ^ 25 / 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2M_nn hlog2M_le 2) (by positivity))
          (by positivity) hE2_lo
      refine h1.trans ?_
      have heq : 1152 * (M : ℝ) ^ 2 * (2 * lx) ^ 2 / (lx ^ 25 / 2) =
          (9216 / lx ^ 11) * ((M : ℝ) ^ 2 / lx ^ 12) := by field_simp [hlx_pos.ne']; ring
      rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : lx ≤ lx ^ 11 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have ht4 : 2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ) ≤
        (1 / 128) * ((M : ℝ) ^ 2 / lx ^ 12) := by
      have h1 : 2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ) ≤
          2304 * (M : ℝ) ^ 2 * (2 * lx) ^ 10 / (lx ^ 35 / 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2M_nn hlog2M_le 10) (by positivity))
          (by positivity) hBsq_lo
      refine h1.trans ?_
      have heq : 2304 * (M : ℝ) ^ 2 * (2 * lx) ^ 10 / (lx ^ 35 / 2) =
          (4718592 / lx ^ 13) * ((M : ℝ) ^ 2 / lx ^ 12) := by field_simp [hlx_pos.ne']; ring
      rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : lx ≤ lx ^ 13 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have ht5 : 1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_sq : ℝ) ≤
        (1 / 128) * ((M : ℝ) ^ 2 / lx ^ 12) := by
      have h1 : 1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_sq : ℝ) ≤
          1152 * (M : ℝ) ^ 2 * (2 * lx) ^ 2 / (lx ^ 35 / 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2M_nn hlog2M_le 2) (by positivity))
          (by positivity) hBsq_lo
      refine h1.trans ?_
      have heq : 1152 * (M : ℝ) ^ 2 * (2 * lx) ^ 2 / (lx ^ 35 / 2) =
          (9216 / lx ^ 21) * ((M : ℝ) ^ 2 / lx ^ 12) := by field_simp [hlx_pos.ne']; ring
      rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : lx ≤ lx ^ 21 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have ht6 : (B_sq : ℝ) ^ 2 * (576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_B : ℝ)) ≤
        (1 / 128) * ((M : ℝ) ^ 2 / lx ^ 12) := by
      have h1 : (B_sq : ℝ) ^ 2 * (576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_B : ℝ)) ≤
          (lx ^ 35) ^ 2 * (576 * (M : ℝ) ^ 2 * (2 * lx) ^ 4 / (lx ^ 120 / 2)) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hBsq_hi 2)
          (div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2M_nn hlog2M_le 4) (by positivity))
            (by positivity) hTB_lo) (by positivity) (by positivity)
      refine h1.trans ?_
      have heq : (lx ^ 35) ^ 2 * (576 * (M : ℝ) ^ 2 * (2 * lx) ^ 4 / (lx ^ 120 / 2)) =
          (18432 / lx ^ 34) * ((M : ℝ) ^ 2 / lx ^ 12) := by field_simp [hlx_pos.ne']; ring
      rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : lx ≤ lx ^ 34 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have hsum_in :
        (576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_τ : ℝ) +
         (2 + 2 * (B_sq : ℝ) ^ 2) *
           (288 * (M : ℝ) * ((E_2 * R_cut : ℕ) : ℝ) * (Real.log ((E_2 * R_cut : ℕ) : ℝ) + 1) ^ 2 +
            2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ)) +
         1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ) +
         2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ) +
         1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_sq : ℝ) +
         (B_sq : ℝ) ^ 2 * (576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_B : ℝ))) ≤
        (1 / 16) * ((M : ℝ) ^ 2 / lx ^ 12) := by
      have hdist : (2 + 2 * (B_sq : ℝ) ^ 2) *
          (288 * (M : ℝ) * ((E_2 * R_cut : ℕ) : ℝ) * (Real.log ((E_2 * R_cut : ℕ) : ℝ) + 1) ^ 2 +
           2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ)) =
          (2 + 2 * (B_sq : ℝ) ^ 2) * (288 * (M : ℝ) * ((E_2 * R_cut : ℕ) : ℝ) * (Real.log ((E_2 * R_cut : ℕ) : ℝ) + 1) ^ 2) +
          (2 + 2 * (B_sq : ℝ) ^ 2) * (2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ)) := by ring
      rw [hdist]
      have hnn : 0 ≤ (M : ℝ) ^ 2 / lx ^ 12 := by positivity
      linarith
    have hnn_in : 0 ≤
        (576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_τ : ℝ) +
         (2 + 2 * (B_sq : ℝ) ^ 2) *
           (288 * (M : ℝ) * ((E_2 * R_cut : ℕ) : ℝ) * (Real.log ((E_2 * R_cut : ℕ) : ℝ) + 1) ^ 2 +
            2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ)) +
         1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ) +
         2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ) +
         1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_sq : ℝ) +
         (B_sq : ℝ) ^ 2 * (576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_B : ℝ))) := by
      have hlogER_nn : 0 ≤ Real.log ((E_2 * R_cut : ℕ) : ℝ) + 1 := by
        have : (1 : ℝ) ≤ ((E_2 * R_cut : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hE2_pos hRcut_pos
        linarith [Real.log_nonneg this]
      positivity
    calc _ ≤ (4 * lx ^ 2) * ((1 / 16) * ((M : ℝ) ^ 2 / lx ^ 12)) :=
          mul_le_mul h4G hsum_in hnn_in (by positivity)
      _ = (1 / 4) * ((M : ℝ) ^ 2 / lx ^ 10) := by field_simp [hlx_pos.ne']; ring
  -- Useful shared bounds for Blocks 2 & 3 (`gridCount`, `D_max`, `Q_max`, `q_im_max`)
  have hN_le : (gridCount L L_sq : ℝ) ≤ 8 * lx ^ 200 := by
    unfold gridCount
    have h1 : ((2 * L / L_sq + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) / (L_sq : ℝ) + 1 := by
      have hdiv := nat_div_cast_le_div (2 * L) L_sq
      push_cast at hdiv ⊢
      linarith only [hdiv]
    have h2 : 2 * (L : ℝ) / (L_sq : ℝ) ≤ 4 * lx ^ 200 := by
      calc 2 * (L : ℝ) / (L_sq : ℝ)
          ≤ 2 * (L : ℝ) / ((L : ℝ) / (2 * lx ^ 200)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hLsq_lo
        _ = 4 * lx ^ 200 := by field_simp [(by exact_mod_cast hL1 : (0 : ℝ) < (L : ℝ)).ne']; ring
    have h3 : (1 : ℝ) ≤ 4 * lx ^ 200 := by
      have : (1 : ℝ) ≤ lx ^ 200 := one_le_pow₀ (by linarith)
      linarith
    linarith only [h1, h2, h3]
  have hDmax_le : ((2 * M / R_cut : ℕ) : ℝ) ≤ 4 * (M : ℝ) ^ ((1 : ℝ) / 2) * lx ^ 230 := by
    have h1 := nat_div_cast_le_div (2 * M) R_cut
    have h2 : ((2 * M : ℕ) : ℝ) / (R_cut : ℝ) ≤ 2 * (M : ℝ) / ((L : ℝ) / (2 * lx ^ 230)) := by
      push_cast; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hRcut_lo
    have h3 : 2 * (M : ℝ) / ((L : ℝ) / (2 * lx ^ 230)) ≤ 4 * (M : ℝ) ^ ((1 : ℝ) / 2) * lx ^ 230 := by
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
      rw [div_div_eq_mul_div, div_le_iff₀ hLpos]
      calc 2 * (M : ℝ) * (2 * lx ^ 230)
          = 4 * ((M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2)) * lx ^ 230 := by rw [hM_eq_12_12]; ring
        _ ≤ 4 * (M : ℝ) ^ ((1 : ℝ) / 2) * lx ^ 230 * (L : ℝ) := by
            have := mul_le_mul_of_nonneg_left hL_ge (show 0 ≤ 4 * (M : ℝ) ^ ((1 : ℝ) / 2) * lx ^ 230 by positivity)
            linarith
    exact h1.trans (h2.trans h3)
  have hlogDmax_le : Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2 ≤ 4 * lx := by
    have hle : (((2 * M / R_cut) + 1 : ℕ) : ℝ) ≤ 4 * (M : ℝ) := by
      have : 2 * M / R_cut + 1 ≤ 4 * M := by have := Nat.div_le_self (2 * M) R_cut; omega
      exact_mod_cast this
    have hlog := Real.log_le_log (by positivity) hle
    linarith
  have hQmax_le : ((2 ^ (Nat.log 2 E_2 + 4) * G₀ * B_re * K_prim : ℕ) : ℝ) ≤ 16 * lx ^ 200 := by
    push_cast
    have hpow4 : ((2 ^ (Nat.log 2 E_2 + 4) : ℕ) : ℝ) = 16 * ((2 ^ (Nat.log 2 E_2) : ℕ) : ℝ) := by
      rw [pow_add]; push_cast; ring
    rw [show (2 : ℝ) ^ (Nat.log 2 E_2 + 4) = ((2 ^ (Nat.log 2 E_2 + 4) : ℕ) : ℝ) by push_cast; ring, hpow4]
    have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left h2emax_le (by norm_num : (0 : ℝ) ≤ 16)) hG₀_hi (Nat.cast_nonneg _) (by positivity)
    have hm2 := mul_le_mul hm1 hBre_hi (Nat.cast_nonneg _) (by positivity)
    have hm3 := mul_le_mul hm2 hKp_hi (Nat.cast_nonneg _) (by positivity)
    linarith [show 16 * lx ^ 25 * lx ^ 25 * lx ^ 100 * lx ^ 50 = 16 * lx ^ 200 by ring]
  -- **BLOCK 2**: Regime A total bound `<= (1 / 4) * M^2 / lx^10`
  have hBlock2 :
      16 * (M : ℝ) *
        (4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
          (12 * Real.sqrt ((6 * (H : ℝ) + 39) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
            (Real.log (2 * (M : ℝ)) + 1) ^ 2) +
         4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
          (18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) +
         4 * ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
          (18 * (4 * (L : ℝ) * (L_sq : ℝ) * (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 1) +
            2 * ((2 * M / R_cut : ℕ) : ℝ))) +
         4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
          (384 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / Real.sqrt (K_prim : ℝ)) +
         8 * ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
          ((gridCount L L_sq : ℝ) ^ 2) * (B_re : ℝ) * (K_prim : ℝ) *
          (((2 ^ (Nat.log 2 E_2 + 4) * G₀ * B_re * K_prim : ℕ) : ℝ) ^ 2 *
            (4 * ((L_sq : ℝ) + 1) * Real.sqrt ((2 * M / R_cut : ℕ) : ℝ) *
                (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2) +
              ((2 * M / R_cut : ℕ) : ℝ) * Real.sqrt ((2 * M / R_cut : ℕ) : ℝ) *
                (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2) ^ 2) +
           (L_sq : ℝ) * ((2 ^ (Nat.log 2 E_2 + 4) * G₀ * B_re * K_prim : ℕ) : ℝ) *
             (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1))) ≤
      (1 / 4) * ((M : ℝ) ^ 2 / lx ^ 10) := by
    clear hMaster hPow hR₀ hX hX100 hX_ge1 hM_lo hM_hi hz hP1_ge4 hP1_pos hnorm_rel hprod_le hRmin_ge hBlock1
    -- Show each of the 5 inner terms is `<= (1 / 320) * M / lx^10`
    have h4G : 4 * (Real.log (G₀ : ℝ) + 1) ^ 2 ≤ 4 * lx ^ 2 := by
      have hnn : 0 ≤ Real.log (G₀ : ℝ) + 1 := by
        have h1 : (1 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG₀_pos
        linarith only [Real.log_nonneg h1]
      nlinarith only [hlogG_le, hnn]
    have hsqrt_partA : Real.sqrt ((6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) ≤
        8 * (M : ℝ) / lx ^ 93 := by
      have hH42 : 6 * (H : ℝ) + 42 ≤ 8 * lx ^ 14 := by
        have : (42 : ℝ) ≤ 2 * lx ^ 14 := by
          have : lx ≤ lx ^ 14 := le_self_pow₀ (by linarith) (by norm_num)
          linarith
        linarith
      have hLLsq : (L : ℝ) * (L_sq : ℝ) ≤ 4 * (M : ℝ) / lx ^ 200 := by
        calc (L : ℝ) * (L_sq : ℝ)
            ≤ (L : ℝ) * (2 * (L : ℝ) / lx ^ 200) := mul_le_mul_of_nonneg_left hLsq_hi (Nat.cast_nonneg _)
          _ = 2 * (L : ℝ) ^ 2 / lx ^ 200 := by ring
          _ ≤ 2 * (2 * (M : ℝ)) / lx ^ 200 := div_le_div_of_nonneg_right (by linarith [hL_sq_le]) (by positivity)
          _ = 4 * (M : ℝ) / lx ^ 200 := by ring
      have hin : (6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ) ≤ (8 * (M : ℝ) / lx ^ 93) ^ 2 := by
        calc (6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)
            = (6 * (H : ℝ) + 42) * ((L : ℝ) * (L_sq : ℝ)) * (M : ℝ) := by ring
          _ ≤ (8 * lx ^ 14) * (4 * (M : ℝ) / lx ^ 200) * (M : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hH42 hLLsq (by positivity) (by positivity)) hM_pos.le
          _ = 32 * (M : ℝ) ^ 2 / lx ^ 186 := by field_simp [hlx_pos.ne']; ring
          _ ≤ 64 * (M : ℝ) ^ 2 / lx ^ 186 := div_le_div_of_nonneg_right (by linarith only [sq_nonneg (M : ℝ), hM_pos]) (by positivity)
          _ = (8 * (M : ℝ) / lx ^ 93) ^ 2 := by ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hin⟩
    have ha1 : 4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (12 * Real.sqrt ((6 * (H : ℝ) + 39) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) ≤
        (1 / 320) * ((M : ℝ) / lx ^ 10) := by
      have hs : Real.sqrt ((6 * (H : ℝ) + 39) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) ≤ 8 * (M : ℝ) / lx ^ 93 :=
        (Real.sqrt_le_sqrt (by
          have : (6 * (H : ℝ) + 39) ≤ 6 * (H : ℝ) + 42 := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this
            (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hM_pos.le)).trans hsqrt_partA
      have h1 : 4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
          (12 * Real.sqrt ((6 * (H : ℝ) + 39) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) ≤
          (4 * lx ^ 2) * (12 * (8 * (M : ℝ) / lx ^ 93) * (2 * lx) ^ 2) :=
        mul_le_mul h4G (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num))
          (pow_le_pow_left₀ hlog2M_nn hlog2M_le 2) (by positivity) (by positivity)) (by positivity) (by positivity)
      refine h1.trans ?_
      have heq : (4 * lx ^ 2) * (12 * (8 * (M : ℝ) / lx ^ 93) * (2 * lx) ^ 2) =
          (1536 / lx ^ 79) * ((M : ℝ) / lx ^ 10) := by field_simp [hlx_pos.ne']; ring
      rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : lx ≤ lx ^ 79 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have ha2 : 4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) ≤
        (1 / 320) * ((M : ℝ) / lx ^ 10) := by
      have hs : Real.sqrt ((L : ℝ) * (M : ℝ)) ≤ 2 * (M : ℝ) ^ ((3 : ℝ) / 4) := by
        have hin : (L : ℝ) * (M : ℝ) ≤ (2 * (M : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 := by
          have h1 : (L : ℝ) * (M : ℝ) ≤ (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) * (M : ℝ) :=
            mul_le_mul_of_nonneg_right hL_le hM_pos.le
          have h2 : (2 * (M : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = 4 * (M : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hM_pos.le]; norm_num
          have h3 : (M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) = (M : ℝ) ^ ((3 : ℝ) / 2) := by
            conv_lhs => arg 2; rw [← Real.rpow_one (M : ℝ)]
            rw [← Real.rpow_add hM_pos]; norm_num
          linarith [show (0 : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 2) by positivity]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hin⟩
      have h1 : 4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
          (18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) ≤
          (4 * lx ^ 2) * (18 * (2 * (M : ℝ) ^ ((3 : ℝ) / 4)) * (2 * lx) ^ 2) :=
        mul_le_mul h4G (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num))
          (pow_le_pow_left₀ hlog2M_nn hlog2M_le 2) (by positivity) (by positivity)) (by positivity) (by positivity)
      refine h1.trans ?_
      have heq : (4 * lx ^ 2) * (18 * (2 * (M : ℝ) ^ ((3 : ℝ) / 4)) * (2 * lx) ^ 2) =
          ((576 * lx ^ 14) * (M : ℝ) ^ ((3 : ℝ) / 4)) / lx ^ 10 := by field_simp [hlx_pos.ne']; ring
      rw [heq, show (1 / 320 : ℝ) * ((M : ℝ) / lx ^ 10) = ((1 / 320 : ℝ) * (M : ℝ)) / lx ^ 10 by ring]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hle : 576 * lx ^ 14 ≤ (1 / 320) * (M : ℝ) ^ ((1 : ℝ) / 4) := by
        have h0 := hM14_poly 14 (by norm_num); nlinarith only [h0, hC_pos, pow_nonneg hlx_pos.le 14]
      have hm := mul_le_mul_of_nonneg_right hle (show 0 ≤ (M : ℝ) ^ ((3 : ℝ) / 4) by positivity)
      nlinarith only [hm, hM_eq_34_14]
    have ha3 : 4 * ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (18 * (4 * (L : ℝ) * (L_sq : ℝ) * (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 1) +
          2 * ((2 * M / R_cut : ℕ) : ℝ))) ≤
        (1 / 320) * ((M : ℝ) / lx ^ 10) := by
      have hLLsq : (L : ℝ) * (L_sq : ℝ) ≤ 4 * (M : ℝ) / lx ^ 200 := by
        calc (L : ℝ) * (L_sq : ℝ) ≤ (L : ℝ) * (2 * (L : ℝ) / lx ^ 200) := mul_le_mul_of_nonneg_left hLsq_hi (Nat.cast_nonneg _)
          _ = 2 * (L : ℝ) ^ 2 / lx ^ 200 := by ring
          _ ≤ 2 * (2 * (M : ℝ)) / lx ^ 200 := div_le_div_of_nonneg_right (by linarith [hL_sq_le]) (by positivity)
          _ = 4 * (M : ℝ) / lx ^ 200 := by ring
      have hD_le_M : ((2 * M / R_cut : ℕ) : ℝ) ≤ (M : ℝ) / lx ^ 200 := by
        refine hDmax_le.trans ?_
        rw [le_div_iff₀ (by positivity)]
        have h1 : 4 * (M : ℝ) ^ ((1 : ℝ) / 2) * lx ^ 230 * lx ^ 200 =
            (4 * lx ^ 430) * (M : ℝ) ^ ((1 : ℝ) / 2) := by ring
        rw [h1]
        have h2 : 4 * lx ^ 430 ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := by
          have h0 := hM14_poly 430 (by norm_num)
          have hge := hM_pow_mono (show (1 : ℝ) / 4 ≤ (1 : ℝ) / 2 by norm_num)
          nlinarith only [h0, hge, hC_pos, pow_nonneg hlx_pos.le 430]
        have hm := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (M : ℝ) ^ ((1 : ℝ) / 2) by positivity)
        linarith [hm, hM_eq_12_12]
      have hlog1_nn : 0 ≤ Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (((2 * M / R_cut) + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (2 * M / R_cut))
        linarith [Real.log_nonneg this]
      have hin : 18 * (4 * (L : ℝ) * (L_sq : ℝ) * (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 1) +
            2 * ((2 * M / R_cut : ℕ) : ℝ)) ≤ 1200 * (M : ℝ) / lx ^ 199 := by
        have h1 : 4 * (L : ℝ) * (L_sq : ℝ) * (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 1) ≤
            4 * (4 * (M : ℝ) / lx ^ 200) * (4 * lx) := by
          have : 4 * (L : ℝ) * (L_sq : ℝ) = 4 * ((L : ℝ) * (L_sq : ℝ)) := by ring
          rw [this]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hLLsq (by norm_num)) (by linarith [hlogDmax_le]) hlog1_nn (by positivity)
        have h2 : 4 * (4 * (M : ℝ) / lx ^ 200) * (4 * lx) = 64 * ((M : ℝ) / lx ^ 199) := by field_simp [hlx_pos.ne']; ring
        have h3 : (M : ℝ) / lx ^ 200 ≤ (M : ℝ) / lx ^ 199 :=
          div_le_div_of_nonneg_left hM_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [hlx_ge10]) (by norm_num))
        have h4 : 1200 * (M : ℝ) / lx ^ 199 = 1200 * ((M : ℝ) / lx ^ 199) := by ring
        have hnn : 0 ≤ (M : ℝ) / lx ^ 199 := by positivity
        linarith only [h1, h2, h3, h4, hD_le_M, hnn]
      have hpref : 4 * ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 ≤ 8 * lx ^ 3 := by
        have hlogG_nn : 0 ≤ Real.log (G₀ : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG₀_pos
          linarith [Real.log_nonneg this]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hemax_le (by norm_num : (0 : ℝ) ≤ 4))
          (pow_le_pow_left₀ hlogG_nn hlogG_le 2) (by positivity) (by positivity)
        linarith [show 4 * (2 * lx) * lx ^ 2 = 8 * lx ^ 3 by ring]
      have h1 := mul_le_mul hpref hin (by positivity) (by positivity)
      refine h1.trans ?_
      have heq : (8 * lx ^ 3) * (1200 * (M : ℝ) / lx ^ 199) = (9600 / lx ^ 186) * ((M : ℝ) / lx ^ 10) := by
        field_simp [hlx_pos.ne']; ring
      rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : lx ≤ lx ^ 186 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have ha4 : 4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (384 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / Real.sqrt (K_prim : ℝ)) ≤
        (1 / 320) * ((M : ℝ) / lx ^ 10) := by
      have hsqK : lx ^ 25 / 2 ≤ Real.sqrt (K_prim : ℝ) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
        have : (lx ^ 25 / 2) ^ 2 = lx ^ 50 / 4 := by ring
        linarith [hKp_lo]
      have hlog4M_nn : 0 ≤ Real.log (4 * (M : ℝ)) + 1 := by
        have : (1 : ℝ) ≤ 4 * (M : ℝ) := by linarith
        linarith [Real.log_nonneg this]
      have h1 : 4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
          (384 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / Real.sqrt (K_prim : ℝ)) ≤
          (4 * lx ^ 2) * (384 * (M : ℝ) * (2 * lx) ^ 4 / (lx ^ 25 / 2)) :=
        mul_le_mul h4G (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog4M_nn hlog4M_le 4) (by positivity))
          (by positivity) hsqK) (by positivity) (by positivity)
      refine h1.trans ?_
      have heq : (4 * lx ^ 2) * (384 * (M : ℝ) * (2 * lx) ^ 4 / (lx ^ 25 / 2)) =
          (49152 / lx ^ 9) * ((M : ℝ) / lx ^ 10) := by field_simp [hlx_pos.ne']; ring
      rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : lx ≤ lx ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have ha5 : 8 * ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        ((gridCount L L_sq : ℝ) ^ 2) * (B_re : ℝ) * (K_prim : ℝ) *
        (((2 ^ (Nat.log 2 E_2 + 4) * G₀ * B_re * K_prim : ℕ) : ℝ) ^ 2 *
          (4 * ((L_sq : ℝ) + 1) * Real.sqrt ((2 * M / R_cut : ℕ) : ℝ) *
              (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2) +
            ((2 * M / R_cut : ℕ) : ℝ) * Real.sqrt ((2 * M / R_cut : ℕ) : ℝ) *
              (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2) ^ 2) +
         (L_sq : ℝ) * ((2 ^ (Nat.log 2 E_2 + 4) * G₀ * B_re * K_prim : ℕ) : ℝ) *
           (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1)) ≤
        (1 / 320) * ((M : ℝ) / lx ^ 10) := by
      have hsqrtD : Real.sqrt ((2 * M / R_cut : ℕ) : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 4) * lx ^ 115 := by
        rw [Real.sqrt_le_left (by positivity)]
        have hsq : (2 * (M : ℝ) ^ ((1 : ℝ) / 4) * lx ^ 115) ^ 2 = 4 * (M : ℝ) ^ ((1 : ℝ) / 2) * lx ^ 230 := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hM_pos.le,
            show ((1 : ℝ) / 4) * (2 : ℕ) = (1 : ℝ) / 2 by norm_num]; ring
        rw [hsq]; exact hDmax_le
      have hLsq1_le : (L_sq : ℝ) + 1 ≤ 4 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : (L_sq : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) := (Nat.cast_le.mpr hLsq_le_L).trans hL_le
        have h2 : (1 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
        linarith
      have hM12_14 : (M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 4) = (M : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hM_pos]; norm_num
      have hterm1 : 4 * ((L_sq : ℝ) + 1) * Real.sqrt ((2 * M / R_cut : ℕ) : ℝ) *
          (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2) ≤ 128 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 116 := by
        have h1 : 4 * ((L_sq : ℝ) + 1) * Real.sqrt ((2 * M / R_cut : ℕ) : ℝ) ≤
            32 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 115 := by
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left hLsq1_le (by norm_num : (0 : ℝ) ≤ 4))
            hsqrtD (Real.sqrt_nonneg _) (by positivity)
          calc _ ≤ (4 * (4 * (M : ℝ) ^ ((1 : ℝ) / 2))) * (2 * (M : ℝ) ^ ((1 : ℝ) / 4) * lx ^ 115) := hm
            _ = 32 * ((M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 4)) * lx ^ 115 := by ring
            _ = 32 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 115 := by rw [hM12_14]
        have hlog2_nn : 0 ≤ Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2 := by
          have : (1 : ℝ) ≤ (((2 * M / R_cut) + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (2 * M / R_cut))
          linarith [Real.log_nonneg this]
        calc _ ≤ (32 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 115) * (4 * lx) :=
              mul_le_mul h1 hlogDmax_le hlog2_nn (by positivity)
          _ = 128 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 116 := by ring
      have hterm2 : ((2 * M / R_cut : ℕ) : ℝ) * Real.sqrt ((2 * M / R_cut : ℕ) : ℝ) *
          (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2) ^ 2 ≤ 128 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 347 := by
        have hlog2_nn : 0 ≤ Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2 := by
          have : (1 : ℝ) ≤ (((2 * M / R_cut) + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (2 * M / R_cut))
          linarith [Real.log_nonneg this]
        have hm := mul_le_mul (mul_le_mul hDmax_le hsqrtD (Real.sqrt_nonneg _) (by positivity))
          (pow_le_pow_left₀ hlog2_nn hlogDmax_le 2) (by positivity) (by positivity)
        calc _ ≤ (4 * (M : ℝ) ^ ((1 : ℝ) / 2) * lx ^ 230 * (2 * (M : ℝ) ^ ((1 : ℝ) / 4) * lx ^ 115)) * (4 * lx) ^ 2 := hm
          _ = 128 * ((M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 4)) * lx ^ 347 := by ring
          _ = 128 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 347 := by rw [hM12_14]
      have hterm3 : (L_sq : ℝ) * ((2 ^ (Nat.log 2 E_2 + 4) * G₀ * B_re * K_prim : ℕ) : ℝ) *
          (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1) ≤
          32 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 351 := by
        have hLsq_34 : (L_sq : ℝ) ≤ 2 * (M : ℝ) ^ ((3 : ℝ) / 4) := by
          have h1 : (L_sq : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) := (Nat.cast_le.mpr hLsq_le_L).trans hL_le
          have h2 := hM_pow_mono (show (1 : ℝ) / 2 ≤ (3 : ℝ) / 4 by norm_num)
          linarith
        have hsqBre : Real.sqrt (B_re : ℝ) ≤ lx ^ 50 := by
          rw [Real.sqrt_le_left (by positivity)]
          linarith [hBre_hi, show (lx ^ 50) ^ 2 = lx ^ 100 by ring]
        have hlogBre_nn : 0 ≤ Real.log (B_re : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (B_re : ℝ) := by exact_mod_cast hBre_pos
          linarith [Real.log_nonneg this]
        have hm1 := mul_le_mul hLsq_34 hQmax_le (Nat.cast_nonneg _) (by positivity)
        have hm2 := mul_le_mul hm1 hBre_hi (Nat.cast_nonneg _) (by positivity)
        have hm3 := mul_le_mul hm2 hsqBre (Real.sqrt_nonneg _) (by positivity)
        have hm4 := mul_le_mul hm3 hlogBre_le hlogBre_nn (by positivity)
        linarith [show 2 * (M : ℝ) ^ ((3 : ℝ) / 4) * (16 * lx ^ 200) * lx ^ 100 * lx ^ 50 * lx =
          32 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 351 by ring]
      have hbracket :
          (((2 ^ (Nat.log 2 E_2 + 4) * G₀ * B_re * K_prim : ℕ) : ℝ) ^ 2 *
            (4 * ((L_sq : ℝ) + 1) * Real.sqrt ((2 * M / R_cut : ℕ) : ℝ) *
                (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2) +
              ((2 * M / R_cut : ℕ) : ℝ) * Real.sqrt ((2 * M / R_cut : ℕ) : ℝ) *
                (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2) ^ 2) +
           (L_sq : ℝ) * ((2 ^ (Nat.log 2 E_2 + 4) * G₀ * B_re * K_prim : ℕ) : ℝ) *
             (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1)) ≤
          10 ^ 5 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 747 := by
        have h12 : 4 * ((L_sq : ℝ) + 1) * Real.sqrt ((2 * M / R_cut : ℕ) : ℝ) *
              (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2) +
            ((2 * M / R_cut : ℕ) : ℝ) * Real.sqrt ((2 * M / R_cut : ℕ) : ℝ) *
              (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2) ^ 2 ≤
            256 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 347 := by
          have : lx ^ 116 ≤ lx ^ 347 := pow_le_pow_right₀ (by linarith) (by norm_num)
          have h1' : 128 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 116 ≤ 128 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 347 :=
            mul_le_mul_of_nonneg_left this (by positivity)
          linarith
        have hq2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQmax_le 2
        have hlog2_nn : 0 ≤ Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2 := by
          have : (1 : ℝ) ≤ (((2 * M / R_cut) + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (2 * M / R_cut))
          linarith [Real.log_nonneg this]
        have hpart1 : ((2 ^ (Nat.log 2 E_2 + 4) * G₀ * B_re * K_prim : ℕ) : ℝ) ^ 2 * _ ≤
            (16 * lx ^ 200) ^ 2 * (256 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 347) :=
          mul_le_mul hq2 h12 (by positivity) (by positivity)
        have h3' : 32 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 351 ≤ 32 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 747 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
        have hsimp0 : (16 * lx ^ 200) ^ 2 * (256 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 347) =
            65536 * ((M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 747) := by ring
        have hnn : 0 ≤ (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 747 := by positivity
        have h105 : 10 ^ 5 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 747 = 100000 * ((M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 747) := by ring
        have h32 : 32 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 747 = 32 * ((M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 747) := by ring
        linarith only [hpart1, hsimp0, hterm3, h3', hnn, h105, h32]
      have houter : 8 * ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
          ((gridCount L L_sq : ℝ) ^ 2) * (B_re : ℝ) * (K_prim : ℝ) ≤ 1024 * lx ^ 553 := by
        have hlogG_nn : 0 ≤ Real.log (G₀ : ℝ) + 1 := by
          have h1 : (1 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG₀_pos
          linarith [Real.log_nonneg h1]
        have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hemax_le (by norm_num : (0 : ℝ) ≤ 8))
          (pow_le_pow_left₀ hlogG_nn hlogG_le 2) (by positivity) (by positivity)
        have hm2 := mul_le_mul hm1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le 2) (by positivity) (by positivity)
        have hm3 := mul_le_mul hm2 hBre_hi (Nat.cast_nonneg _) (by positivity)
        have hm4 := mul_le_mul hm3 hKp_hi (Nat.cast_nonneg _) (by positivity)
        linarith [show 8 * (2 * lx) * lx ^ 2 * (8 * lx ^ 200) ^ 2 * lx ^ 100 * lx ^ 50 = 1024 * lx ^ 553 by ring]
      have hlog2_nn : 0 ≤ Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2 := by
        have : (1 : ℝ) ≤ (((2 * M / R_cut) + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (2 * M / R_cut))
        linarith [Real.log_nonneg this]
      have hlogBre_nn : 0 ≤ Real.log (B_re : ℝ) + 1 := by
        have h1 : (1 : ℝ) ≤ (B_re : ℝ) := by exact_mod_cast hBre_pos
        linarith [Real.log_nonneg h1]
      have htot := mul_le_mul houter hbracket (by positivity) (by positivity)
      refine htot.trans ?_
      have heq : (1024 * lx ^ 553) * (10 ^ 5 * (M : ℝ) ^ ((3 : ℝ) / 4) * lx ^ 747) =
          ((1024 * 10 ^ 5 * lx ^ 1310) * (M : ℝ) ^ ((3 : ℝ) / 4)) / lx ^ 10 := by field_simp [hlx_pos.ne']
      rw [heq, show (1 / 320 : ℝ) * ((M : ℝ) / lx ^ 10) = ((1 / 320 : ℝ) * (M : ℝ)) / lx ^ 10 by ring]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hle : 1024 * 10 ^ 5 * lx ^ 1310 ≤ (1 / 320) * (M : ℝ) ^ ((1 : ℝ) / 4) := by
        have h0 := hM14_poly 1310 (by norm_num); nlinarith only [h0, hC_pos, pow_nonneg hlx_pos.le 1310]
      have hm := mul_le_mul_of_nonneg_right hle (show 0 ≤ (M : ℝ) ^ ((3 : ℝ) / 4) by positivity)
      nlinarith only [hm, hM_eq_34_14]
    have hsum5 := (add_le_add (add_le_add (add_le_add (add_le_add ha1 ha2) ha3) ha4) ha5).trans (show
        (1 / 320) * ((M : ℝ) / lx ^ 10) + (1 / 320) * ((M : ℝ) / lx ^ 10) +
          (1 / 320) * ((M : ℝ) / lx ^ 10) + (1 / 320) * ((M : ℝ) / lx ^ 10) +
          (1 / 320) * ((M : ℝ) / lx ^ 10) ≤ (1 / 64) * ((M : ℝ) / lx ^ 10) by
      linarith only [show (0 : ℝ) ≤ (M : ℝ) / lx ^ 10 by positivity])
    calc 16 * (M : ℝ) * _ ≤ 16 * (M : ℝ) * ((1 / 64) * ((M : ℝ) / lx ^ 10)) :=
          mul_le_mul_of_nonneg_left hsum5 (by positivity)
      _ = (1 / 4) * ((M : ℝ) ^ 2 / lx ^ 10) := by ring
  -- **BLOCK 3**: Regime C total bound `<= (1 / 4) * M^2 / lx^10`
  have hBlock3 := fixedZ_block3_le C_qls lx H G₀ M L E_2 B_sq R_small L_sq
    hC_pos (by linarith only [hlx_ge10]) hlx_pos hlx_big hM_pos hM100 hL1 hG₀_pos hRs_pos
    hH_hi hG₀_hi hBsq_hi hRs_hi hL_le hL_sq_le hLsq_hi
    hlogG_le hlogM_hi hlog2M_nn hlog2M_le hemax_le h2emax_le hN_le
    hM14_poly hM_eq_34_14 hM_pow_mono
  -- **BLOCK 4**: Regime B total bound `<= (1 / 4) * M^2 / lx^10`
  have hBlock4 := fixedZ_block4_le C_qls lx G₀ M L E_2 B_re B_sq R_small R_cut T_B D₀
    hC_pos (by linarith only [hlx_ge10]) hlx_pos hlx_big hM_pos hM100 hL1 hG₀_pos hBre_pos hBsq_pos hD₀_pos
    hRmin_ge (Nat.div_le_self L L_s) hBre_hi hBsq_hi hTB_hi hD₀_lo hD₀_hi hRs_lo hRcut_hi
    hL_le hL_sq_le hL_ge_poly hlogG_le hlogBsq_le hlogBre_le hlog4M_le hemax_le
    hlogRcut1_le hlogL1_le hM14_poly hM199_poly hM_eq_12_12 hM_pow_mono
  -- Instantiate `hMaster` and combine the 4 blocks `<= (1/4 + 1/4 + 1/4 + 1/4) * M^2 / lx^10 = M^2 / lx^10`!
  have hMbd := hMaster X z₀ H G₀ M T_τ E_2 B_re B_sq R_small R_cut T_B D₀ L_sq K_prim
    hX100 hM1 hG₀_pos hTτ_pos hE2_pos hBre_pos hBsq_pos hRs_pos hRcut_pos hTB_pos hD₀_pos
    hLsq_pos hLsq_le_L hKp_pos hprod_le hRmin_ge z hz
  dsimp only at hMbd
  dsimp only at hBlock4
  have hsum4 := add_le_add (add_le_add (add_le_add hBlock1 hBlock2) hBlock3) hBlock4
  have hsum_eq : (1 / 4) * ((M : ℝ) ^ 2 / lx ^ 10) + (1 / 4) * ((M : ℝ) ^ 2 / lx ^ 10) +
      (1 / 4) * ((M : ℝ) ^ 2 / lx ^ 10) + (1 / 4) * ((M : ℝ) ^ 2 / lx ^ 10) = (M : ℝ) ^ 2 / lx ^ 10 := by ring
  rw [hsum_eq] at hsum4
  exact hMbd.trans hsum4

/-- Direct unconditional Type I level-of-distribution bound at `D = floor(X^(74/100))`
for `boxRoughCount X (floor ((log X)^30))`. -/
theorem boxRoughCount_typeI_74 :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let D := Nat.floor ((X : ℝ) ^ ((74 : ℝ) / 100))
      (∑ d ∈ oddSqfModuli D,
        |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
          ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀|) ≤
        boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 :=
  boxRoughCount_typeI_74_of_jacobi fixedZJacobiCancellation

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
