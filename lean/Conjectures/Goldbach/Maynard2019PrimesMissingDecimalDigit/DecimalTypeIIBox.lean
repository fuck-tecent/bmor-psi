import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIIBoxCore

/-!
Minor-Arc Bilinear Type II Box Theorem for Maynard (2019) Base-10 Restricted Digits.

Main theorem: `typeII_box_minor_arcs_le`:
For any `a₀ < 10` and `A : ℕ`, eventually for all large `k`, for ANY box
`I_M = Finset.Icc M₁ M₂`, `I_N ⊆ [1, N_max]` with
`(10^k)^(36005/100000) ≤ N_max ≤ (10^k)^(42495/100000)`, `(M₂ - M₁ + 1) * N_max ≤ 4 * 10^k`,
`m * n < 10^k` on `I_M × I_N`, and 1-bounded `‖α m‖ ≤ 1`, `‖β n‖ ≤ 1`:
`∑ a ∈ nonTenFreqs k \ majorArcFreqs k (200 * k ^ (100 * A + 1000)),`
`    F10 a₀ k (a / 10^k) * ‖S a‖ ≤ 10^k / k^A`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators

section B2Bound

/-- Helper: Term A of the low-height plane incidence bound is `< RHS / 4`. -/
private lemma b2_termA_lt_quarter_rhs {A k : ℕ}
    {C_inc C_P L N_max K S₀ F V_R : ℝ}
    (hC_inc : 1 ≤ C_inc) (hC_P : 1 ≤ C_P) (hk_pos : (0 : ℝ) < (k : ℝ))
    (hL : 0 < L) (hNmax_lo : ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ N_max)
    (hLNmax : L * N_max ≤ 4 * ((10 ^ k : ℕ) : ℝ))
    (hK : 1 ≤ K) (hS₀ : 0 < S₀) (hF : 0 < F)
    (hV_nn : 0 ≤ V_R) (hV_ub : V_R ≤ 6 * ((10 ^ k : ℕ) : ℝ) / ((3 * N_max) ^ 2 * K))
    (hN2K_inv : 1 / ((3 * N_max) ^ 2 * K) ≤ 4000 * (k : ℝ) * L / S₀ ^ 2)
    {Ecard : ℝ} (hE_pos : 0 < Ecard)
    (hE_card : Ecard ≤ 8 * C_P * ((10 ^ k : ℕ) : ℝ) ^ ((23 : ℝ) / 40 + 21 / 1000000))
    (hF_mom : F ^ ((235 : ℝ) / 154) * Ecard ≤ 2 * ((10 ^ k : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320))
    (hviol : ((10 ^ k : ℕ) : ℝ) / (320 * (k : ℝ) ^ (A + 2)) < Ecard * F * S₀)
    (hk_A : (10 : ℝ) ^ 35 * C_inc ^ 2 * C_P * (k : ℝ) ^ (4 * A + 14) < ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 1000)) :
    let X : ℝ := ((10 ^ k : ℕ) : ℝ)
    let Pref : ℝ := 3 * (10 : ℝ) ^ 8 * C_inc ^ 2 * (k : ℝ) ^ 3 * X ^ ((8 : ℝ) / 100000)
    Pref * (Ecard ^ ((5 : ℝ) / 4) * V_R ^ 2) <
      ((Ecard * S₀) ^ 2 / (4000 * (k : ℝ) ^ 2 * L * (3 * N_max) ^ 2 * K)) / 4 := by
  intro X Pref
  set N : ℝ := 3 * N_max
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hNmax_pos : 0 < N_max := lt_of_lt_of_le (by positivity) hNmax_lo
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hL_ub : L ≤ 4 * X / N_max := (le_div_iff₀ hNmax_pos).mpr hLNmax
  have hXS_lt : X / S₀ < 320 * (k : ℝ) ^ (A + 2) * Ecard * F := by
    rw [div_lt_iff₀ hS₀]
    have h1 := (div_lt_iff₀ (by positivity : 0 < 320 * (k : ℝ) ^ (A + 2))).mp hviol
    linarith
  rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by positivity)]
  have hV2NK : V_R ^ 2 * (N ^ 2 * K) ≤ 144000 * (k : ℝ) * X ^ 2 * L / S₀ ^ 2 := by
    have h1 : V_R ^ 2 ≤ (6 * X / (N ^ 2 * K)) ^ 2 := pow_le_pow_left₀ hV_nn hV_ub 2
    have h2 : V_R ^ 2 * (N ^ 2 * K) ≤ 36 * X ^ 2 * (1 / (N ^ 2 * K)) := by
      have hEq : (6 * X / (N ^ 2 * K)) ^ 2 * (N ^ 2 * K) = 36 * X ^ 2 * (1 / (N ^ 2 * K)) := by
        field_simp [hNpos.ne', (show (0 : ℝ) < K by linarith).ne']; ring
      rw [← hEq]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    calc V_R ^ 2 * (N ^ 2 * K) ≤ 36 * X ^ 2 * (1 / (N ^ 2 * K)) := h2
      _ ≤ 36 * X ^ 2 * (4000 * (k : ℝ) * L / S₀ ^ 2) := mul_le_mul_of_nonneg_left hN2K_inv (by positivity)
      _ = 144000 * (k : ℝ) * X ^ 2 * L / S₀ ^ 2 := by ring
  have hL2 : L ^ 2 ≤ 16 * X ^ 2 / N_max ^ 2 := by
    have h1 := pow_le_pow_left₀ hL.le hL_ub 2
    rw [div_pow, mul_pow] at h1
    have h4 : (4 : ℝ) ^ 2 = 16 := by norm_num
    rw [h4] at h1; exact h1
  have hFE_A : F ^ 4 * Ecard ^ ((13 : ℝ) / 4) ≤ 32 * C_P * X ^ ((23 : ℝ) / 32 + 14 / 1000000) := by
    have hrew : F ^ 4 * Ecard ^ ((13 : ℝ) / 4) =
        (F ^ ((235 : ℝ) / 154) * Ecard) ^ ((616 : ℝ) / 235) * Ecard ^ ((591 : ℝ) / 940) := by
      rw [Real.mul_rpow (by positivity) hE_pos.le, ← Real.rpow_mul hF.le,
        mul_assoc, ← Real.rpow_add hE_pos]
      have h1 : ((235 : ℝ) / 154) * ((616 : ℝ) / 235) = (4 : ℝ) := by norm_num
      have h2 : (616 : ℝ) / 235 + (591 : ℝ) / 940 = (13 : ℝ) / 4 := by norm_num
      rw [h1, h2, show F ^ (4 : ℝ) = F ^ (4 : ℕ) by norm_cast]
    rw [hrew]
    have hpart1 : (F ^ ((235 : ℝ) / 154) * Ecard) ^ ((616 : ℝ) / 235) ≤ 8 * X ^ ((1679 : ℝ) / 4700) := by
      calc (F ^ ((235 : ℝ) / 154) * Ecard) ^ ((616 : ℝ) / 235)
          ≤ (2 * X ^ ((1679 : ℝ) / 12320)) ^ ((616 : ℝ) / 235) :=
            Real.rpow_le_rpow (by positivity) hF_mom (by norm_num)
        _ = (2 : ℝ) ^ ((616 : ℝ) / 235) * X ^ (((1679 : ℝ) / 12320) * ((616 : ℝ) / 235)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hXpos.le]
        _ ≤ 8 * X ^ ((1679 : ℝ) / 4700) := by
            have h2le : (2 : ℝ) ^ ((616 : ℝ) / 235) ≤ 8 := by
              calc (2 : ℝ) ^ ((616 : ℝ) / 235) ≤ (2 : ℝ) ^ (3 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 8 := by norm_num
            have hexp : ((1679 : ℝ) / 12320) * ((616 : ℝ) / 235) = (1679 : ℝ) / 4700 := by norm_num
            rw [hexp]; exact mul_le_mul_of_nonneg_right h2le (by positivity)
    have hpart2 : Ecard ^ ((591 : ℝ) / 940) ≤
        4 * C_P * X ^ (((23 : ℝ) / 40 + 21 / 1000000) * ((591 : ℝ) / 940)) := by
      calc Ecard ^ ((591 : ℝ) / 940)
          ≤ (8 * C_P * X ^ ((23 : ℝ) / 40 + 21 / 1000000)) ^ ((591 : ℝ) / 940) :=
            Real.rpow_le_rpow hE_pos.le hE_card (by norm_num)
        _ = (8 * C_P) ^ ((591 : ℝ) / 940) * X ^ (((23 : ℝ) / 40 + 21 / 1000000) * ((591 : ℝ) / 940)) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hXpos.le]
        _ ≤ (4 * C_P) * X ^ (((23 : ℝ) / 40 + 21 / 1000000) * ((591 : ℝ) / 940)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Real.mul_rpow (by norm_num) (by linarith)]
            have h8 : (8 : ℝ) ^ ((591 : ℝ) / 940) ≤ 4 := by
              calc (8 : ℝ) ^ ((591 : ℝ) / 940) ≤ (8 : ℝ) ^ ((2 : ℝ) / 3) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 4 := by
                    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
                    norm_num
            have hCp : C_P ^ ((591 : ℝ) / 940) ≤ C_P := by
              calc C_P ^ ((591 : ℝ) / 940) ≤ C_P ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hC_P (by norm_num)
                _ = C_P := Real.rpow_one C_P
            exact mul_le_mul h8 hCp (by positivity) (by norm_num)
    calc (F ^ ((235 : ℝ) / 154) * Ecard) ^ ((616 : ℝ) / 235) * Ecard ^ ((591 : ℝ) / 940)
        ≤ (8 * X ^ ((1679 : ℝ) / 4700)) *
            (4 * C_P * X ^ (((23 : ℝ) / 40 + 21 / 1000000) * ((591 : ℝ) / 940))) :=
          mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
      _ = 32 * C_P * X ^ ((1679 : ℝ) / 4700 + ((23 : ℝ) / 40 + 21 / 1000000) * ((591 : ℝ) / 940)) := by
          rw [Real.rpow_add hXpos]; ring
      _ ≤ 32 * C_P * X ^ ((23 : ℝ) / 32 + 14 / 1000000) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by positivity)
  have hXS4 : (X / S₀) ^ 4 < (320 * (k : ℝ) ^ (A + 2) * Ecard * F) ^ 4 :=
    pow_lt_pow_left₀ hXS_lt (by positivity) (by norm_num)
  have hNmax2_lo : X ^ ((72010 : ℝ) / 100000) ≤ N_max ^ 2 := by
    calc X ^ ((72010 : ℝ) / 100000)
        = (X ^ ((36005 : ℝ) / 100000)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
      _ ≤ N_max ^ 2 := pow_le_pow_left₀ (by positivity) hNmax_lo 2
  have hA_step1 :
      Pref * (Ecard ^ ((5 : ℝ) / 4) * V_R ^ 2) * 4 * (4000 * (k : ℝ) ^ 2 * L * N ^ 2 * K) ≤
      (16000 * 144000 * 16) * Pref * (k : ℝ) ^ 3 * Ecard ^ ((5 : ℝ) / 4) *
        ((X / S₀) ^ 4) * (S₀ ^ 2 / N_max ^ 2) := by
    have h1 : Pref * (Ecard ^ ((5 : ℝ) / 4) * V_R ^ 2) * 4 * (4000 * (k : ℝ) ^ 2 * L * N ^ 2 * K) =
        16000 * Pref * (k : ℝ) ^ 2 * Ecard ^ ((5 : ℝ) / 4) * L * (V_R ^ 2 * (N ^ 2 * K)) := by ring
    rw [h1]
    calc 16000 * Pref * (k : ℝ) ^ 2 * Ecard ^ ((5 : ℝ) / 4) * L * (V_R ^ 2 * (N ^ 2 * K))
        ≤ 16000 * Pref * (k : ℝ) ^ 2 * Ecard ^ ((5 : ℝ) / 4) * L *
            (144000 * (k : ℝ) * X ^ 2 * L / S₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hV2NK (by positivity)
      _ = (16000 * 144000) * Pref * (k : ℝ) ^ 3 * Ecard ^ ((5 : ℝ) / 4) *
            (X ^ 2 / S₀ ^ 2) * L ^ 2 := by ring
      _ ≤ (16000 * 144000) * Pref * (k : ℝ) ^ 3 * Ecard ^ ((5 : ℝ) / 4) *
            (X ^ 2 / S₀ ^ 2) * (16 * X ^ 2 / N_max ^ 2) :=
          mul_le_mul_of_nonneg_left hL2 (by positivity)
      _ = (16000 * 144000 * 16) * Pref * (k : ℝ) ^ 3 * Ecard ^ ((5 : ℝ) / 4) *
            ((X / S₀) ^ 4) * (S₀ ^ 2 / N_max ^ 2) := by
          field_simp [hS₀.ne', hNmax_pos.ne']
  have hA_step2 :
      (16000 * 144000 * 16) * Pref * (k : ℝ) ^ 3 * Ecard ^ ((5 : ℝ) / 4) *
        ((X / S₀) ^ 4) * (S₀ ^ 2 / N_max ^ 2) <
      ((16000 * 144000 * 16 * 320 ^ 4 * 32) * Pref * C_P * (k : ℝ) ^ (4 * A + 11) *
        X ^ ((23 : ℝ) / 32 + 14 / 1000000) / X ^ ((72010 : ℝ) / 100000)) * (Ecard * S₀) ^ 2 := by
    have hlt1 := mul_lt_mul_of_pos_left hXS4
      (show 0 < (16000 * 144000 * 16) * Pref * (k : ℝ) ^ 3 * Ecard ^ ((5 : ℝ) / 4) by positivity)
    have hlt2 := mul_lt_mul_of_pos_right hlt1 (show 0 < S₀ ^ 2 / N_max ^ 2 by positivity)
    refine lt_of_lt_of_le hlt2 ?_
    have hE_pow : Ecard ^ ((5 : ℝ) / 4) * Ecard ^ 4 = Ecard ^ ((13 : ℝ) / 4) * Ecard ^ 2 := by
      have h1 : Ecard ^ (4 : ℕ) = Ecard ^ (4 : ℝ) := by norm_cast
      have h2 : Ecard ^ (2 : ℕ) = Ecard ^ (2 : ℝ) := by norm_cast
      rw [h1, h2, ← Real.rpow_add hE_pos, ← Real.rpow_add hE_pos]; congr 1; norm_num
    have hkpow : (k : ℝ) ^ 3 * ((k : ℝ) ^ (A + 2)) ^ 4 = (k : ℝ) ^ (4 * A + 11) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hrew : (16000 * 144000 * 16) * Pref * (k : ℝ) ^ 3 * Ecard ^ ((5 : ℝ) / 4) *
        (320 * (k : ℝ) ^ (A + 2) * Ecard * F) ^ 4 * (S₀ ^ 2 / N_max ^ 2) =
        (16000 * 144000 * 16 * 320 ^ 4) * Pref * ((k : ℝ) ^ 3 * ((k : ℝ) ^ (A + 2)) ^ 4) *
          (F ^ 4 * (Ecard ^ ((5 : ℝ) / 4) * Ecard ^ 4)) * (S₀ ^ 2 / N_max ^ 2) := by ring
    rw [hrew, hkpow, hE_pow]
    have hFE_mul : (16000 * 144000 * 16 * 320 ^ 4) * Pref * (k : ℝ) ^ (4 * A + 11) *
        (F ^ 4 * (Ecard ^ ((13 : ℝ) / 4) * Ecard ^ 2)) * (S₀ ^ 2 / N_max ^ 2) ≤
        (16000 * 144000 * 16 * 320 ^ 4) * Pref * (k : ℝ) ^ (4 * A + 11) *
        ((32 * C_P * X ^ ((23 : ℝ) / 32 + 14 / 1000000)) * Ecard ^ 2) *
        (S₀ ^ 2 / X ^ ((72010 : ℝ) / 100000)) := by
      have h1 : F ^ 4 * (Ecard ^ ((13 : ℝ) / 4) * Ecard ^ 2) =
          (F ^ 4 * Ecard ^ ((13 : ℝ) / 4)) * Ecard ^ 2 := by ring
      rw [h1]
      refine mul_le_mul
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFE_A (sq_nonneg _)) (by positivity))
        (div_le_div_of_nonneg_left (sq_nonneg S₀) (by positivity) hNmax2_lo)
        (by positivity) (by positivity)
    refine hFE_mul.trans_eq ?_; ring
  have hA_step3 :
      (16000 * 144000 * 16 * 320 ^ 4 * 32) * Pref * C_P * (k : ℝ) ^ (4 * A + 11) *
        X ^ ((23 : ℝ) / 32 + 14 / 1000000) / X ^ ((72010 : ℝ) / 100000) ≤ 1 := by
    dsimp [Pref]
    have hkpow : (k : ℝ) ^ 3 * (k : ℝ) ^ (4 * A + 11) = (k : ℝ) ^ (4 * A + 14) := by
      rw [← pow_add]; congr 1; omega
    rw [div_le_one (by positivity)]
    have hX_comb : X ^ ((8 : ℝ) / 100000) * X ^ ((23 : ℝ) / 32 + 14 / 1000000) * X ^ ((1 : ℝ) / 1000) ≤
        X ^ ((72010 : ℝ) / 100000) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hcoef : (16000 * 144000 * 16 * 320 ^ 4 * 32 * (3 * (10 : ℝ) ^ 8) : ℝ) ≤ (10 : ℝ) ^ 35 := by
      norm_num
    have hlt1 : (16000 * 144000 * 16 * 320 ^ 4 * 32 * (3 * (10 : ℝ) ^ 8)) * C_inc ^ 2 * C_P *
        (k : ℝ) ^ (4 * A + 14) ≤ X ^ ((1 : ℝ) / 1000) :=
      le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (sq_nonneg C_inc)) (by linarith))
        (by positivity)) hk_A.le
    have hrew : (16000 * 144000 * 16 * 320 ^ 4 * 32) *
        (3 * (10 : ℝ) ^ 8 * C_inc ^ 2 * (k : ℝ) ^ 3 * X ^ ((8 : ℝ) / 100000)) *
        C_P * (k : ℝ) ^ (4 * A + 11) * X ^ ((23 : ℝ) / 32 + 14 / 1000000) =
        ((16000 * 144000 * 16 * 320 ^ 4 * 32 * (3 * (10 : ℝ) ^ 8)) * C_inc ^ 2 * C_P *
          ((k : ℝ) ^ 3 * (k : ℝ) ^ (4 * A + 11))) *
        (X ^ ((8 : ℝ) / 100000) * X ^ ((23 : ℝ) / 32 + 14 / 1000000)) := by ring
    rw [hrew, hkpow]
    calc ((16000 * 144000 * 16 * 320 ^ 4 * 32 * (3 * (10 : ℝ) ^ 8)) * C_inc ^ 2 * C_P * (k : ℝ) ^ (4 * A + 14)) *
          (X ^ ((8 : ℝ) / 100000) * X ^ ((23 : ℝ) / 32 + 14 / 1000000))
        ≤ X ^ ((1 : ℝ) / 1000) * (X ^ ((8 : ℝ) / 100000) * X ^ ((23 : ℝ) / 32 + 14 / 1000000)) :=
          mul_le_mul_of_nonneg_right hlt1 (by positivity)
      _ = X ^ ((8 : ℝ) / 100000) * X ^ ((23 : ℝ) / 32 + 14 / 1000000) * X ^ ((1 : ℝ) / 1000) := by ring
      _ ≤ X ^ ((72010 : ℝ) / 100000) := hX_comb
  have hmul1 : ((16000 * 144000 * 16 * 320 ^ 4 * 32) * Pref * C_P * (k : ℝ) ^ (4 * A + 11) *
        X ^ ((23 : ℝ) / 32 + 14 / 1000000) / X ^ ((72010 : ℝ) / 100000)) *
        (Ecard * S₀) ^ 2 ≤ (Ecard * S₀) ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right hA_step3 (sq_nonneg (Ecard * S₀))
  exact lt_of_lt_of_le (lt_of_le_of_lt hA_step1 hA_step2) hmul1

/-- Helper: Term B of the low-height plane incidence bound is `< RHS / 4`. -/
private lemma b2_termB_lt_quarter_rhs {A k : ℕ}
    {C_inc C_P L N_max K S₀ F V_R : ℝ}
    (hC_inc : 1 ≤ C_inc) (hC_P : 1 ≤ C_P) (hk_pos : (0 : ℝ) < (k : ℝ))
    (hL : 0 < L) (hNmax_lo : ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ N_max)
    (hLNmax : L * N_max ≤ 4 * ((10 ^ k : ℕ) : ℝ))
    (hK : 1 ≤ K) (hS₀ : 0 < S₀) (hF : 0 < F)
    (hV_nn : 0 ≤ V_R) (hV_ub : V_R ≤ 6 * ((10 ^ k : ℕ) : ℝ) / ((3 * N_max) ^ 2 * K))
    (hN2K_inv : 1 / ((3 * N_max) ^ 2 * K) ≤ 4000 * (k : ℝ) * L / S₀ ^ 2)
    {Ecard : ℝ} (hE_pos : 0 < Ecard)
    (hE_card : Ecard ≤ 8 * C_P * ((10 ^ k : ℕ) : ℝ) ^ ((23 : ℝ) / 40 + 21 / 1000000))
    (hF_mom : F ^ ((235 : ℝ) / 154) * Ecard ≤ 2 * ((10 ^ k : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320))
    (hviol : ((10 ^ k : ℕ) : ℝ) / (320 * (k : ℝ) ^ (A + 2)) < Ecard * F * S₀)
    (hk_B : (10 : ℝ) ^ 47 * C_inc ^ 2 * C_P ^ 2 * (k : ℝ) ^ (6 * A + 19) < ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 1000)) :
    let X : ℝ := ((10 ^ k : ℕ) : ℝ)
    let Pref : ℝ := 3 * (10 : ℝ) ^ 8 * C_inc ^ 2 * (k : ℝ) ^ 3 * X ^ ((8 : ℝ) / 100000)
    Pref * (Ecard ^ ((3 : ℝ) / 2) * V_R ^ 3 / Real.sqrt X) <
      ((Ecard * S₀) ^ 2 / (4000 * (k : ℝ) ^ 2 * L * (3 * N_max) ^ 2 * K)) / 4 := by
  intro X Pref
  set N : ℝ := 3 * N_max
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hNmax_pos : 0 < N_max := lt_of_lt_of_le (by positivity) hNmax_lo
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hL_ub : L ≤ 4 * X / N_max := (le_div_iff₀ hNmax_pos).mpr hLNmax
  have hXS_lt : X / S₀ < 320 * (k : ℝ) ^ (A + 2) * Ecard * F := by
    rw [div_lt_iff₀ hS₀]
    have h1 := (div_lt_iff₀ (by positivity : 0 < 320 * (k : ℝ) ^ (A + 2))).mp hviol
    linarith
  rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by positivity)]
  have hV3NK : V_R ^ 3 * (N ^ 2 * K) ≤ 216 * 4000 ^ 2 * (k : ℝ) ^ 2 * X ^ 3 * L ^ 2 / S₀ ^ 4 := by
    have h1 : V_R ^ 3 ≤ (6 * X / (N ^ 2 * K)) ^ 3 := pow_le_pow_left₀ hV_nn hV_ub 3
    have h2 : V_R ^ 3 * (N ^ 2 * K) ≤ 216 * X ^ 3 * (1 / (N ^ 2 * K)) ^ 2 := by
      have hEq : (6 * X / (N ^ 2 * K)) ^ 3 * (N ^ 2 * K) = 216 * X ^ 3 * (1 / (N ^ 2 * K)) ^ 2 := by
        field_simp [hNpos.ne', (show (0 : ℝ) < K by linarith).ne']; ring
      rw [← hEq]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (1 / (N ^ 2 * K)) ^ 2 ≤ (4000 * (k : ℝ) * L / S₀ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hN2K_inv 2
    calc V_R ^ 3 * (N ^ 2 * K) ≤ 216 * X ^ 3 * (1 / (N ^ 2 * K)) ^ 2 := h2
      _ ≤ 216 * X ^ 3 * (4000 * (k : ℝ) * L / S₀ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 216 * 4000 ^ 2 * (k : ℝ) ^ 2 * X ^ 3 * L ^ 2 / S₀ ^ 4 := by ring
  have hL3 : L ^ 3 ≤ 64 * X ^ 3 / N_max ^ 3 := by
    have h1 := pow_le_pow_left₀ hL.le hL_ub 3
    rw [div_pow, mul_pow] at h1
    have h4 : (4 : ℝ) ^ 3 = 64 := by norm_num
    rw [h4] at h1; exact h1
  have hFE_B : F ^ 6 * Ecard ^ ((11 : ℝ) / 2) ≤ 1024 * C_P ^ 2 * X ^ ((23 : ℝ) / 16 + 1 / 10000) := by
    have hrew : F ^ 6 * Ecard ^ ((11 : ℝ) / 2) =
        (F ^ ((235 : ℝ) / 154) * Ecard) ^ ((924 : ℝ) / 235) * Ecard ^ ((737 : ℝ) / 470) := by
      rw [Real.mul_rpow (by positivity) hE_pos.le, ← Real.rpow_mul hF.le,
        mul_assoc, ← Real.rpow_add hE_pos]
      have h1 : ((235 : ℝ) / 154) * ((924 : ℝ) / 235) = (6 : ℝ) := by norm_num
      have h2 : (924 : ℝ) / 235 + (737 : ℝ) / 470 = (11 : ℝ) / 2 := by norm_num
      rw [h1, h2, show F ^ (6 : ℝ) = F ^ (6 : ℕ) by norm_cast]
    rw [hrew]
    have hpart1 : (F ^ ((235 : ℝ) / 154) * Ecard) ^ ((924 : ℝ) / 235) ≤ 16 * X ^ ((5037 : ℝ) / 9400) := by
      calc (F ^ ((235 : ℝ) / 154) * Ecard) ^ ((924 : ℝ) / 235)
          ≤ (2 * X ^ ((1679 : ℝ) / 12320)) ^ ((924 : ℝ) / 235) :=
            Real.rpow_le_rpow (by positivity) hF_mom (by norm_num)
        _ = (2 : ℝ) ^ ((924 : ℝ) / 235) * X ^ (((1679 : ℝ) / 12320) * ((924 : ℝ) / 235)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hXpos.le]
        _ ≤ 16 * X ^ ((5037 : ℝ) / 9400) := by
            have h2le : (2 : ℝ) ^ ((924 : ℝ) / 235) ≤ 16 := by
              calc (2 : ℝ) ^ ((924 : ℝ) / 235) ≤ (2 : ℝ) ^ (4 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 16 := by norm_num
            have hexp : ((1679 : ℝ) / 12320) * ((924 : ℝ) / 235) = (5037 : ℝ) / 9400 := by norm_num
            rw [hexp]; exact mul_le_mul_of_nonneg_right h2le (by positivity)
    have hpart2 : Ecard ^ ((737 : ℝ) / 470) ≤
        64 * C_P ^ 2 * X ^ (((23 : ℝ) / 40 + 21 / 1000000) * ((737 : ℝ) / 470)) := by
      calc Ecard ^ ((737 : ℝ) / 470)
          ≤ (8 * C_P * X ^ ((23 : ℝ) / 40 + 21 / 1000000)) ^ ((737 : ℝ) / 470) :=
            Real.rpow_le_rpow hE_pos.le hE_card (by norm_num)
        _ = (8 * C_P) ^ ((737 : ℝ) / 470) * X ^ (((23 : ℝ) / 40 + 21 / 1000000) * ((737 : ℝ) / 470)) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hXpos.le]
        _ ≤ (64 * C_P ^ 2) * X ^ (((23 : ℝ) / 40 + 21 / 1000000) * ((737 : ℝ) / 470)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (8 * C_P) ^ ((737 : ℝ) / 470) ≤ (8 * C_P) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              _ = 64 * C_P ^ 2 := by rw [show (8 * C_P) ^ (2 : ℝ) = (8 * C_P) ^ (2 : ℕ) by norm_cast]; ring
    calc (F ^ ((235 : ℝ) / 154) * Ecard) ^ ((924 : ℝ) / 235) * Ecard ^ ((737 : ℝ) / 470)
        ≤ (16 * X ^ ((5037 : ℝ) / 9400)) *
            (64 * C_P ^ 2 * X ^ (((23 : ℝ) / 40 + 21 / 1000000) * ((737 : ℝ) / 470))) :=
          mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
      _ = 1024 * C_P ^ 2 * X ^ ((5037 : ℝ) / 9400 + ((23 : ℝ) / 40 + 21 / 1000000) * ((737 : ℝ) / 470)) := by
          rw [Real.rpow_add hXpos]; ring
      _ ≤ 1024 * C_P ^ 2 * X ^ ((23 : ℝ) / 16 + 1 / 10000) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by positivity)
  have hXS6 : (X / S₀) ^ 6 < (320 * (k : ℝ) ^ (A + 2) * Ecard * F) ^ 6 :=
    pow_lt_pow_left₀ hXS_lt (by positivity) (by norm_num)
  have hNmax3_lo : X ^ ((108015 : ℝ) / 100000) ≤ N_max ^ 3 := by
    calc X ^ ((108015 : ℝ) / 100000)
        = (X ^ ((36005 : ℝ) / 100000)) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
      _ ≤ N_max ^ 3 := pow_le_pow_left₀ (by positivity) hNmax_lo 3
  have hsqrtX : Real.sqrt X = X ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow X
  have hB_step1 :
      Pref * (Ecard ^ ((3 : ℝ) / 2) * V_R ^ 3 / Real.sqrt X) * 4 * (4000 * (k : ℝ) ^ 2 * L * N ^ 2 * K) ≤
      (16000 * 216 * 4000 ^ 2 * 64) * Pref * (k : ℝ) ^ 4 * Ecard ^ ((3 : ℝ) / 2) *
        ((X / S₀) ^ 6) * (S₀ ^ 2 / (X ^ ((1 : ℝ) / 2) * N_max ^ 3)) := by
    have h1 : Pref * (Ecard ^ ((3 : ℝ) / 2) * V_R ^ 3 / Real.sqrt X) * 4 *
          (4000 * (k : ℝ) ^ 2 * L * N ^ 2 * K) =
        16000 * Pref * (k : ℝ) ^ 2 * Ecard ^ ((3 : ℝ) / 2) * (L / Real.sqrt X) *
          (V_R ^ 3 * (N ^ 2 * K)) := by ring
    rw [h1]
    calc 16000 * Pref * (k : ℝ) ^ 2 * Ecard ^ ((3 : ℝ) / 2) * (L / Real.sqrt X) *
          (V_R ^ 3 * (N ^ 2 * K))
        ≤ 16000 * Pref * (k : ℝ) ^ 2 * Ecard ^ ((3 : ℝ) / 2) * (L / Real.sqrt X) *
            (216 * 4000 ^ 2 * (k : ℝ) ^ 2 * X ^ 3 * L ^ 2 / S₀ ^ 4) :=
          mul_le_mul_of_nonneg_left hV3NK (by positivity)
      _ = (16000 * 216 * 4000 ^ 2) * Pref * (k : ℝ) ^ 4 * Ecard ^ ((3 : ℝ) / 2) *
            (X ^ 3 / (Real.sqrt X * S₀ ^ 4)) * L ^ 3 := by ring
      _ ≤ (16000 * 216 * 4000 ^ 2) * Pref * (k : ℝ) ^ 4 * Ecard ^ ((3 : ℝ) / 2) *
            (X ^ 3 / (Real.sqrt X * S₀ ^ 4)) * (64 * X ^ 3 / N_max ^ 3) :=
          mul_le_mul_of_nonneg_left hL3 (by positivity)
      _ = (16000 * 216 * 4000 ^ 2 * 64) * Pref * (k : ℝ) ^ 4 * Ecard ^ ((3 : ℝ) / 2) *
            ((X / S₀) ^ 6) * (S₀ ^ 2 / (X ^ ((1 : ℝ) / 2) * N_max ^ 3)) := by
          rw [← hsqrtX]; field_simp [hS₀.ne', hNmax_pos.ne', (Real.sqrt_pos.mpr hXpos).ne']
  have hB_step2 :
      (16000 * 216 * 4000 ^ 2 * 64) * Pref * (k : ℝ) ^ 4 * Ecard ^ ((3 : ℝ) / 2) *
        ((X / S₀) ^ 6) * (S₀ ^ 2 / (X ^ ((1 : ℝ) / 2) * N_max ^ 3)) <
      ((16000 * 216 * 4000 ^ 2 * 64 * 320 ^ 6 * 1024) * Pref * C_P ^ 2 * (k : ℝ) ^ (6 * A + 16) *
        X ^ ((23 : ℝ) / 16 + 1 / 10000) / (X ^ ((1 : ℝ) / 2) * X ^ ((108015 : ℝ) / 100000))) *
        (Ecard * S₀) ^ 2 := by
    have hlt1 := mul_lt_mul_of_pos_left hXS6
      (show 0 < (16000 * 216 * 4000 ^ 2 * 64) * Pref * (k : ℝ) ^ 4 * Ecard ^ ((3 : ℝ) / 2) by positivity)
    have hlt2 := mul_lt_mul_of_pos_right hlt1 (show 0 < S₀ ^ 2 / (X ^ ((1 : ℝ) / 2) * N_max ^ 3) by positivity)
    refine lt_of_lt_of_le hlt2 ?_
    have hE_pow : Ecard ^ ((3 : ℝ) / 2) * Ecard ^ 6 = Ecard ^ ((11 : ℝ) / 2) * Ecard ^ 2 := by
      have h1 : Ecard ^ (6 : ℕ) = Ecard ^ (6 : ℝ) := by norm_cast
      have h2 : Ecard ^ (2 : ℕ) = Ecard ^ (2 : ℝ) := by norm_cast
      rw [h1, h2, ← Real.rpow_add hE_pos, ← Real.rpow_add hE_pos]; congr 1; norm_num
    have hkpow : (k : ℝ) ^ 4 * ((k : ℝ) ^ (A + 2)) ^ 6 = (k : ℝ) ^ (6 * A + 16) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hrew : (16000 * 216 * 4000 ^ 2 * 64) * Pref * (k : ℝ) ^ 4 * Ecard ^ ((3 : ℝ) / 2) *
        (320 * (k : ℝ) ^ (A + 2) * Ecard * F) ^ 6 * (S₀ ^ 2 / (X ^ ((1 : ℝ) / 2) * N_max ^ 3)) =
        (16000 * 216 * 4000 ^ 2 * 64 * 320 ^ 6) * Pref * ((k : ℝ) ^ 4 * ((k : ℝ) ^ (A + 2)) ^ 6) *
          (F ^ 6 * (Ecard ^ ((3 : ℝ) / 2) * Ecard ^ 6)) *
          (S₀ ^ 2 / (X ^ ((1 : ℝ) / 2) * N_max ^ 3)) := by ring
    rw [hrew, hkpow, hE_pow]
    have hFE_mul : (16000 * 216 * 4000 ^ 2 * 64 * 320 ^ 6) * Pref * (k : ℝ) ^ (6 * A + 16) *
        (F ^ 6 * (Ecard ^ ((11 : ℝ) / 2) * Ecard ^ 2)) *
        (S₀ ^ 2 / (X ^ ((1 : ℝ) / 2) * N_max ^ 3)) ≤
        (16000 * 216 * 4000 ^ 2 * 64 * 320 ^ 6) * Pref * (k : ℝ) ^ (6 * A + 16) *
        ((1024 * C_P ^ 2 * X ^ ((23 : ℝ) / 16 + 1 / 10000)) * Ecard ^ 2) *
        (S₀ ^ 2 / (X ^ ((1 : ℝ) / 2) * X ^ ((108015 : ℝ) / 100000))) := by
      have h1 : F ^ 6 * (Ecard ^ ((11 : ℝ) / 2) * Ecard ^ 2) =
          (F ^ 6 * Ecard ^ ((11 : ℝ) / 2)) * Ecard ^ 2 := by ring
      rw [h1]
      refine mul_le_mul
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFE_B (sq_nonneg _)) (by positivity))
        (div_le_div_of_nonneg_left (sq_nonneg S₀) (by positivity)
          (mul_le_mul_of_nonneg_left hNmax3_lo (by positivity)))
        (by positivity) (by positivity)
    refine hFE_mul.trans_eq ?_; ring
  have hB_step3 :
      (16000 * 216 * 4000 ^ 2 * 64 * 320 ^ 6 * 1024) * Pref * C_P ^ 2 * (k : ℝ) ^ (6 * A + 16) *
        X ^ ((23 : ℝ) / 16 + 1 / 10000) / (X ^ ((1 : ℝ) / 2) * X ^ ((108015 : ℝ) / 100000)) ≤ 1 := by
    dsimp [Pref]
    have hkpow : (k : ℝ) ^ 3 * (k : ℝ) ^ (6 * A + 16) = (k : ℝ) ^ (6 * A + 19) := by
      rw [← pow_add]; congr 1; omega
    rw [div_le_one (by positivity)]
    have hX_comb : X ^ ((8 : ℝ) / 100000) * X ^ ((23 : ℝ) / 16 + 1 / 10000) * X ^ ((1 : ℝ) / 1000) ≤
        X ^ ((1 : ℝ) / 2) * X ^ ((108015 : ℝ) / 100000) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hcoef : (16000 * 216 * 4000 ^ 2 * 64 * 320 ^ 6 * 1024 * (3 * (10 : ℝ) ^ 8) : ℝ) ≤ (10 : ℝ) ^ 47 := by
      norm_num
    have hlt1 : (16000 * 216 * 4000 ^ 2 * 64 * 320 ^ 6 * 1024 * (3 * (10 : ℝ) ^ 8)) * C_inc ^ 2 * C_P ^ 2 *
        (k : ℝ) ^ (6 * A + 19) ≤ X ^ ((1 : ℝ) / 1000) :=
      le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (sq_nonneg C_inc)) (sq_nonneg C_P))
        (by positivity)) hk_B.le
    have hrew : (16000 * 216 * 4000 ^ 2 * 64 * 320 ^ 6 * 1024) *
        (3 * (10 : ℝ) ^ 8 * C_inc ^ 2 * (k : ℝ) ^ 3 * X ^ ((8 : ℝ) / 100000)) *
        C_P ^ 2 * (k : ℝ) ^ (6 * A + 16) * X ^ ((23 : ℝ) / 16 + 1 / 10000) =
        ((16000 * 216 * 4000 ^ 2 * 64 * 320 ^ 6 * 1024 * (3 * (10 : ℝ) ^ 8)) * C_inc ^ 2 * C_P ^ 2 *
          ((k : ℝ) ^ 3 * (k : ℝ) ^ (6 * A + 16))) *
        (X ^ ((8 : ℝ) / 100000) * X ^ ((23 : ℝ) / 16 + 1 / 10000)) := by ring
    rw [hrew, hkpow]
    calc ((16000 * 216 * 4000 ^ 2 * 64 * 320 ^ 6 * 1024 * (3 * (10 : ℝ) ^ 8)) * C_inc ^ 2 * C_P ^ 2 *
          (k : ℝ) ^ (6 * A + 19)) *
          (X ^ ((8 : ℝ) / 100000) * X ^ ((23 : ℝ) / 16 + 1 / 10000))
        ≤ X ^ ((1 : ℝ) / 1000) * (X ^ ((8 : ℝ) / 100000) * X ^ ((23 : ℝ) / 16 + 1 / 10000)) :=
          mul_le_mul_of_nonneg_right hlt1 (by positivity)
      _ = X ^ ((8 : ℝ) / 100000) * X ^ ((23 : ℝ) / 16 + 1 / 10000) * X ^ ((1 : ℝ) / 1000) := by ring
      _ ≤ X ^ ((1 : ℝ) / 2) * X ^ ((108015 : ℝ) / 100000) := hX_comb
  have hmul1 : ((16000 * 216 * 4000 ^ 2 * 64 * 320 ^ 6 * 1024) * Pref * C_P ^ 2 * (k : ℝ) ^ (6 * A + 16) *
        X ^ ((23 : ℝ) / 16 + 1 / 10000) / (X ^ ((1 : ℝ) / 2) * X ^ ((108015 : ℝ) / 100000))) *
        (Ecard * S₀) ^ 2 ≤ (Ecard * S₀) ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right hB_step3 (sq_nonneg (Ecard * S₀))
  exact lt_of_lt_of_le (lt_of_le_of_lt hB_step1 hB_step2) hmul1

/-- Bound `B₂` (`lineConcentratedPairs`) by `< RHS / 2`. -/
private lemma b2_lt_half_rhs {a₀ A k : ℕ} (ha₀ : a₀ < 10) (hk : 3 ≤ k)
    {C_inc C_P : ℝ} (hC_inc : 1 ≤ C_inc) (hC_P : 1 ≤ C_P)
    (hinc : ∀ (X V : ℕ) (C : Finset ℕ),
      2 ≤ X → 1 ≤ V → (∀ a ∈ C, a < X) →
      ((planePairs X V C).card : ℝ) ≤
        1000000 * (C_inc * ((16 * V ^ 2 * X + 4 * X ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 100000) + 1) ^ 2 *
          ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 3 *
          ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
           (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)))
    {L N_max delta K S₀ F : ℝ} (hL : 0 < L) (hNmax_lo : ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ N_max)
    (hLNmax : L * N_max ≤ 4 * ((10 ^ k : ℕ) : ℝ))
    (hK : 1 ≤ K) (hS₀ : 0 < S₀) (hF : 0 < F)
    (hd : 3 * N_max / ((10 ^ k : ℕ) : ℝ) ≤ delta)
    (h3 : 3 ≤ delta * (3 * N_max) ^ 2 * K)
    (hK_ge : S₀ ^ 2 / (4000 * (k : ℝ) * L * (3 * N_max) ^ 2) ≤ K)
    (E' : Finset ℕ) (hE' : E' ⊆ Finset.range (10 ^ k))
    (hE'F : ∀ a ∈ E', F ≤ F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)))
    (hE'_card : (E'.card : ℝ) ≤ 8 * C_P * ((10 ^ k : ℕ) : ℝ) ^ ((23 : ℝ) / 40 + 21 / 1000000))
    (hviol : ((10 ^ k : ℕ) : ℝ) / (320 * (k : ℝ) ^ (A + 2)) < (E'.card : ℝ) * F * S₀)
    (hk_A : (10 : ℝ) ^ 35 * C_inc ^ 2 * C_P * (k : ℝ) ^ (4 * A + 14) < ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 1000))
    (hk_B : (10 : ℝ) ^ 47 * C_inc ^ 2 * C_P ^ 2 * (k : ℝ) ^ (6 * A + 19) < ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 1000)) :
    ((lineConcentratedPairs (10 ^ k) (3 * N_max) delta K E').card : ℝ) <
      (((E'.card : ℝ) * S₀) ^ 2 / (4000 * (k : ℝ) ^ 2 * L * (3 * N_max) ^ 2 * K)) / 2 := by
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  set N : ℝ := 3 * N_max
  set RHS : ℝ := ((E'.card : ℝ) * S₀) ^ 2 / (4000 * (k : ℝ) ^ 2 * L * N ^ 2 * K)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hX2_nat : 2 ≤ 10 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ k by omega))
  have hNmax_pos : 0 < N_max := lt_of_lt_of_le (by positivity) hNmax_lo
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ X ^ ((36005 : ℝ) / 100000) := Real.one_le_rpow hX1 (by norm_num)
    dsimp [N]; linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hE'card_pos : 0 < (E'.card : ℝ) := by
    by_contra h0; push Not at h0
    have hEq : (E'.card : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
    rw [hEq, zero_mul, zero_mul] at hviol
    have : 0 < X / (320 * (k : ℝ) ^ (A + 2)) := by positivity
    linarith
  have hRHS_pos : 0 < RHS := by dsimp [RHS]; positivity
  by_cases hV_lt : 3 * X / (N ^ 2 * K) < 1
  · have hemp := lineConcentratedPairs_eq_empty_of_lt_one (X := 10 ^ k) (N := N) (delta := delta)
      (K := K) (E' := E') (by omega) hN1 hd hK h3 hV_lt
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    linarith
  · push Not at hV_lt
    set V : ℕ := Nat.ceil (3 * X / (N ^ 2 * K))
    have hV_ge : 3 * X / (N ^ 2 * K) ≤ (V : ℝ) := Nat.le_ceil _
    have hV1 : 1 ≤ V := by
      have : (1 : ℝ) ≤ (V : ℝ) := hV_lt.trans hV_ge
      exact_mod_cast this
    have hV_ub : (V : ℝ) ≤ 6 * X / (N ^ 2 * K) := by
      have h1 : (V : ℝ) < 3 * X / (N ^ 2 * K) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 3 * X / (N ^ 2 * K) + 3 * X / (N ^ 2 * K) = 6 * X / (N ^ 2 * K) := by ring
      linarith only [h1, hV_lt, h2]
    have hsub := lineConcentratedPairs_subset_planePairs (X := 10 ^ k) (V := V) (N := N)
      (delta := delta) (K := K) (E' := E') (by omega) hN1 hd hK h3 hV_ge
    have hcard_plane : ((lineConcentratedPairs (10 ^ k) N delta K E').card : ℝ) ≤
        ((planePairs (10 ^ k) V E').card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have hinc_bd := hinc (10 ^ k) V E' hX2_nat hV1 (fun a ha => Finset.mem_range.mp (hE' ha))
    have hV_le_6X : (V : ℝ) ≤ 6 * X := by
      refine hV_ub.trans ?_
      have hN2K : 1 ≤ N ^ 2 * K := by nlinarith only [hN1, hK]
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hN2K, hXpos]
    have hM_le : ((16 * V ^ 2 * 10 ^ k + 4 * (10 ^ k) ^ 2 : ℕ) : ℝ) ≤ X ^ 4 := by
      have hcast : ((16 * V ^ 2 * 10 ^ k + 4 * (10 ^ k) ^ 2 : ℕ) : ℝ) =
          16 * (V : ℝ) ^ 2 * X + 4 * X ^ 2 := by
        dsimp [X]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hcast]
      have hX3 : (580 : ℝ) ≤ X := by
        dsimp [X]
        have : 1000 ≤ 10 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
        have hR : (1000 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hV2 : (V : ℝ) ^ 2 ≤ 36 * X ^ 2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg V) hV_le_6X 2
        linarith
      have h1 : 16 * (V : ℝ) ^ 2 * X + 4 * X ^ 2 ≤ 580 * X ^ 3 := by
        have hX2_le : X ^ 2 ≤ X ^ 3 := by nlinarith only [hX1, hXpos]
        nlinarith only [hV2, hXpos, hX2_le]
      have h2 : 580 * X ^ 3 ≤ X ^ 4 := by
        have hX3_nn : 0 ≤ X ^ 3 := by positivity
        nlinarith only [hX3, hX3_nn]
      exact h1.trans h2
    have hlog_le : ((Nat.log 2 (10 ^ k) + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by
      have h10_lt : 10 ^ k < 2 ^ (4 * k) := by
        rw [show (2 : ℕ) ^ (4 * k) = 16 ^ k by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]]
        exact Nat.pow_lt_pow_left (by norm_num) (by omega)
      have hlog : Nat.log 2 (10 ^ k) < 4 * k := Nat.log_lt_of_lt_pow (by positivity) h10_lt
      have : Nat.log 2 (10 ^ k) + 1 ≤ 4 * k := by omega
      exact_mod_cast this
    have hPref_le :
        1000000 * (C_inc * ((16 * V ^ 2 * 10 ^ k + 4 * (10 ^ k) ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 100000) + 1) ^ 2 *
          ((Nat.log 2 (10 ^ k) + 1 : ℕ) : ℝ) ^ 3 ≤
        3 * (10 : ℝ) ^ 8 * C_inc ^ 2 * (k : ℝ) ^ 3 * X ^ ((8 : ℝ) / 100000) := by
      have hMr : ((16 * V ^ 2 * 10 ^ k + 4 * (10 ^ k) ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 100000) ≤
          X ^ ((4 : ℝ) / 100000) := by
        calc ((16 * V ^ 2 * 10 ^ k + 4 * (10 ^ k) ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 100000)
            ≤ (X ^ (4 : ℕ)) ^ ((1 : ℝ) / 100000) := Real.rpow_le_rpow (by positivity) hM_le (by norm_num)
          _ = X ^ ((4 : ℝ) / 100000) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
      have hX4_ge1 : 1 ≤ X ^ ((4 : ℝ) / 100000) := Real.one_le_rpow hX1 (by norm_num)
      have hbr : C_inc * ((16 * V ^ 2 * 10 ^ k + 4 * (10 ^ k) ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 100000) + 1 ≤
          2 * C_inc * X ^ ((4 : ℝ) / 100000) := by
        have h1 : C_inc * ((16 * V ^ 2 * 10 ^ k + 4 * (10 ^ k) ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 100000) ≤
            C_inc * X ^ ((4 : ℝ) / 100000) := mul_le_mul_of_nonneg_left hMr (by linarith)
        nlinarith only [h1, hC_inc, hX4_ge1]
      have hbr2 : (C_inc * ((16 * V ^ 2 * 10 ^ k + 4 * (10 ^ k) ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 100000) + 1) ^ 2 ≤
          4 * C_inc ^ 2 * X ^ ((8 : ℝ) / 100000) := by
        have hXsq : (X ^ ((4 : ℝ) / 100000)) ^ (2 : ℕ) = X ^ ((8 : ℝ) / 100000) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
        calc (C_inc * ((16 * V ^ 2 * 10 ^ k + 4 * (10 ^ k) ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 100000) + 1) ^ 2
            ≤ (2 * C_inc * X ^ ((4 : ℝ) / 100000)) ^ 2 := pow_le_pow_left₀ (by positivity) hbr 2
          _ = 4 * C_inc ^ 2 * (X ^ ((4 : ℝ) / 100000)) ^ (2 : ℕ) := by ring
          _ = 4 * C_inc ^ 2 * X ^ ((8 : ℝ) / 100000) := by rw [hXsq]
      have hlog3 : ((Nat.log 2 (10 ^ k) + 1 : ℕ) : ℝ) ^ 3 ≤ 64 * (k : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_le 3
        linarith
      calc 1000000 * (C_inc * ((16 * V ^ 2 * 10 ^ k + 4 * (10 ^ k) ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 100000) + 1) ^ 2 *
            ((Nat.log 2 (10 ^ k) + 1 : ℕ) : ℝ) ^ 3
          ≤ 1000000 * (4 * C_inc ^ 2 * X ^ ((8 : ℝ) / 100000)) * (64 * (k : ℝ) ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hbr2 (by norm_num)) hlog3 (by positivity) (by positivity)
        _ = 256000000 * C_inc ^ 2 * (k : ℝ) ^ 3 * X ^ ((8 : ℝ) / 100000) := by ring
        _ ≤ 3 * (10 : ℝ) ^ 8 * C_inc ^ 2 * (k : ℝ) ^ 3 * X ^ ((8 : ℝ) / 100000) := by
            have hnn : 0 ≤ C_inc ^ 2 * (k : ℝ) ^ 3 * X ^ ((8 : ℝ) / 100000) := by positivity
            nlinarith only [hnn]
    set Pref : ℝ := 3 * (10 : ℝ) ^ 8 * C_inc ^ 2 * (k : ℝ) ^ 3 * X ^ ((8 : ℝ) / 100000)
    have hplane_clean : ((lineConcentratedPairs (10 ^ k) N delta K E').card : ℝ) ≤
        Pref * ((E'.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2) +
        Pref * ((E'.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt X) := by
      refine hcard_plane.trans (hinc_bd.trans ?_)
      have hmul := mul_le_mul_of_nonneg_right hPref_le
        (show 0 ≤ (E'.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
          (E'.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt X by positivity)
      linarith
    have hF_mom : F ^ ((235 : ℝ) / 154) * (E'.card : ℝ) ≤ 2 * X ^ ((1679 : ℝ) / 12320) := by
      calc F ^ ((235 : ℝ) / 154) * (E'.card : ℝ)
          = ∑ _a ∈ E', F ^ ((235 : ℝ) / 154) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ E', F10 a₀ k ((a : ℝ) / X) ^ ((235 : ℝ) / 154) :=
            Finset.sum_le_sum fun a ha => Real.rpow_le_rpow hF.le (hE'F a ha) (by norm_num)
        _ ≤ ∑ a ∈ Finset.range (10 ^ k), F10 a₀ k ((a : ℝ) / X) ^ ((235 : ℝ) / 154) :=
            Finset.sum_le_sum_of_subset_of_nonneg hE' (fun a _ _ => Real.rpow_nonneg (F10_nonneg a₀ k _) _)
        _ ≤ 2 * X ^ ((1679 : ℝ) / 12320) := by
            have hm := moment_235_154_bound_F10_prop92 a₀ ha₀ k 0
            simpa only [zero_add] using hm
    have hN2K_inv : 1 / (N ^ 2 * K) ≤ 4000 * (k : ℝ) * L / S₀ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hK_ge (show 0 ≤ 4000 * (k : ℝ) * L * N ^ 2 by positivity)
      have hEq : 4000 * (k : ℝ) * L * N ^ 2 * (S₀ ^ 2 / (4000 * (k : ℝ) * L * N ^ 2)) = S₀ ^ 2 := by
        field_simp [hk_pos.ne', hL.ne', hNpos.ne']
      linarith
    have hTermA : Pref * ((E'.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2) < RHS / 4 :=
      b2_termA_lt_quarter_rhs hC_inc hC_P hk_pos hL hNmax_lo hLNmax hK hS₀ hF
        (Nat.cast_nonneg V) hV_ub hN2K_inv hE'card_pos hE'_card hF_mom hviol hk_A
    have hTermB : Pref * ((E'.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt X) < RHS / 4 :=
      b2_termB_lt_quarter_rhs hC_inc hC_P hk_pos hL hNmax_lo hLNmax hK hS₀ hF
        (Nat.cast_nonneg V) hV_ub hN2K_inv hE'card_pos hE'_card hF_mom hviol hk_B
    linarith only [hplane_clean, hTermA, hTermB]

end B2Bound

section MainBoxTheorem

/-- Helper: a single `(S₀, F)` slice `E'` disjoint from `majorArcFreqs k Q_maj` satisfies
`(#E') * F * S₀ ≤ X / (320 * k^(A + 2))`. -/
private lemma slice_card_F_S0_le {a₀ A k M₁ M₂ N_max : ℕ} (ha₀ : a₀ < 10) (hk10 : 10 ≤ k)
    (hM₁₂ : M₁ ≤ M₂)
    {C_div C_P C_inc : ℝ} (hC_div1 : 1 ≤ C_div) (hC_P1 : 1 ≤ C_P) (hC_inc1 : 1 ≤ C_inc)
    (hdiv_1000 : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ ((1 : ℝ) / 1000))
    (hinc : ∀ (X V : ℕ) (C : Finset ℕ),
      2 ≤ X → 1 ≤ V → (∀ a ∈ C, a < X) →
      ((planePairs X V C).card : ℝ) ≤
        1000000 * (C_inc * ((16 * V ^ 2 * X + 4 * X ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 100000) + 1) ^ 2 *
          ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 3 *
          ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
           (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)))
    (hNmax_lo : ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (N_max : ℝ))
    (hNmax_hi : (N_max : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000))
    (hLNmax : ((M₂ - M₁ + 1 : ℕ) : ℝ) * (N_max : ℝ) ≤ 4 * ((10 ^ k : ℕ) : ℝ))
    (E' I_N : Finset ℕ) (hI_N : ∀ n ∈ I_N, 1 ≤ n ∧ n ≤ N_max)
    (α β : ℕ → ℂ) (hα : ∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ 1) (hβ : ∀ n ∈ I_N, ‖β n‖ ≤ 1)
    (hParseval : ∑ a ∈ Finset.range (10 ^ k),
        ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ I_N,
            α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ^ 2 ≤
      8 * C_P * ((10 ^ k : ℕ) : ℝ) ^ (2 + (1 : ℝ) / 1000000))
    (hE'_nonTen : E' ⊆ nonTenFreqs k)
    (hE'_disj : Disjoint E' (majorArcFreqs k (200 * k ^ (100 * A + 1000))))
    {S₀ F : ℝ} (hS₀_pos : 0 < S₀) (hF_pos : 0 < F)
    (hS₀_ge_B : ((10 ^ k : ℕ) : ℝ) ^ (1 - (23 : ℝ) / 80 - 1 / 100000) ≤ S₀)
    (hE'_Slo : ∀ a ∈ E', S₀ ≤ ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ I_N,
        α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖)
    (hE'_Flo : ∀ a ∈ E', F ≤ F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)))
    (hk_t1 : 4 * (10 : ℝ) ^ 33 * C_div < (k : ℝ) ^ 18)
    (hk_t2 : 2 * (10 : ℝ) ^ 45 * (k : ℝ) ^ (A + 15) < ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 30))
    (hk_QX : (10 : ℝ) ^ 10 * (k : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42 : ℝ) / 100))
    (hk_A : (10 : ℝ) ^ 35 * C_inc ^ 2 * C_P * (k : ℝ) ^ (4 * A + 14) < ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 1000))
    (hk_B : (10 : ℝ) ^ 47 * C_inc ^ 2 * C_P ^ 2 * (k : ℝ) ^ (6 * A + 19) < ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 1000))
    (hk_K0 : 12 * (10 : ℝ) ^ 7 * (k : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 100000))
    (hk_3 : 16000 * (k : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((14 : ℝ) / 100)) :
    (E'.card : ℝ) * F * S₀ ≤ ((10 ^ k : ℕ) : ℝ) / (320 * (k : ℝ) ^ (A + 2)) := by
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  set L : ℕ := M₂ - M₁ + 1
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  by_contra hviol
  push Not at hviol
  have hE'_ne : E'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul] at hviol
    have : 0 < X / (320 * (k : ℝ) ^ (A + 2)) := by positivity
    linarith
  have hE'_sub_range : E' ⊆ Finset.range (10 ^ k) :=
    fun a ha => Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp (hE'_nonTen ha)).1).2
  have hNmax_ge4 : 4 ≤ N_max := by
    have h1 : (4 : ℝ) ≤ X ^ ((36005 : ℝ) / 100000) := by
      have h10_10 : (10 : ℝ) ^ (10 : ℝ) ≤ X := by
        dsimp [X]; norm_cast; exact Nat.pow_le_pow_right (by norm_num) hk10
      calc (4 : ℝ) ≤ ((10 : ℝ) ^ (10 : ℝ)) ^ ((36005 : ℝ) / 100000) := by
            rw [← Real.rpow_mul (by norm_num)]
            calc (4 : ℝ) ≤ (10 : ℝ) ^ (1 : ℝ) := by norm_num
              _ ≤ (10 : ℝ) ^ (10 * ((36005 : ℝ) / 100000)) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ X ^ ((36005 : ℝ) / 100000) := Real.rpow_le_rpow (by positivity) h10_10 (by norm_num)
    have h4 : (4 : ℝ) ≤ (N_max : ℝ) := h1.trans hNmax_lo
    exact_mod_cast h4
  have hSsq : X ^ ((142498 : ℝ) / 100000) ≤ S₀ ^ 2 := by
    calc X ^ ((142498 : ℝ) / 100000) = (X ^ (1 - (23 : ℝ) / 80 - 1 / 100000)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
      _ ≤ S₀ ^ 2 := pow_le_pow_left₀ (by positivity) hS₀_ge_B 2
  have hK₀_ge : 800 ≤ S₀ ^ 2 / (4000 * (k : ℝ) * (L : ℝ) * (3 * (N_max : ℝ)) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hLN2 : (L : ℝ) * (3 * (N_max : ℝ)) ^ 2 ≤ 36 * X * X ^ ((42495 : ℝ) / 100000) := by
      have h1 : (L : ℝ) * (3 * (N_max : ℝ)) ^ 2 = 9 * ((L : ℝ) * (N_max : ℝ)) * (N_max : ℝ) := by ring
      rw [h1]
      calc 9 * ((L : ℝ) * (N_max : ℝ)) * (N_max : ℝ)
          ≤ 9 * (4 * X) * X ^ ((42495 : ℝ) / 100000) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hLNmax (by norm_num)) hNmax_hi (Nat.cast_nonneg _) (by positivity)
        _ = 36 * X * X ^ ((42495 : ℝ) / 100000) := by ring
    calc 800 * (4000 * (k : ℝ) * (L : ℝ) * (3 * (N_max : ℝ)) ^ 2)
        = 3200000 * (k : ℝ) * ((L : ℝ) * (3 * (N_max : ℝ)) ^ 2) := by ring
      _ ≤ 3200000 * (k : ℝ) * (36 * X * X ^ ((42495 : ℝ) / 100000)) :=
          mul_le_mul_of_nonneg_left hLN2 (by positivity)
      _ = (115200000 * (k : ℝ)) * (X * X ^ ((42495 : ℝ) / 100000)) := by ring
      _ ≤ X ^ ((3 : ℝ) / 100000) * (X * X ^ ((42495 : ℝ) / 100000)) := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hk_K0) (by positivity)
          linarith
      _ = X ^ ((142498 : ℝ) / 100000) := by
          rw [show X * X ^ ((42495 : ℝ) / 100000) = X ^ (1 : ℝ) * X ^ ((42495 : ℝ) / 100000) by rw [Real.rpow_one]]
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; norm_num
      _ ≤ S₀ ^ 2 := hSsq
  have h3_ge : 3 ≤ (12 / (L : ℝ)) * (3 * (N_max : ℝ)) ^ 2 *
      (S₀ ^ 2 / (4000 * (k : ℝ) * (L : ℝ) * (3 * (N_max : ℝ)) ^ 2)) := by
    have hsimp : (12 / (L : ℝ)) * (3 * (N_max : ℝ)) ^ 2 *
        (S₀ ^ 2 / (4000 * (k : ℝ) * (L : ℝ) * (3 * (N_max : ℝ)) ^ 2)) =
        12 * S₀ ^ 2 / (4000 * (k : ℝ) * (L : ℝ) ^ 2) := by
      have hNpos' : (0 : ℝ) < 3 * (N_max : ℝ) := by positivity
      field_simp [hLpos.ne', hk_pos.ne', hNpos'.ne']
    rw [hsimp, le_div_iff₀ (by positivity)]
    have hL_le : (L : ℝ) ≤ 4 * X ^ ((63995 : ℝ) / 100000) := by
      have h1 : (L : ℝ) ≤ 4 * X / (N_max : ℝ) := (le_div_iff₀ (by positivity)).mpr hLNmax
      refine h1.trans ?_
      calc 4 * X / (N_max : ℝ) ≤ 4 * X / X ^ ((36005 : ℝ) / 100000) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hNmax_lo
        _ = 4 * X ^ ((63995 : ℝ) / 100000) := by
            rw [mul_div_assoc, show X / X ^ ((36005 : ℝ) / 100000) = X ^ ((63995 : ℝ) / 100000) by
              calc X / X ^ ((36005 : ℝ) / 100000) = X ^ (1 : ℝ) / X ^ ((36005 : ℝ) / 100000) := by rw [Real.rpow_one]
                _ = X ^ ((1 : ℝ) - (36005 : ℝ) / 100000) := (Real.rpow_sub hXpos _ _).symm
                _ = X ^ ((63995 : ℝ) / 100000) := by congr 1; norm_num]
    have hL2_le : (L : ℝ) ^ 2 ≤ 16 * X ^ ((127990 : ℝ) / 100000) := by
      have hXsq : (X ^ ((63995 : ℝ) / 100000)) ^ (2 : ℕ) = X ^ ((127990 : ℝ) / 100000) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
      calc (L : ℝ) ^ 2 ≤ (4 * X ^ ((63995 : ℝ) / 100000)) ^ 2 := pow_le_pow_left₀ hLpos.le hL_le 2
        _ = 16 * (X ^ ((63995 : ℝ) / 100000)) ^ (2 : ℕ) := by ring
        _ = 16 * X ^ ((127990 : ℝ) / 100000) := by rw [hXsq]
    calc 3 * (4000 * (k : ℝ) * (L : ℝ) ^ 2)
        ≤ 3 * (4000 * (k : ℝ) * (16 * X ^ ((127990 : ℝ) / 100000))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2_le (by positivity)) (by norm_num)
      _ = 12 * ((16000 * (k : ℝ)) * X ^ ((127990 : ℝ) / 100000)) := by ring
      _ ≤ 12 * (X ^ ((14 : ℝ) / 100) * X ^ ((127990 : ℝ) / 100000)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_3 (by positivity)) (by norm_num)
      _ ≤ 12 * X ^ ((142498 : ℝ) / 100000) := by
          rw [← Real.rpow_add hXpos]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by norm_num)
      _ ≤ 12 * S₀ ^ 2 := mul_le_mul_of_nonneg_left hSsq (by norm_num)
  obtain ⟨delta, K, _, _, hd_lo, _, hK_ge_K₀, hK_ge_800, _, h3_K, hbad_lb⟩ :=
    slice_bad_K_exists (k := k) (M₁ := M₁) (M₂ := M₂) (N_max := N_max) (by omega) hM₁₂ hNmax_ge4
      hLNmax E' I_N hE'_sub_range hE'_ne hI_N α β hα hβ hS₀_pos hE'_Slo hK₀_ge h3_ge
  have hE'_card_bd : (E'.card : ℝ) ≤ 8 * C_P * X ^ ((23 : ℝ) / 40 + 21 / 1000000) := by
    have hsum_E : (E'.card : ℝ) * S₀ ^ 2 ≤ 8 * C_P * X ^ (2 + (1 : ℝ) / 1000000) := by
      calc (E'.card : ℝ) * S₀ ^ 2 = ∑ _a ∈ E', S₀ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ E', ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ I_N,
              α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / X))‖ ^ 2 :=
            Finset.sum_le_sum fun a ha => pow_le_pow_left₀ hS₀_pos.le (hE'_Slo a ha) 2
        _ ≤ ∑ a ∈ Finset.range (10 ^ k), ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ I_N,
              α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / X))‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hE'_sub_range (fun _ _ _ => sq_nonneg _)
        _ ≤ 8 * C_P * X ^ (2 + (1 : ℝ) / 1000000) := hParseval
    have h1 : (E'.card : ℝ) ≤ 8 * C_P * X ^ (2 + (1 : ℝ) / 1000000) / X ^ ((142498 : ℝ) / 100000) := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hSsq (Nat.cast_nonneg _)).trans hsum_E
    refine h1.trans ?_
    rw [mul_div_assoc, ← Real.rpow_sub hXpos]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by positivity)
  have hS₀_ge_57 : X ^ ((57 : ℝ) / 80 - 1 / 100000) ≤ S₀ := by
    rw [show (57 : ℝ) / 80 - 1 / 100000 = 1 - (23 : ℝ) / 80 - 1 / 100000 by norm_num]
    exact hS₀_ge_B
  have hB1 := b1_lt_half_rhs (a₀ := a₀) (A := A) (k := k) ha₀ (by omega) hC_div1 hdiv_1000
    hLpos (by positivity) (by linarith) hS₀_pos hF_pos
    (by linarith : (L : ℝ) * (3 * (N_max : ℝ)) ≤ 12 * X) hK_ge_K₀ hS₀_ge_57
    E' hE'_nonTen hE'_Flo hE'_disj hviol hk_t1 hk_t2 hk_QX
  have hB2 := b2_lt_half_rhs (a₀ := a₀) (A := A) (k := k) ha₀ (by omega) hC_inc1 hC_P1 hinc
    hLpos hNmax_lo hLNmax (by linarith) hS₀_pos hF_pos hd_lo h3_K hK_ge_K₀
    E' hE'_sub_range hE'_Flo hE'_card_bd hviol hk_A hk_B
  linarith only [hbad_lb, hB1, hB2]

/-- **Main Minor-Arc Bilinear Type II Box Theorem**:
For any `a₀ < 10` and `A : ℕ`, there exists `K₀` such that for all `k ≥ K₀`, for ANY
interval `I_M = Finset.Icc M₁ M₂`, ANY `I_N ⊆ [1, N_max]` with
`(10^k)^(36005/100000) ≤ N_max ≤ (10^k)^(42495/100000)`, `(M₂ - M₁ + 1) * N_max ≤ 4 * 10^k`,
`m * n < 10^k` on `I_M × I_N`, and ANY 1-bounded coefficients `‖α m‖ ≤ 1`, `‖β n‖ ≤ 1`:
`∑ a ∈ nonTenFreqs k \ majorArcFreqs k (200 * k ^ (100 * A + 1000)),`
`    F10 a₀ k (a / 10^k) * ‖∑ m ∈ Icc M₁ M₂, ∑ n ∈ I_N, α m * β n * e (-a*m*n/10^k)‖ ≤ 10^k / k^A`. -/
theorem typeII_box_minor_arcs_le {a₀ : ℕ} (ha₀ : a₀ < 10) (A : ℕ) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∀ (M₁ M₂ N_max : ℕ) (I_N : Finset ℕ) (α β : ℕ → ℂ),
        1 ≤ M₁ → M₁ ≤ M₂ →
        ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (N_max : ℝ) →
        (N_max : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000) →
        ((M₂ - M₁ + 1 : ℕ) : ℝ) * (N_max : ℝ) ≤ 4 * ((10 ^ k : ℕ) : ℝ) →
        (∀ n ∈ I_N, 1 ≤ n ∧ n ≤ N_max) →
        (∀ m ∈ Finset.Icc M₁ M₂, ∀ n ∈ I_N, m * n < 10 ^ k) →
        (∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ 1) →
        (∀ n ∈ I_N, ‖β n‖ ≤ 1) →
        ∑ a ∈ nonTenFreqs k \ majorArcFreqs k (200 * k ^ (100 * A + 1000)),
            F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
              ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ I_N,
                  α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
          ((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ A := by
  classical
  obtain ⟨C_div, hC_div1, hdiv_1000⟩ := exists_divisor_bound_rpow (show (0 : ℝ) < 1 / 1000 by norm_num)
  obtain ⟨C_P, hC_P1, hdiv_P⟩ := exists_divisor_bound_rpow (show (0 : ℝ) < 1 / 1000000 by norm_num)
  obtain ⟨C_inc, hC_inc1, hinc⟩ := exists_low_height_plane_incidence_rpow (show (0 : ℝ) < 1 / 100000 by norm_num)
  obtain ⟨K_gen, hK_gen⟩ := eventually_poly_le_pow10_rpow (8 * (8 * C_P) ^ ((81 : ℝ) / 235)) A
    (show (0 : ℝ) < (73 : ℝ) / 235 * (1 / 100000) - (81 : ℝ) / 235 * (1 / 1000000) by norm_num)
  obtain ⟨K_t2, hK_t2⟩ := eventually_poly_le_pow10_rpow (4 * (10 : ℝ) ^ 45) (A + 15) (show (0 : ℝ) < 1 / 30 by norm_num)
  obtain ⟨K_QX, hK_QX⟩ := eventually_poly_le_pow10_rpow ((10 : ℝ) ^ 10) 1 (show (0 : ℝ) < 42 / 100 by norm_num)
  obtain ⟨K_A, hK_A⟩ := eventually_poly_le_pow10_rpow (2 * (10 : ℝ) ^ 35 * C_inc ^ 2 * C_P) (4 * A + 14)
    (show (0 : ℝ) < 1 / 1000 by norm_num)
  obtain ⟨K_B, hK_B⟩ := eventually_poly_le_pow10_rpow (2 * (10 : ℝ) ^ 47 * C_inc ^ 2 * C_P ^ 2) (6 * A + 19)
    (show (0 : ℝ) < 1 / 1000 by norm_num)
  obtain ⟨K_K0, hK_K0⟩ := eventually_poly_le_pow10_rpow (12 * (10 : ℝ) ^ 7) 1 (show (0 : ℝ) < 3 / 100000 by norm_num)
  obtain ⟨K_3, hK_3⟩ := eventually_poly_le_pow10_rpow (16000 : ℝ) 1 (show (0 : ℝ) < 14 / 100 by norm_num)
  obtain ⟨K_5k, hK_5k⟩ := eventually_poly_le_pow10_rpow (64 : ℝ) A (show (0 : ℝ) < 1 / 5 by norm_num)
  let K_t1 : ℕ := Nat.ceil (4 * (10 : ℝ) ^ 33 * C_div) + 2
  refine ⟨max (max (max (max K_gen K_t2) (max K_QX K_A)) (max (max K_B K_K0) (max K_3 K_5k))) (max K_t1 10), ?_⟩
  intro k hk M₁ M₂ N_max I_N α β hM₁ hM₁₂ hNmax_lo hNmax_hi hLNmax hI_N hprod hα hβ
  have hk_ge_gen : K_gen ≤ k := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)) hk
  have hk_ge_t2 : K_t2 ≤ k := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)) hk
  have hk_ge_QX : K_QX ≤ k := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)) hk
  have hk_ge_A : K_A ≤ k := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)) hk
  have hk_ge_B : K_B ≤ k := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) (le_max_left _ _)) hk
  have hk_ge_K0 : K_K0 ≤ k := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) (le_max_left _ _)) hk
  have hk_ge_3 : K_3 ≤ k := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)) hk
  have hk_ge_5k : K_5k ≤ k := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)) hk
  have hk_ge_t1 : K_t1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk10 : 10 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  set L : ℕ := M₂ - M₁ + 1
  set Q_maj : ℕ := 200 * k ^ (100 * A + 1000)
  set U : Finset ℕ := nonTenFreqs k \ majorArcFreqs k Q_maj
  let S : ℕ → ℝ := fun a =>
    ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ I_N, α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / X))‖
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hU_nonTen : U ⊆ nonTenFreqs k := Finset.sdiff_subset
  have hU_range : U ⊆ Finset.range (10 ^ k) :=
    fun a ha => Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp (hU_nonTen ha)).1).2
  have hU_disj : Disjoint U (majorArcFreqs k Q_maj) := disjoint_sdiff_self_left
  have hS_nn : ∀ a, 0 ≤ S a := fun _ => norm_nonneg _
  have hI_N_card : I_N.card ≤ N_max := by
    have hsub : I_N ⊆ Finset.Icc 1 N_max := fun n hn => Finset.mem_Icc.mpr (hI_N n hn)
    calc I_N.card ≤ (Finset.Icc 1 N_max).card := Finset.card_le_card hsub
      _ = N_max := by rw [Nat.card_Icc]; omega
  have hI_M_card : (Finset.Icc M₁ M₂).card = L := by rw [Nat.card_Icc]; dsimp [L]; omega
  have hS_triv : ∀ a, S a ≤ 4 * X := by
    intro a
    dsimp [S]
    calc ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ I_N, α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / X))‖
        ≤ ∑ m ∈ Finset.Icc M₁ M₂, ‖∑ n ∈ I_N, α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / X))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ I_N, ‖α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / X))‖ :=
          Finset.sum_le_sum fun m _ => norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc M₁ M₂, ∑ _n ∈ I_N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul, norm_mul, norm_e, mul_one]
          have h1 := hα m hm; have h2 := hβ n hn
          nlinarith only [h1, h2, norm_nonneg (α m), norm_nonneg (β n)]
      _ = (L : ℝ) * (I_N.card : ℝ) := by simp [Finset.sum_const, hI_M_card]
      _ ≤ (L : ℝ) * (N_max : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hI_N_card) hLpos.le
      _ ≤ 4 * X := hLNmax
  have hParseval : ∑ a ∈ Finset.range (10 ^ k), S a ^ 2 ≤ 8 * C_P * X ^ (2 + (1 : ℝ) / 1000000) := by
    set D_div : ℕ := Nat.ceil (C_P * X ^ ((1 : ℝ) / 1000000))
    have hdiv_lt : ∀ r : ℕ, 1 ≤ r → r < 10 ^ k → r.divisors.card ≤ D_div := by
      intro r hr1 hrX
      have h1 := hdiv_P r hr1
      have hrX_R : (r : ℝ) ≤ X := by dsimp [X]; exact_mod_cast hrX.le
      have h2 : (r : ℝ) ^ ((1 : ℝ) / 1000000) ≤ X ^ ((1 : ℝ) / 1000000) :=
        Real.rpow_le_rpow (Nat.cast_nonneg r) hrX_R (by norm_num)
      have h3 : (r.divisors.card : ℝ) ≤ (D_div : ℝ) :=
        h1.trans ((mul_le_mul_of_nonneg_left h2 (by linarith)).trans (Nat.le_ceil _))
      exact_mod_cast h3
    have hbp := bilinear_sum_parseval_le (X := 10 ^ k) (D_div := D_div) (Nat.one_le_pow k 10 (by norm_num))
      (Finset.Icc M₁ M₂) I_N α β (fun m hm => le_trans hM₁ (Finset.mem_Icc.mp hm).1)
      (fun n hn => (hI_N n hn).1) hprod hα hβ hdiv_lt
    have hD_le : (D_div : ℝ) ≤ 2 * C_P * X ^ ((1 : ℝ) / 1000000) := by
      have h1 : (D_div : ℝ) < C_P * X ^ ((1 : ℝ) / 1000000) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 1 ≤ C_P * X ^ ((1 : ℝ) / 1000000) := by
        have hXr : 1 ≤ X ^ ((1 : ℝ) / 1000000) := Real.one_le_rpow hX1 (by norm_num)
        nlinarith only [hC_P1, hXr]
      linarith
    have hcard_mul : ((Finset.Icc M₁ M₂).card : ℝ) * (I_N.card : ℝ) ≤ 4 * X := by
      rw [hI_M_card]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hI_N_card) hLpos.le).trans hLNmax
    calc ∑ a ∈ Finset.range (10 ^ k), S a ^ 2
        ≤ (D_div : ℝ) * X * (((Finset.Icc M₁ M₂).card : ℝ) * (I_N.card : ℝ)) := hbp
      _ ≤ (2 * C_P * X ^ ((1 : ℝ) / 1000000)) * X * (4 * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hD_le hXpos.le) hcard_mul (by positivity) (by positivity)
      _ = 8 * C_P * (X ^ (2 : ℝ) * X ^ ((1 : ℝ) / 1000000)) := by
          rw [show X ^ (2 : ℝ) = X ^ (2 : ℕ) by norm_cast]; ring
      _ = 8 * C_P * X ^ (2 + (1 : ℝ) / 1000000) := by rw [← Real.rpow_add hXpos]
  set B : ℝ := X ^ (1 - (23 : ℝ) / 80 - 1 / 100000)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  set U_small : Finset ℕ := U.filter (fun a => S a ≤ B)
  set U_large : Finset ℕ := U.filter (fun a => ¬ (S a ≤ B))
  have hSmall_le : ∑ a ∈ U_small, F10 a₀ k ((a : ℝ) / X) * S a ≤ (1 / 4 : ℝ) * (X / (k : ℝ) ^ A) := by
    have hP_sub : ∑ a ∈ U_small, S a ^ 2 ≤ (8 * C_P) * X ^ (2 + (1 : ℝ) / 1000000) :=
      (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans hU_range)
        (fun _ _ _ => sq_nonneg _)).trans hParseval
    have hgen := generic_minor_arcs_power_saving ha₀ k U_small ((Finset.filter_subset _ _).trans hU_range)
      S (fun a _ => hS_nn a) (by positivity) (fun a ha => (Finset.mem_filter.mp ha).2) hP_sub
    refine hgen.trans ?_
    have hKgen := hK_gen k hk_ge_gen
    set γ : ℝ := (73 : ℝ) / 235 * (1 / 100000) - (81 : ℝ) / 235 * (1 / 1000000)
    have hexp_eq : 1 - (73 : ℝ) / 235 * (1 / 100000) + (81 : ℝ) / 235 * (1 / 1000000) = 1 - γ := by
      dsimp [γ]; ring
    rw [hexp_eq, Real.rpow_sub hXpos, Real.rpow_one]
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hKgen hXpos.le
    nlinarith only [hmul]
  set F_min : ℝ := 1 / (32 * X * (k : ℝ) ^ A)
  have hFmin_pos : 0 < F_min := by dsimp [F_min]; positivity
  set U_tinyF : Finset ℕ := U_large.filter (fun a => F10 a₀ k ((a : ℝ) / X) < F_min)
  set U_goodF : Finset ℕ := U_large.filter (fun a => ¬ (F10 a₀ k ((a : ℝ) / X) < F_min))
  have hTinyF_le : ∑ a ∈ U_tinyF, F10 a₀ k ((a : ℝ) / X) * S a ≤ (1 / 4 : ℝ) * (X / (k : ℝ) ^ A) := by
    calc ∑ a ∈ U_tinyF, F10 a₀ k ((a : ℝ) / X) * S a
        ≤ ∑ _a ∈ U_tinyF, F_min * (4 * X) :=
          Finset.sum_le_sum fun a ha => mul_le_mul (Finset.mem_filter.mp ha).2.le (hS_triv a) (hS_nn a) hFmin_pos.le
      _ = (U_tinyF.card : ℝ) * (F_min * (4 * X)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ X * (F_min * (4 * X)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsub : U_tinyF ⊆ Finset.range (10 ^ k) :=
            (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hU_range)
          have hcard : U_tinyF.card ≤ 10 ^ k := by simpa using Finset.card_le_card hsub
          dsimp [X]; exact_mod_cast hcard
      _ = (1 / 8 : ℝ) * (X / (k : ℝ) ^ A) := by
          dsimp [F_min]; field_simp [hXpos.ne', hk_pos.ne']; ring
      _ ≤ (1 / 4 : ℝ) * (X / (k : ℝ) ^ A) := by
          have : 0 ≤ X / (k : ℝ) ^ A := by positivity
          linarith
  let Slice : ℕ × ℕ → Finset ℕ := fun p =>
    U_goodF.filter (fun a =>
      (2 : ℝ) ^ p.1 * B ≤ S a ∧ S a < 2 * ((2 : ℝ) ^ p.1 * B) ∧
      (2 : ℝ) ^ p.2 * F_min ≤ F10 a₀ k ((a : ℝ) / X) ∧
      F10 a₀ k ((a : ℝ) / X) < 2 * ((2 : ℝ) ^ p.2 * F_min))
  have hcover : U_goodF ⊆ (Finset.range (4 * k) ×ˢ Finset.range (5 * k)).biUnion Slice := by
    intro a ha
    have ha_large : a ∈ U_large := (Finset.mem_filter.mp ha).1
    have hS_gt_B : B < S a := not_le.mp (Finset.mem_filter.mp ha_large).2
    have hF_ge_Fmin : F_min ≤ F10 a₀ k ((a : ℝ) / X) := not_lt.mp (Finset.mem_filter.mp ha).2
    set rS : ℝ := S a / B
    have hrS_ge1 : 1 ≤ rS := (one_le_div hB_pos).mpr hS_gt_B.le
    set mS : ℕ := Nat.floor rS
    have hmS_ge1 : 1 ≤ mS := Nat.le_floor hrS_ge1
    set jS : ℕ := Nat.log 2 mS
    have hjS_lt : jS < 4 * k := by
      have hmS_lt : mS < 2 ^ (4 * k) := by
        have hB1 : 1 ≤ B := Real.one_le_rpow hX1 (by norm_num)
        have h1 : (mS : ℝ) ≤ rS := Nat.floor_le (by positivity)
        have h2 : rS ≤ 4 * X := by
          dsimp [rS]; rw [div_le_iff₀ hB_pos]; nlinarith only [hS_triv a, hB1, hXpos]
        have h3 : (mS : ℝ) ≤ ((4 * 10 ^ k : ℕ) : ℝ) := by
          simp only [Nat.cast_mul, Nat.cast_ofNat]
          exact h1.trans h2
        have h4 : mS ≤ 4 * 10 ^ k := by exact_mod_cast h3
        exact lt_of_le_of_lt h4 (four_mul_pow10_lt_two_pow_four (by omega))
      exact Nat.log_lt_of_lt_pow (by omega) hmS_lt
    set rF : ℝ := F10 a₀ k ((a : ℝ) / X) / F_min
    have hrF_ge1 : 1 ≤ rF := (one_le_div hFmin_pos).mpr hF_ge_Fmin
    set mF : ℕ := Nat.floor rF
    have hmF_ge1 : 1 ≤ mF := Nat.le_floor hrF_ge1
    set jF : ℕ := Nat.log 2 mF
    have hjF_lt : jF < 5 * k := by
      have hmF_lt : mF < 2 ^ (5 * k) := by
        have h1 : (mF : ℝ) ≤ rF := Nat.floor_le (by positivity)
        have h2 : rF ≤ 32 * X * (k : ℝ) ^ A := by
          have hrew : rF = F10 a₀ k ((a : ℝ) / X) * (32 * X * (k : ℝ) ^ A) := by
            dsimp [rF, F_min]; rw [div_div_eq_mul_div, div_one]
          rw [hrew]
          have hF1 := F10_le_one ha₀ k ((a : ℝ) / X)
          have hpos : 0 ≤ 32 * X * (k : ℝ) ^ A := by positivity
          nlinarith only [hF1, hpos]
        have h3 : 32 * X * (k : ℝ) ^ A < ((2 ^ (5 * k) : ℕ) : ℝ) := by
          have h5k := hK_5k k hk_ge_5k
          have hpow10 : X * X ^ ((1 : ℝ) / 5) < (2 : ℝ) ^ (5 * k) := by
            have hXeq : X * X ^ ((1 : ℝ) / 5) = ((10 : ℝ) ^ ((6 : ℝ) / 5)) ^ (k : ℝ) := by
              rw [show X = (10 : ℝ) ^ (k : ℝ) by dsimp [X]; norm_cast]
              rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
              congr 1; ring
            have h2eq : (2 : ℝ) ^ (5 * k) = (32 : ℝ) ^ (k : ℝ) := by
              rw [← Real.rpow_natCast, show ((5 * k : ℕ) : ℝ) = 5 * (k : ℝ) by push_cast; ring,
                Real.rpow_mul (by norm_num), show (2 : ℝ) ^ (5 : ℝ) = 32 by norm_num]
            rw [hXeq, h2eq]
            refine Real.rpow_lt_rpow (by positivity) ?_ hk_pos
            have : (10 : ℝ) ^ ((6 : ℝ) / 5) < (10 : ℝ) ^ ((3 : ℝ) / 2) :=
              Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
            have h10_32 : (10 : ℝ) ^ ((3 : ℝ) / 2) < 32 := by
              have hsq : ((10 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) < 32 ^ (2 : ℕ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              nlinarith only [hsq, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) ((3 : ℝ) / 2)]
            exact this.trans h10_32
          have hmul : 32 * X * (k : ℝ) ^ A ≤ (1 / 2 : ℝ) * (X * X ^ ((1 : ℝ) / 5)) := by
            have := mul_le_mul_of_nonneg_left h5k hXpos.le
            linarith
          have hcast : ((2 ^ (5 * k) : ℕ) : ℝ) = (2 : ℝ) ^ (5 * k) := by push_cast; rfl
          rw [hcast]; linarith only [hpow10, hmul, show 0 < X * X ^ ((1 : ℝ) / 5) by positivity]
        have h4 : (mF : ℝ) < ((2 ^ (5 * k) : ℕ) : ℝ) := lt_of_le_of_lt (h1.trans h2) h3
        exact_mod_cast h4
      exact Nat.log_lt_of_lt_pow (by omega) hmF_lt
    refine Finset.mem_biUnion.mpr ⟨(jS, jF), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hjS_lt, Finset.mem_range.mpr hjF_lt⟩,
      Finset.mem_filter.mpr ⟨ha, ?_, ?_, ?_, ?_⟩⟩
    · have h1 : (2 : ℝ) ^ jS ≤ rS := (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ jS ≤ (mS : ℝ)).trans (Nat.floor_le (by positivity))
      exact (le_div_iff₀ hB_pos).mp h1
    · have h1 : rS < 2 * (2 : ℝ) ^ jS := by
        have hnat : mS + 1 ≤ 2 ^ (jS + 1) := Nat.lt_pow_succ_log_self (by norm_num) mS
        have hR : (mS : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ jS := by
          have : ((mS + 1 : ℕ) : ℝ) ≤ ((2 ^ (jS + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at this; rw [pow_succ] at this; linarith
        exact lt_of_lt_of_le (Nat.lt_floor_add_one rS) hR
      have := (div_lt_iff₀ hB_pos).mp h1; linarith
    · have h1 : (2 : ℝ) ^ jF ≤ rF := (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ jF ≤ (mF : ℝ)).trans (Nat.floor_le (by positivity))
      exact (le_div_iff₀ hFmin_pos).mp h1
    · have h1 : rF < 2 * (2 : ℝ) ^ jF := by
        have hnat : mF + 1 ≤ 2 ^ (jF + 1) := Nat.lt_pow_succ_log_self (by norm_num) mF
        have hR : (mF : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ jF := by
          have : ((mF + 1 : ℕ) : ℝ) ≤ ((2 ^ (jF + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at this; rw [pow_succ] at this; linarith
        exact lt_of_lt_of_le (Nat.lt_floor_add_one rF) hR
      have := (div_lt_iff₀ hFmin_pos).mp h1; linarith
  have hk_t1 : 4 * (10 : ℝ) ^ 33 * C_div < (k : ℝ) ^ 18 := by
    have h1 : 4 * (10 : ℝ) ^ 33 * C_div < (k : ℝ) := by
      have hkR : (K_t1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_t1
      dsimp [K_t1] at hkR; push_cast at hkR
      linarith [Nat.le_ceil (4 * (10 : ℝ) ^ 33 * C_div)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hpow : (k : ℝ) ≤ (k : ℝ) ^ 18 := le_self_pow₀ hk1 (by norm_num)
    linarith
  have hk_t2 : 2 * (10 : ℝ) ^ 45 * (k : ℝ) ^ (A + 15) < X ^ ((1 : ℝ) / 30) := by
    have h := hK_t2 k hk_ge_t2
    have hpos : 0 < 2 * (10 : ℝ) ^ 45 * (k : ℝ) ^ (A + 15) := by positivity
    linarith
  have hk_QX : (10 : ℝ) ^ 10 * (k : ℝ) ≤ X ^ ((42 : ℝ) / 100) := by
    have h := hK_QX k hk_ge_QX; rw [pow_one] at h; exact h
  have hk_A : (10 : ℝ) ^ 35 * C_inc ^ 2 * C_P * (k : ℝ) ^ (4 * A + 14) < X ^ ((1 : ℝ) / 1000) := by
    have h := hK_A k hk_ge_A
    have hpos : 0 < (10 : ℝ) ^ 35 * C_inc ^ 2 * C_P * (k : ℝ) ^ (4 * A + 14) := by positivity
    linarith
  have hk_B : (10 : ℝ) ^ 47 * C_inc ^ 2 * C_P ^ 2 * (k : ℝ) ^ (6 * A + 19) < X ^ ((1 : ℝ) / 1000) := by
    have h := hK_B k hk_ge_B
    have hpos : 0 < (10 : ℝ) ^ 47 * C_inc ^ 2 * C_P ^ 2 * (k : ℝ) ^ (6 * A + 19) := by positivity
    linarith
  have hk_K0 : 12 * (10 : ℝ) ^ 7 * (k : ℝ) ≤ X ^ ((3 : ℝ) / 100000) := by
    have h := hK_K0 k hk_ge_K0; rw [pow_one] at h; exact h
  have hk_3 : 16000 * (k : ℝ) ≤ X ^ ((14 : ℝ) / 100) := by
    have h := hK_3 k hk_ge_3; rw [pow_one] at h; exact h
  have hslice_bd : ∀ p ∈ Finset.range (4 * k) ×ˢ Finset.range (5 * k),
      ∑ a ∈ Slice p, F10 a₀ k ((a : ℝ) / X) * S a ≤ X / (80 * (k : ℝ) ^ (A + 2)) := by
    intro p _
    set E' : Finset ℕ := Slice p
    set S₀ : ℝ := (2 : ℝ) ^ p.1 * B
    set F : ℝ := (2 : ℝ) ^ p.2 * F_min
    have hS₀_pos : 0 < S₀ := by dsimp [S₀]; positivity
    have hF_pos : 0 < F := by dsimp [F]; positivity
    have hS₀_ge_B : B ≤ S₀ := by
      dsimp [S₀]; have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p.1 := one_le_pow₀ (by norm_num); nlinarith only [h1, hB_pos]
    have hE'_sub_U : E' ⊆ U :=
      (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    have hE'_card_F_S₀ := slice_card_F_S0_le ha₀ hk10 hM₁₂ hC_div1 hC_P1 hC_inc1 hdiv_1000 hinc
      hNmax_lo hNmax_hi hLNmax E' I_N hI_N α β hα hβ hParseval
      (hE'_sub_U.trans hU_nonTen) (Disjoint.mono_left hE'_sub_U hU_disj)
      hS₀_pos hF_pos hS₀_ge_B
      (fun a ha => (Finset.mem_filter.mp ha).2.1) (fun a ha => (Finset.mem_filter.mp ha).2.2.2.1)
      hk_t1 hk_t2 hk_QX hk_A hk_B hk_K0 hk_3
    calc ∑ a ∈ E', F10 a₀ k ((a : ℝ) / X) * S a
        ≤ ∑ _a ∈ E', (2 * F) * (2 * S₀) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hfa := (Finset.mem_filter.mp ha).2
          exact mul_le_mul hfa.2.2.2.le hfa.2.1.le (hS_nn a) (by positivity)
      _ = 4 * ((E'.card : ℝ) * F * S₀) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 4 * (X / (320 * (k : ℝ) ^ (A + 2))) := mul_le_mul_of_nonneg_left hE'_card_F_S₀ (by norm_num)
      _ = X / (80 * (k : ℝ) ^ (A + 2)) := by ring
  have hGoodF_le : ∑ a ∈ U_goodF, F10 a₀ k ((a : ℝ) / X) * S a ≤ (1 / 4 : ℝ) * (X / (k : ℝ) ^ A) := by
    calc ∑ a ∈ U_goodF, F10 a₀ k ((a : ℝ) / X) * S a
        ≤ ∑ a ∈ (Finset.range (4 * k) ×ˢ Finset.range (5 * k)).biUnion Slice, F10 a₀ k ((a : ℝ) / X) * S a :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun a _ _ => mul_nonneg (F10_nonneg a₀ k _) (hS_nn a))
      _ ≤ ∑ p ∈ Finset.range (4 * k) ×ˢ Finset.range (5 * k), ∑ a ∈ Slice p, F10 a₀ k ((a : ℝ) / X) * S a :=
          sum_biUnion_le_sum_sum _ Slice _ (fun a => mul_nonneg (F10_nonneg a₀ k _) (hS_nn a))
      _ ≤ ∑ _p ∈ Finset.range (4 * k) ×ˢ Finset.range (5 * k), (X / (80 * (k : ℝ) ^ (A + 2))) :=
          Finset.sum_le_sum hslice_bd
      _ = ((4 * k * (5 * k) : ℕ) : ℝ) * (X / (80 * (k : ℝ) ^ (A + 2))) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range, nsmul_eq_mul]
      _ = (1 / 4 : ℝ) * (X / (k : ℝ) ^ A) := by
          have hkpow : (k : ℝ) ^ (A + 2) = (k : ℝ) ^ A * (k : ℝ) ^ 2 := by rw [pow_add]
          rw [hkpow]; push_cast; field_simp [hk_pos.ne']; ring
  have hsplit1 : ∑ a ∈ U, F10 a₀ k ((a : ℝ) / X) * S a =
      ∑ a ∈ U_small, F10 a₀ k ((a : ℝ) / X) * S a +
      ∑ a ∈ U_large, F10 a₀ k ((a : ℝ) / X) * S a :=
    (Finset.sum_filter_add_sum_filter_not U (fun a => S a ≤ B)
      (f := fun a => F10 a₀ k ((a : ℝ) / X) * S a)).symm
  have hsplit2 : ∑ a ∈ U_large, F10 a₀ k ((a : ℝ) / X) * S a =
      ∑ a ∈ U_tinyF, F10 a₀ k ((a : ℝ) / X) * S a +
      ∑ a ∈ U_goodF, F10 a₀ k ((a : ℝ) / X) * S a :=
    (Finset.sum_filter_add_sum_filter_not U_large (fun a => F10 a₀ k ((a : ℝ) / X) < F_min)
      (f := fun a => F10 a₀ k ((a : ℝ) / X) * S a)).symm
  have htot_nn : 0 ≤ X / (k : ℝ) ^ A := by positivity
  linarith only [hsplit1, hsplit2, hSmall_le, hTinyF_le, hGoodF_le, htot_nn]

end MainBoxTheorem

end Maynard2019PrimesMissingDecimalDigit
