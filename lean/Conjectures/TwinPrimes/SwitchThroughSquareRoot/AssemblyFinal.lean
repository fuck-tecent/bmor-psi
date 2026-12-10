import Mathlib
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Assembly

open Finset BigOperators

namespace SwitchSqrt

/-- Universal power-saving crusher: any term c * (log X)^m * X^e with c <= 10^12,
m <= 10*A + 100, and e <= 1995/1000 is at most (1/18) * (X / (K * (log X)^(A+5)))^2. -/
private lemma rpow_crush_Bsq {A Y₀ X : ℕ} {M_sw C_R2 c e : ℝ} {m : ℕ}
    (h : BigXData A Y₀ X M_sw C_R2)
    (hc0 : 0 ≤ c) (hc : c ≤ 10 ^ 12) (hm : m ≤ 10 * A + 100) (he : e ≤ 1995 / 1000) :
    c * (Real.log (X : ℝ)) ^ m * (X : ℝ) ^ e ≤
      (1 / 18 : ℝ) * ((X : ℝ) / ((Kparam A X : ℝ) * (Real.log (X : ℝ)) ^ (A + 5 : ℕ))) ^ 2 := by
  set K := Kparam A X
  set lx := Real.log (X : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by have := h.hX64; omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by have := h.hX64; omega)
  have hlx16 : 16 ≤ lx := h.hlog16
  have hlx_pos : 0 < lx := by linarith only [hlx16]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by have := h.hK_ge; omega)
  rw [div_pow, mul_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hK2 : (K : ℝ) ^ 2 ≤ 4 * lx ^ (2 * A + 12 : ℕ) := by
    calc (K : ℝ) ^ 2 ≤ (2 * lx ^ (A + 6 : ℕ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h.hK_hi 2
      _ = 4 * lx ^ (2 * A + 12 : ℕ) := by rw [mul_pow, ← pow_mul, show (A + 6) * 2 = 2 * A + 12 by omega]; norm_num
  have hlog_pow : lx ^ m * lx ^ (2 * A + 12 : ℕ) * (lx ^ (A + 5 : ℕ)) ^ 2 ≤ (X : ℝ) ^ (1 / 1000 : ℝ) := by
    have heq : lx ^ m * lx ^ (2 * A + 12 : ℕ) * (lx ^ (A + 5 : ℕ)) ^ 2 = lx ^ (m + 4 * A + 22 : ℕ) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    rw [heq]
    exact (pow_le_pow_right₀ (by linarith only [hlx16]) (by omega)).trans h.hlog_crush
  have hconst_pow : 72 * c ≤ (X : ℝ) ^ (3 / 1000 : ℝ) := by
    have h72 : 72 * c ≤ (1000000 : ℝ) ^ 3 := by
      have : (72 : ℝ) * 10 ^ 12 ≤ (1000000 : ℝ) ^ 3 := by norm_num
      linarith only [hc, this]
    calc 72 * c ≤ (1000000 : ℝ) ^ 3 := h72
      _ ≤ ((X : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) h.hX_pow 3
      _ = (X : ℝ) ^ (3 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 1000 : ℝ)) 3, ← Real.rpow_mul hXpos.le]; norm_num
  have h18 : 18 * (c * lx ^ m * (X : ℝ) ^ e * ((K : ℝ) ^ 2 * (lx ^ (A + 5 : ℕ)) ^ 2)) ≤ (X : ℝ) ^ 2 := by
    calc 18 * (c * lx ^ m * (X : ℝ) ^ e * ((K : ℝ) ^ 2 * (lx ^ (A + 5 : ℕ)) ^ 2))
        ≤ 18 * (c * lx ^ m * (X : ℝ) ^ e * (4 * lx ^ (2 * A + 12 : ℕ) * (lx ^ (A + 5 : ℕ)) ^ 2)) := by
          gcongr
      _ = (72 * c) * (lx ^ m * lx ^ (2 * A + 12 : ℕ) * (lx ^ (A + 5 : ℕ)) ^ 2) * (X : ℝ) ^ e := by ring
      _ ≤ (X : ℝ) ^ (3 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1995 / 1000 : ℝ) := by
          apply mul_le_mul (mul_le_mul hconst_pow hlog_pow (by positivity) (by positivity))
            (Real.rpow_le_rpow_of_exponent_le hX1 he) (by positivity) (by positivity)
      _ = (X : ℝ) ^ (1999 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
      _ ≤ (X : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = (X : ℝ) ^ 2 := by rw [← Real.rpow_natCast]; norm_num
  linarith only [h18]

/-- Helper bundle of common asymptotic bounds on a single Range 2 rectangle and dyadic block D. -/
private structure R2BlockData (A Y₀ X R₁ R₂ Q₁ Q₂ D H : ℕ) (M_sw C_R2 Msw : ℝ) : Prop where
  hXpos : (0 : ℝ) < (X : ℝ)
  hX1 : (1 : ℝ) ≤ (X : ℝ)
  hlx16 : 16 ≤ Real.log (X : ℝ)
  hK_pos : (0 : ℝ) < (Kparam A X : ℝ)
  hCR2_le : C_R2 ≤ Real.log (X : ℝ)
  hMsw_const : M_sw ≤ Real.log (X : ℝ)
  hD_ge4 : 4 ≤ D
  hD_le_half : (D : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ)
  hinv_D : (1 : ℝ) / (D : ℝ) ≤ 2 * (Real.log (X : ℝ)) ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (-(1 / 2 : ℝ))
  hD1_le : ((D + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ)
  hD1_div_half : ((D + 1 : ℕ) : ℝ) / ((D / 2 : ℕ) : ℝ) ≤ 4
  hlog4D : Real.log ((4 * D : ℕ) : ℝ) ≤ Real.log (X : ℝ)
  hlog3D : Real.log ((3 * D : ℕ) : ℝ) ≤ Real.log (X : ℝ)
  hlog2_4D : ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ)
  hL_le_XR1 : ((R₂ - R₁ : ℕ) : ℝ) ≤ 2 * (R₁ : ℝ) / (Kparam A X : ℝ)
  hL_le_X49 : ((R₂ - R₁ : ℕ) : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)
  hQ1_ge : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (Q₁ : ℝ)
  hQ2_le_XR1 : (Q₂ : ℝ) ≤ (X : ℝ) / (R₁ : ℝ)
  hQ2_le_X : (Q₂ : ℝ) ≤ (X : ℝ)
  hQ2_rpow : (Q₂ : ℝ) ≤ 2 * (X : ℝ) ^ (53 / 100 : ℝ)
  hQlen_le_X53 : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ (53 / 100 : ℝ)
  hLQ_le : ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ 2 * (X : ℝ) / (Kparam A X : ℝ)
  hLQ_le_2X : ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ 2 * (X : ℝ)
  hsqrtQ2 : Real.sqrt (Q₂ : ℝ) ≤ 2 * (X : ℝ) ^ (265 / 1000 : ℝ)
  hlogQ2 : Real.log (Q₂ : ℝ) ≤ Real.log (X : ℝ)
  hMsw_nn : 0 ≤ Msw
  hL_Msw : ((R₂ - R₁ : ℕ) : ℝ) * Msw ≤ 2 * (X : ℝ) / ((Kparam A X : ℝ) * (Real.log (X : ℝ)) ^ (4 * A + 58 : ℕ))
  hH_ge_DL : ((D : ℝ) / ((R₂ - R₁ : ℕ) : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ) ≤ (H : ℝ)
  hH_le_48 : (H : ℝ) ≤ 48 * (Kparam A X : ℝ) * ((D : ℝ) / (R₁ : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ)
  hH_le_rpow : (H : ℝ) ≤ (X : ℝ) ^ (34 / 1000 : ℝ)
  hosc_le : 1 + (H : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) + ((R₁ : ℝ) - ((R₂ - R₁ : ℕ) : ℝ))) / (D : ℝ) ≤
    50 * (Kparam A X : ℝ) * (X : ℝ) ^ (2 / 1000 : ℝ)
  hR1_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (47 / 100 : ℝ) ≤ (R₁ : ℝ)
  hR1_le : (R₁ : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)

/-- Bound on Term 1 (main term T_MT) in Range 2. -/
private lemma range2_term_MT_asymp {A Y₀ X R₁ R₂ Q₁ Q₂ D H : ℕ} {M_sw C_R2 Msw : ℝ}
    (h : BigXData A Y₀ X M_sw C_R2) (b : R2BlockData A Y₀ X R₁ R₂ Q₁ Q₂ D H M_sw C_R2 Msw)
    (_hCR2_pos : 0 < C_R2) :
    let L := R₂ - R₁
    let F₀ := F0param A X
    C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
      ((L : ℝ) * (2 * Real.log ((4 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((4 * D : ℕ) : ℝ) + 1) *
        (((F₀ : ℝ) / ((D / 2 : ℕ) : ℝ)) * Msw ^ 2 +
          ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) *
            (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (((D / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
              8 * ((Q₂ - Q₁ : ℕ) : ℝ)))) ≤
      (1 / 6 : ℝ) * ((X : ℝ) / ((Kparam A X : ℝ) * (Real.log (X : ℝ)) ^ (A + 5 : ℕ))) ^ 2 := by
  intro L F₀
  set K := Kparam A X
  set lx := Real.log (X : ℝ)
  set B := (X : ℝ) / ((K : ℝ) * lx ^ (A + 5 : ℕ))
  have hlx_pos : 0 < lx := by linarith only [b.hlx16]
  have hK_pos : (0 : ℝ) < (K : ℝ) := b.hK_pos
  have hDhalf_pos : (0 : ℝ) < ((D / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < D / 2 by have := b.hD_ge4; omega)
  have hF0_pos : (0 : ℝ) < (F₀ : ℝ) := by
    exact_mod_cast (show 0 < F₀ by have := h.hF0_ge; omega)
  have hlog4D_nn : 0 ≤ Real.log ((4 * D : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * D by have := b.hD_ge4; omega))
  have houter : (2 * Real.log ((4 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((4 * D : ℕ) : ℝ) + 1) ≤ 12 * lx ^ 3 := by
    have h1 : 2 * Real.log ((4 * D : ℕ) : ℝ) + 1 ≤ 3 * lx := by linarith only [b.hlog4D, b.hlx16]
    have h2 : Real.log ((4 * D : ℕ) : ℝ) + 1 ≤ 4 / 3 * lx := by linarith only [b.hlog4D, b.hlx16]
    calc (2 * Real.log ((4 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((4 * D : ℕ) : ℝ) + 1)
        ≤ (3 * lx) ^ 2 * (4 / 3 * lx) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith only [hlog4D_nn]) h1 2) h2 (by linarith only [hlog4D_nn]) (by positivity)
      _ = 12 * lx ^ 3 := by ring
  have hC_outer : C_R2 * ((2 * Real.log ((4 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((4 * D : ℕ) : ℝ) + 1)) ≤ 12 * lx ^ 4 := by
    calc C_R2 * ((2 * Real.log ((4 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((4 * D : ℕ) : ℝ) + 1))
        ≤ lx * (12 * lx ^ 3) := mul_le_mul b.hCR2_le houter (by positivity) hlx_pos.le
      _ = 12 * lx ^ 4 := by ring
  -- Subterm 1a: Msw^2 piece.
  have h1a : (12 * lx ^ 4) * (((D + 1 : ℕ) : ℝ) * (L : ℝ) * (L : ℝ) * (((F₀ : ℝ) / ((D / 2 : ℕ) : ℝ)) * Msw ^ 2)) ≤
      (1 / 18 : ℝ) * B ^ 2 := by
    have hLM2 : ((L : ℝ) * Msw) ^ 2 ≤ 4 * (X : ℝ) ^ 2 / ((K : ℝ) ^ 2 * lx ^ (8 * A + 116 : ℕ)) := by
      calc ((L : ℝ) * Msw) ^ 2
          ≤ (2 * (X : ℝ) / ((K : ℝ) * lx ^ (4 * A + 58 : ℕ))) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) b.hMsw_nn) b.hL_Msw 2
        _ = 4 * (X : ℝ) ^ 2 / ((K : ℝ) ^ 2 * lx ^ (8 * A + 116 : ℕ)) := by
            rw [div_pow, mul_pow, mul_pow, ← pow_mul, show (4 * A + 58) * 2 = 8 * A + 116 by omega]
            norm_num
    have hrew : ((D + 1 : ℕ) : ℝ) * (L : ℝ) * (L : ℝ) * (((F₀ : ℝ) / ((D / 2 : ℕ) : ℝ)) * Msw ^ 2) =
        (((D + 1 : ℕ) : ℝ) / ((D / 2 : ℕ) : ℝ)) * (F₀ : ℝ) * ((L : ℝ) * Msw) ^ 2 := by
      field_simp [hDhalf_pos.ne']
    rw [hrew]
    calc (12 * lx ^ 4) * ((((D + 1 : ℕ) : ℝ) / ((D / 2 : ℕ) : ℝ)) * (F₀ : ℝ) * ((L : ℝ) * Msw) ^ 2)
        ≤ (12 * lx ^ 4) * (4 * lx ^ (2 * A + 30 : ℕ) * (4 * (X : ℝ) ^ 2 / ((K : ℝ) ^ 2 * lx ^ (8 * A + 116 : ℕ)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (mul_le_mul b.hD1_div_half h.hF0_hi (Nat.cast_nonneg _) (by norm_num)) hLM2 (sq_nonneg _) (by positivity)
      _ = 192 * (X : ℝ) ^ 2 / ((K : ℝ) ^ 2 * lx ^ (6 * A + 82 : ℕ)) := by
          have hpow : lx ^ (8 * A + 116 : ℕ) = lx ^ 4 * lx ^ (2 * A + 30 : ℕ) * lx ^ (6 * A + 82 : ℕ) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [hpow]; field_simp [hK_pos.ne', hlx_pos.ne']; ring
      _ ≤ (1 / 18 : ℝ) * B ^ 2 := by
          dsimp only [B]; rw [div_pow, mul_pow, ← pow_mul, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          have h3456 : (3456 : ℝ) * lx ^ (2 * A + 10 : ℕ) ≤ lx ^ (6 * A + 82 : ℕ) := by
            have h16_4 : (3456 : ℝ) ≤ lx ^ 4 := by
              have : (3456 : ℝ) ≤ 16 ^ 4 := by norm_num
              exact this.trans (pow_le_pow_left₀ (by norm_num) b.hlx16 4)
            calc (3456 : ℝ) * lx ^ (2 * A + 10 : ℕ) ≤ lx ^ 4 * lx ^ (2 * A + 10 : ℕ) :=
                  mul_le_mul_of_nonneg_right h16_4 (by positivity)
              _ = lx ^ (2 * A + 14 : ℕ) := by rw [← pow_add]; congr 1; omega
              _ ≤ lx ^ (6 * A + 82 : ℕ) := pow_le_pow_right₀ (by linarith only [b.hlx16]) (by omega)
          have hmul := mul_le_mul_of_nonneg_left h3456 (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ 2 * (K : ℝ) ^ 2)
          have heq : (A + 5) * 2 = 2 * A + 10 := by omega
          rw [heq]; linarith only [hmul]
  -- Subterm 1b: 4*(Q2-Q1)^2 / ((D/2)*F0) piece.
  have h1b : (12 * lx ^ 4) * (((D + 1 : ℕ) : ℝ) * (L : ℝ) * (L : ℝ) *
      (((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) * (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (((D / 2 : ℕ) : ℝ) * (F₀ : ℝ))))) ≤
      (1 / 18 : ℝ) * B ^ 2 := by
    have hLQ2 : ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2 ≤ 4 * (X : ℝ) ^ 2 / (K : ℝ) ^ 2 := by
      calc ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2 ≤ (2 * (X : ℝ) / (K : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) b.hLQ_le 2
        _ = 4 * (X : ℝ) ^ 2 / (K : ℝ) ^ 2 := by rw [div_pow, mul_pow]; norm_num
    have hrew : ((D + 1 : ℕ) : ℝ) * (L : ℝ) * (L : ℝ) *
          (((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) * (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (((D / 2 : ℕ) : ℝ) * (F₀ : ℝ)))) =
        4 * (((D + 1 : ℕ) : ℝ) / ((D / 2 : ℕ) : ℝ)) * ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) *
          (((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2 / (F₀ : ℝ)) := by
      field_simp [hDhalf_pos.ne', hF0_pos.ne']
    rw [hrew]
    calc (12 * lx ^ 4) * (4 * (((D + 1 : ℕ) : ℝ) / ((D / 2 : ℕ) : ℝ)) * ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) *
          (((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2 / (F₀ : ℝ)))
        ≤ (12 * lx ^ 4) * (4 * 4 * (3 * lx) * ((4 * (X : ℝ) ^ 2 / (K : ℝ) ^ 2) / ((1 / 2 : ℝ) * lx ^ (2 * A + 30 : ℕ)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul _ (div_le_div₀ (by positivity) hLQ2 (by positivity) h.hF0_lo) (by positivity) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left b.hD1_div_half (by norm_num)) b.hlog2_4D (Nat.cast_nonneg _) (by norm_num)
      _ = 4608 * (X : ℝ) ^ 2 / ((K : ℝ) ^ 2 * lx ^ (2 * A + 25 : ℕ)) := by
          have hpow : lx ^ (2 * A + 30 : ℕ) = lx ^ 4 * lx * lx ^ (2 * A + 25 : ℕ) := by
            rw [← pow_succ, ← pow_add]; congr 1; omega
          rw [hpow]; field_simp [hK_pos.ne', hlx_pos.ne']; ring
      _ ≤ (1 / 18 : ℝ) * B ^ 2 := by
          dsimp only [B]; rw [div_pow, mul_pow, ← pow_mul, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          have h82944 : (82944 : ℝ) * lx ^ (2 * A + 10 : ℕ) ≤ lx ^ (2 * A + 25 : ℕ) := by
            have h16_5 : (82944 : ℝ) ≤ lx ^ 5 := by
              have : (82944 : ℝ) ≤ 16 ^ 5 := by norm_num
              exact this.trans (pow_le_pow_left₀ (by norm_num) b.hlx16 5)
            calc (82944 : ℝ) * lx ^ (2 * A + 10 : ℕ) ≤ lx ^ 5 * lx ^ (2 * A + 10 : ℕ) :=
                  mul_le_mul_of_nonneg_right h16_5 (by positivity)
              _ = lx ^ (2 * A + 15 : ℕ) := by rw [← pow_add]; congr 1; omega
              _ ≤ lx ^ (2 * A + 25 : ℕ) := pow_le_pow_right₀ (by linarith only [b.hlx16]) (by omega)
          have hmul := mul_le_mul_of_nonneg_left h82944 (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ 2 * (K : ℝ) ^ 2)
          have heq : (A + 5) * 2 = 2 * A + 10 := by omega
          rw [heq]; linarith only [hmul]
  -- Subterm 1c: 8*(Q2-Q1) piece.
  have h1c : (12 * lx ^ 4) * (((D + 1 : ℕ) : ℝ) * (L : ℝ) * (L : ℝ) *
      (((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) * (8 * ((Q₂ - Q₁ : ℕ) : ℝ)))) ≤ (1 / 18 : ℝ) * B ^ 2 := by
    calc (12 * lx ^ 4) * (((D + 1 : ℕ) : ℝ) * (L : ℝ) * (L : ℝ) *
            (((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) * (8 * ((Q₂ - Q₁ : ℕ) : ℝ))))
        = 96 * lx ^ 4 * ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) * (L : ℝ) *
            ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) := by ring
      _ ≤ 96 * lx ^ 4 * (3 * lx) * (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * (X : ℝ) ^ (49 / 100 : ℝ) * (2 * (X : ℝ)) := by
          have hD1X : ((D + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) :=
            b.hD1_le.trans (mul_le_mul_of_nonneg_left b.hD_le_half (by norm_num))
          apply mul_le_mul _ b.hLQ_le_2X (by positivity) (by positivity)
          apply mul_le_mul _ b.hL_le_X49 (Nat.cast_nonneg _) (by positivity)
          apply mul_le_mul _ hD1X (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left b.hlog2_4D (by positivity)
      _ = 1152 * lx ^ 5 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (49 / 100 : ℝ) * (X : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 1152 * lx ^ 5 * (X : ℝ) ^ (199 / 100 : ℝ) := by
          rw [← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos]; norm_num
      _ ≤ (1 / 18 : ℝ) * B ^ 2 :=
          rpow_crush_Bsq h (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hmain : C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
      ((L : ℝ) * (2 * Real.log ((4 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((4 * D : ℕ) : ℝ) + 1) *
        (((F₀ : ℝ) / ((D / 2 : ℕ) : ℝ)) * Msw ^ 2 +
          ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) *
            (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (((D / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
              8 * ((Q₂ - Q₁ : ℕ) : ℝ)))) ≤
      (12 * lx ^ 4) * (((D + 1 : ℕ) : ℝ) * (L : ℝ) * (L : ℝ) *
        (((F₀ : ℝ) / ((D / 2 : ℕ) : ℝ)) * Msw ^ 2 +
          ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) *
            (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (((D / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
              8 * ((Q₂ - Q₁ : ℕ) : ℝ)))) := by
    have hfac : C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
          ((L : ℝ) * (2 * Real.log ((4 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((4 * D : ℕ) : ℝ) + 1) *
            (((F₀ : ℝ) / ((D / 2 : ℕ) : ℝ)) * Msw ^ 2 +
              ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) *
                (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (((D / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                  8 * ((Q₂ - Q₁ : ℕ) : ℝ)))) =
        (C_R2 * ((2 * Real.log ((4 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((4 * D : ℕ) : ℝ) + 1))) *
          (((D + 1 : ℕ) : ℝ) * (L : ℝ) * (L : ℝ) *
            (((F₀ : ℝ) / ((D / 2 : ℕ) : ℝ)) * Msw ^ 2 +
              ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) *
                (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (((D / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                  8 * ((Q₂ - Q₁ : ℕ) : ℝ)))) := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hC_outer (by positivity)
  have hsplit : (12 * lx ^ 4) * (((D + 1 : ℕ) : ℝ) * (L : ℝ) * (L : ℝ) *
        (((F₀ : ℝ) / ((D / 2 : ℕ) : ℝ)) * Msw ^ 2 +
          ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) *
            (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (((D / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
              8 * ((Q₂ - Q₁ : ℕ) : ℝ)))) =
      (12 * lx ^ 4) * (((D + 1 : ℕ) : ℝ) * (L : ℝ) * (L : ℝ) * (((F₀ : ℝ) / ((D / 2 : ℕ) : ℝ)) * Msw ^ 2)) +
      (12 * lx ^ 4) * (((D + 1 : ℕ) : ℝ) * (L : ℝ) * (L : ℝ) *
        (((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) * (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (((D / 2 : ℕ) : ℝ) * (F₀ : ℝ))))) +
      (12 * lx ^ 4) * (((D + 1 : ℕ) : ℝ) * (L : ℝ) * (L : ℝ) *
        (((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) * (8 * ((Q₂ - Q₁ : ℕ) : ℝ)))) := by ring
  linarith only [hmain, hsplit, h1a, h1b, h1c]

/-- Bound on Term 2 (Poisson tails T_tail) in Range 2. -/
private lemma range2_term_tail_asymp {A Y₀ X R₁ R₂ Q₁ Q₂ D H : ℕ} {M_sw C_R2 Msw : ℝ}
    (h : BigXData A Y₀ X M_sw C_R2) (b : R2BlockData A Y₀ X R₁ R₂ Q₁ Q₂ D H M_sw C_R2 Msw)
    (hL_pos : 1 ≤ R₂ - R₁) (hH_pos : 1 ≤ H) :
    let L := R₂ - R₁
    C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
      (((Q₂ - Q₁ : ℕ) : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1) + (D : ℝ)) *
        (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) ≤
      (1 / 6 : ℝ) * ((X : ℝ) / ((Kparam A X : ℝ) * (Real.log (X : ℝ)) ^ (A + 5 : ℕ))) ^ 2 := by
  intro L
  set lx := Real.log (X : ℝ)
  have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hHposR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
  have hbase : ((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ)) ≤ 3 * (X : ℝ) ^ (-(1 / 500 : ℝ)) := by
    have hHL : (D : ℝ) * (X : ℝ) ^ (1 / 500 : ℝ) ≤ (H : ℝ) * (L : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right b.hH_ge_DL hLposR.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hLposR.ne'] at h1
      exact h1
    rw [Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
    calc 3 * (D : ℝ) = 3 * (X : ℝ) ^ (-(1 / 500 : ℝ)) * ((D : ℝ) * (X : ℝ) ^ (1 / 500 : ℝ)) := by
          have : (X : ℝ) ^ (-(1 / 500 : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ) = 1 := by rw [← Real.rpow_add b.hXpos]; norm_num
          calc 3 * (D : ℝ) = 3 * (D : ℝ) * 1 := (mul_one _).symm
            _ = 3 * (D : ℝ) * ((X : ℝ) ^ (-(1 / 500 : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ)) := by rw [this]
            _ = 3 * (X : ℝ) ^ (-(1 / 500 : ℝ)) * ((D : ℝ) * (X : ℝ) ^ (1 / 500 : ℝ)) := by ring
      _ ≤ 3 * (X : ℝ) ^ (-(1 / 500 : ℝ)) * ((H : ℝ) * (L : ℝ)) := mul_le_mul_of_nonneg_left hHL (by positivity)
  have h3_59 : (3 : ℝ) ^ 59 ≤ (X : ℝ) ^ (5 / 1000 : ℝ) := by
    have h3_12 : (3 : ℝ) ^ 12 ≤ (X : ℝ) ^ (1 / 1000 : ℝ) :=
      (by norm_num : (3 : ℝ) ^ 12 ≤ 1000000).trans h.hX_pow
    calc (3 : ℝ) ^ 59 ≤ (3 : ℝ) ^ 60 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = ((3 : ℝ) ^ 12) ^ 5 := by rw [← pow_mul]
      _ ≤ ((X : ℝ) ^ (1 / 1000 : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) h3_12 5
      _ = (X : ℝ) ^ (5 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 1000 : ℝ)) 5, ← Real.rpow_mul b.hXpos.le]; norm_num
  have hpow59 : (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 ≤ (X : ℝ) ^ (-(113 / 1000 : ℝ)) := by
    calc (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59
        ≤ (3 * (X : ℝ) ^ (-(1 / 500 : ℝ))) ^ 59 := pow_le_pow_left₀ (by positivity) hbase 59
      _ = (3 : ℝ) ^ 59 * (X : ℝ) ^ (-(118 / 1000 : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (-(1 / 500 : ℝ))) 59, ← Real.rpow_mul b.hXpos.le]; norm_num
      _ ≤ (X : ℝ) ^ (5 / 1000 : ℝ) * (X : ℝ) ^ (-(118 / 1000 : ℝ)) := mul_le_mul_of_nonneg_right h3_59 (by positivity)
      _ = (X : ℝ) ^ (-(113 / 1000 : ℝ)) := by rw [← Real.rpow_add b.hXpos]; norm_num
  have hmid : ((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1) + (D : ℝ) ≤ 5 * lx * (X : ℝ) ^ (53 / 100 : ℝ) := by
    have hlog1 : Real.log ((3 * D : ℕ) : ℝ) + 1 ≤ 2 * lx := by linarith only [b.hlog3D, b.hlx16]
    have h1 : ((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1) ≤ 4 * lx * (X : ℝ) ^ (53 / 100 : ℝ) := by
      have hlog3D_nn : 0 ≤ Real.log ((3 * D : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * D by have := b.hD_ge4; omega))
      calc ((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1)
          ≤ (2 * (X : ℝ) ^ (53 / 100 : ℝ)) * (2 * lx) :=
            mul_le_mul b.hQlen_le_X53 hlog1 (by linarith only [hlog3D_nn]) (by positivity)
        _ = 4 * lx * (X : ℝ) ^ (53 / 100 : ℝ) := by ring
    have h2 : (D : ℝ) ≤ lx * (X : ℝ) ^ (53 / 100 : ℝ) := by
      have hDX : (D : ℝ) ≤ (X : ℝ) ^ (53 / 100 : ℝ) :=
        b.hD_le_half.trans (Real.rpow_le_rpow_of_exponent_le b.hX1 (by norm_num))
      exact hDX.trans (le_mul_of_one_le_left (by positivity) (by linarith only [b.hlx16]))
    linarith only [h1, h2]
  have hD1L : ((D + 1 : ℕ) : ℝ) * (L : ℝ) ≤ 2 * (X : ℝ) ^ (99 / 100 : ℝ) := by
    calc ((D + 1 : ℕ) : ℝ) * (L : ℝ)
        ≤ (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * (X : ℝ) ^ (49 / 100 : ℝ) :=
          mul_le_mul (b.hD1_le.trans (mul_le_mul_of_nonneg_left b.hD_le_half (by norm_num)))
            b.hL_le_X49 (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (X : ℝ) ^ (99 / 100 : ℝ) := by rw [mul_assoc, ← Real.rpow_add b.hXpos]; norm_num
  have hcr := rpow_crush_Bsq h (c := 20) (e := 1937 / 1000) (m := 2) (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hbound : C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
      (((Q₂ - Q₁ : ℕ) : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1) + (D : ℝ)) *
        (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) ≤ 20 * lx ^ 2 * (X : ℝ) ^ (1937 / 1000 : ℝ) := by
    have hlog3D_nn : 0 ≤ Real.log ((3 * D : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * D by have := b.hD_ge4; omega))
    calc C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
            (((Q₂ - Q₁ : ℕ) : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1) + (D : ℝ)) *
              (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59)
        ≤ lx * (2 * (X : ℝ) ^ (99 / 100 : ℝ)) *
            ((2 * (X : ℝ) ^ (53 / 100 : ℝ)) * (5 * lx * (X : ℝ) ^ (53 / 100 : ℝ)) * (X : ℝ) ^ (-(113 / 1000 : ℝ))) := by
          apply mul_le_mul (mul_le_mul b.hCR2_le hD1L (by positivity) (by linarith only [b.hlx16]))
            (mul_le_mul (mul_le_mul b.hQlen_le_X53 hmid (by positivity) (by positivity)) hpow59 (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = 20 * lx ^ 2 * ((X : ℝ) ^ (99 / 100 : ℝ) * (X : ℝ) ^ (53 / 100 : ℝ) *
            (X : ℝ) ^ (53 / 100 : ℝ) * (X : ℝ) ^ (-(113 / 1000 : ℝ))) := by ring
      _ = 20 * lx ^ 2 * (X : ℝ) ^ (1937 / 1000 : ℝ) := by
          rw [← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos]; norm_num
  have hBsq_nn : 0 ≤ ((X : ℝ) / ((Kparam A X : ℝ) * lx ^ (A + 5 : ℕ))) ^ 2 := sq_nonneg _
  linarith only [hbound, hcr, hBsq_nn]

/-- Bound on Term 3 (U^{Err1}) in Range 2. -/
private lemma range2_term_U_asymp {A Y₀ X R₁ R₂ Q₁ Q₂ D H : ℕ} {M_sw C_R2 Msw : ℝ}
    (h : BigXData A Y₀ X M_sw C_R2) (b : R2BlockData A Y₀ X R₁ R₂ Q₁ Q₂ D H M_sw C_R2 Msw)
    (h3D_le_X : 3 * D ≤ X) :
    let L := R₂ - R₁
    C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
      ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (H : ℝ) *
        (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) *
        (H : ℝ) ^ (1 / 5000 : ℝ) / ((D : ℝ) ^ 2)) ≤
      (1 / 6 : ℝ) * ((X : ℝ) / ((Kparam A X : ℝ) * (Real.log (X : ℝ)) ^ (A + 5 : ℕ))) ^ 2 := by
  intro L
  set lx := Real.log (X : ℝ)
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by have := b.hD_ge4; omega)
  have hD1_div_D : ((D + 1 : ℕ) : ℝ) / (D : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hDpos]; exact b.hD1_le
  have h3D_pow : ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) := by
    calc ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) ≤ (X : ℝ) ^ (1 / 5000 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h3D_le_X) (by norm_num)
      _ ≤ (X : ℝ) ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le b.hX1 (by norm_num)
  have hH_pow : (H : ℝ) ^ (1 / 5000 : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) := by
    have hH_le_X : (H : ℝ) ≤ (X : ℝ) :=
      b.hH_le_rpow.trans ((Real.rpow_le_rpow_of_exponent_le b.hX1 (by norm_num : (34 / 1000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    calc (H : ℝ) ^ (1 / 5000 : ℝ) ≤ (X : ℝ) ^ (1 / 5000 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hH_le_X (by norm_num)
      _ ≤ (X : ℝ) ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le b.hX1 (by norm_num)
  have hlog3D_sq : (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * lx ^ 2 := by
    have hlog3D_nn : 0 ≤ Real.log ((3 * D : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * D by have := b.hD_ge4; omega))
    calc (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 ≤ (2 * lx) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hlog3D_nn]) (by linarith only [b.hlog3D, b.hlx16]) 2
      _ = 4 * lx ^ 2 := by ring
  have hLQ2 : ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2 ≤ 4 * (X : ℝ) ^ 2 := by
    calc ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2 ≤ (2 * (X : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) b.hLQ_le_2X 2
      _ = 4 * (X : ℝ) ^ 2 := by ring
  have hrew : C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
        ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (H : ℝ) *
          (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) *
          (H : ℝ) ^ (1 / 5000 : ℝ) / ((D : ℝ) ^ 2)) =
      C_R2 * (((D + 1 : ℕ) : ℝ) / (D : ℝ)) * ((1 : ℝ) / (D : ℝ)) *
        (((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2) * (H : ℝ) *
        (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) * (H : ℝ) ^ (1 / 5000 : ℝ) := by
    field_simp [hDpos.ne']
  have hbound : C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
      ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (H : ℝ) *
        (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) *
        (H : ℝ) ^ (1 / 5000 : ℝ) / ((D : ℝ) ^ 2)) ≤
      64 * lx ^ (2 * A + 23 : ℕ) * (X : ℝ) ^ (1536 / 1000 : ℝ) := by
    rw [hrew]
    calc C_R2 * (((D + 1 : ℕ) : ℝ) / (D : ℝ)) * ((1 : ℝ) / (D : ℝ)) *
            (((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2) * (H : ℝ) *
            (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) * (H : ℝ) ^ (1 / 5000 : ℝ)
        ≤ lx * 2 * (2 * lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (-(1 / 2 : ℝ))) *
            (4 * (X : ℝ) ^ 2) * (X : ℝ) ^ (34 / 1000 : ℝ) * (4 * lx ^ 2) *
            (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) := by
          apply mul_le_mul _ hH_pow (by positivity) (by positivity)
          apply mul_le_mul _ h3D_pow (by positivity) (by positivity)
          apply mul_le_mul _ hlog3D_sq (sq_nonneg _) (by positivity)
          apply mul_le_mul _ b.hH_le_rpow (Nat.cast_nonneg _) (by positivity)
          apply mul_le_mul _ hLQ2 (sq_nonneg _) (by positivity)
          apply mul_le_mul _ b.hinv_D (by positivity) (by positivity)
          exact mul_le_mul b.hCR2_le hD1_div_D (by positivity) (by linarith only [b.hlx16])
      _ = 64 * (lx * lx ^ (2 * A + 20 : ℕ) * lx ^ 2) *
            ((X : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ (2 : ℝ) * (X : ℝ) ^ (34 / 1000 : ℝ) *
              (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ)) := by
          rw [← Real.rpow_natCast (X : ℝ) 2]; norm_num; ring
      _ = 64 * lx ^ (2 * A + 23 : ℕ) * (X : ℝ) ^ (1536 / 1000 : ℝ) := by
          have hl : lx * lx ^ (2 * A + 20 : ℕ) * lx ^ 2 = lx ^ (2 * A + 23 : ℕ) := by
            rw [← pow_succ', ← pow_add]
          rw [hl, ← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos]
          norm_num
  have hcr := rpow_crush_Bsq h (c := 64) (e := 1536 / 1000) (m := 2 * A + 23) (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hBsq_nn : 0 ≤ ((X : ℝ) / ((Kparam A X : ℝ) * lx ^ (A + 5 : ℕ))) ^ 2 := sq_nonneg _
  linarith only [hbound, hcr, hBsq_nn]

/-- Bound on Term 4 (V^{Err1}) in Range 2. -/
private lemma range2_term_V_asymp {A Y₀ X R₁ R₂ Q₁ Q₂ D H : ℕ} {M_sw C_R2 Msw : ℝ}
    (h : BigXData A Y₀ X M_sw C_R2) (b : R2BlockData A Y₀ X R₁ R₂ Q₁ Q₂ D H M_sw C_R2 Msw)
    (h3D_le_X : 3 * D ≤ X) (hQ_lt : Q₁ < Q₂) :
    let L := R₂ - R₁
    let R₀ : ℝ := (R₁ : ℝ) - (L : ℝ)
    let Z := Zparam X
    C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
      (((L : ℝ) / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 *
        (((Real.log (Z : ℝ) + 1) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
            (H : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) +
         (H : ℝ) * ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
            ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ)))) ≤
      (1 / 6 : ℝ) * ((X : ℝ) / ((Kparam A X : ℝ) * (Real.log (X : ℝ)) ^ (A + 5 : ℕ))) ^ 2 := by
  intro L R₀ Z
  set K := Kparam A X
  set lx := Real.log (X : ℝ)
  set B := (X : ℝ) / ((K : ℝ) * lx ^ (A + 5 : ℕ))
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by have := b.hD_ge4; omega)
  have hZpos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by have := h.hZ_ge; omega)
  have hpref : C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) * (((L : ℝ) / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2) ≤
      8 * lx * (X : ℝ) ^ 2 := by
    have hrew : C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) * (((L : ℝ) / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2) =
        C_R2 * (((D + 1 : ℕ) : ℝ) / (D : ℝ)) * ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2 := by
      field_simp [hDpos.ne']
    rw [hrew]
    have hD1D : ((D + 1 : ℕ) : ℝ) / (D : ℝ) ≤ 2 := by rw [div_le_iff₀ hDpos]; exact b.hD1_le
    have hLQ2 : ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2 ≤ 4 * (X : ℝ) ^ 2 := by
      calc ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2 ≤ (2 * (X : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) b.hLQ_le_2X 2
        _ = 4 * (X : ℝ) ^ 2 := by ring
    calc C_R2 * (((D + 1 : ℕ) : ℝ) / (D : ℝ)) * ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2
        ≤ lx * 2 * (4 * (X : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul b.hCR2_le hD1D (by positivity) (by linarith only [b.hlx16])) hLQ2 (sq_nonneg _) (by positivity)
      _ = 8 * lx * (X : ℝ) ^ 2 := by ring
  -- Part 4a: smooth Kloosterman part.
  have h4a : (8 * lx * (X : ℝ) ^ 2) *
      (((Real.log (Z : ℝ) + 1) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
        (H : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)) ≤ (1 / 18 : ℝ) * B ^ 2 := by
    have hlogZ_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast h.hZ_ge)
    have hlogZ_le : Real.log (Z : ℝ) + 1 ≤ 2 * lx := by
      have hZX : (Z : ℝ) ≤ (X : ℝ) :=
        h.hZ_hi.trans ((Real.rpow_le_rpow_of_exponent_le b.hX1 (by norm_num : (1 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
      have := Real.log_le_log hZpos hZX
      linarith only [this, b.hlx16]
    have hlogQ_nn : 0 ≤ Real.log (Q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q₂ by omega))
    have hlogQ_le : Real.log (Q₂ : ℝ) + 3 ≤ 2 * lx := by linarith only [b.hlogQ2, b.hlx16]
    have hosc : 1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ) ≤ 100 * lx ^ (A + 6 : ℕ) * (X : ℝ) ^ (2 / 1000 : ℝ) := by
      calc 1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)
          ≤ 50 * (K : ℝ) * (X : ℝ) ^ (2 / 1000 : ℝ) := b.hosc_le
        _ ≤ 50 * (2 * lx ^ (A + 6 : ℕ)) * (X : ℝ) ^ (2 / 1000 : ℝ) := by gcongr; exact h.hK_hi
        _ = 100 * lx ^ (A + 6 : ℕ) * (X : ℝ) ^ (2 / 1000 : ℝ) := by ring
    have hlogZ_div_D : (Real.log (Z : ℝ) + 1) / (D : ℝ) ≤ 4 * lx ^ (2 * A + 21 : ℕ) * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_one_div]
      calc (Real.log (Z : ℝ) + 1) * ((1 : ℝ) / (D : ℝ))
          ≤ (2 * lx) * (2 * lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul hlogZ_le b.hinv_D (by positivity) (by positivity)
        _ = 4 * (lx * lx ^ (2 * A + 20 : ℕ)) * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
        _ = 4 * lx ^ (2 * A + 21 : ℕ) * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← pow_succ']
    have hosc_nn : 0 ≤ 1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ) := by
      have : (L : ℝ) + R₀ = (R₁ : ℝ) := by dsimp only [R₀]; ring
      rw [this]; positivity
    calc (8 * lx * (X : ℝ) ^ 2) *
            (((Real.log (Z : ℝ) + 1) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
              (H : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3))
        ≤ (8 * lx * (X : ℝ) ^ 2) *
            ((4 * lx ^ (2 * A + 21 : ℕ) * (X : ℝ) ^ (-(1 / 2 : ℝ))) *
              (100 * lx ^ (A + 6 : ℕ) * (X : ℝ) ^ (2 / 1000 : ℝ)) *
              (X : ℝ) ^ (34 / 1000 : ℝ) * (2 * (X : ℝ) ^ (265 / 1000 : ℝ)) * (2 * lx)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul _ hlogQ_le (by linarith only [hlogQ_nn]) (by positivity)
          apply mul_le_mul _ b.hsqrtQ2 (Real.sqrt_nonneg _) (by positivity)
          apply mul_le_mul _ b.hH_le_rpow (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul hlogZ_div_D hosc hosc_nn (by positivity)
      _ = 12800 * (lx * lx ^ (2 * A + 21 : ℕ) * lx ^ (A + 6 : ℕ) * lx) *
            ((X : ℝ) ^ (2 : ℝ) * (X : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ (2 / 1000 : ℝ) *
              (X : ℝ) ^ (34 / 1000 : ℝ) * (X : ℝ) ^ (265 / 1000 : ℝ)) := by
          rw [← Real.rpow_natCast (X : ℝ) 2]; norm_num; ring
      _ = 12800 * lx ^ (3 * A + 29 : ℕ) * (X : ℝ) ^ (1801 / 1000 : ℝ) := by
          have hl : lx * lx ^ (2 * A + 21 : ℕ) * lx ^ (A + 6 : ℕ) * lx = lx ^ (3 * A + 29 : ℕ) := by
            rw [← pow_succ', ← pow_add, ← pow_succ]; congr 1; omega
          rw [hl, ← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos]
          norm_num
      _ ≤ (1 / 18 : ℝ) * B ^ 2 :=
          rpow_crush_Bsq h (by norm_num) (by norm_num) (by omega) (by norm_num)
  -- Part 4b: radical truncation tail.
  have h4b : (8 * lx * (X : ℝ) ^ 2) *
      ((H : ℝ) * ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
        ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ))) ≤ (1 / 18 : ℝ) * B ^ 2 := by
    have hinvZ : (1 : ℝ) / (Z : ℝ) ≤ 2 * (X : ℝ) ^ (-(1 / 5 : ℝ)) := by
      rw [div_le_iff₀ hZpos]
      calc (1 : ℝ) = 2 * (X : ℝ) ^ (-(1 / 5 : ℝ)) * ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ)) := by
            have : (X : ℝ) ^ (-(1 / 5 : ℝ)) * (X : ℝ) ^ (1 / 5 : ℝ) = 1 := by rw [← Real.rpow_add b.hXpos]; norm_num
            linarith only [this]
        _ ≤ 2 * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (Z : ℝ) := mul_le_mul_of_nonneg_left h.hZ_lo (by positivity)
    have hsqrtZ_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) ≤ Real.sqrt (Z : ℝ) := by
      have hsq : ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ)) ^ 2 ≤ (Z : ℝ) := by
        calc ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ)) ^ 2
            = (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul b.hXpos.le]; norm_num
          _ ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) := by
              have : (0 : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by positivity
              linarith only [this]
          _ ≤ (Z : ℝ) := h.hZ_lo
      exact (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr hsq
    have hinv_sqrtZ : (1 : ℝ) / Real.sqrt (Z : ℝ) ≤ 2 * (X : ℝ) ^ (-(1 / 10 : ℝ)) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hZpos)]
      calc (1 : ℝ) = 2 * (X : ℝ) ^ (-(1 / 10 : ℝ)) * ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ)) := by
            have : (X : ℝ) ^ (-(1 / 10 : ℝ)) * (X : ℝ) ^ (1 / 10 : ℝ) = 1 := by rw [← Real.rpow_add b.hXpos]; norm_num
            linarith only [this]
        _ ≤ 2 * (X : ℝ) ^ (-(1 / 10 : ℝ)) * Real.sqrt (Z : ℝ) := mul_le_mul_of_nonneg_left hsqrtZ_lo (by positivity)
    have ht1 : (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) ≤ 8 * lx ^ 2 * (X : ℝ) ^ (-(99 / 1000 : ℝ)) := by
      have hlog3D_nn : 0 ≤ Real.log ((3 * D : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * D by have := b.hD_ge4; omega))
      rw [div_eq_mul_one_div]
      calc (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((1 : ℝ) / (Z : ℝ))
          ≤ (2 * lx) ^ 2 * (2 * (X : ℝ) ^ (-(1 / 5 : ℝ))) :=
            mul_le_mul (pow_le_pow_left₀ (by linarith only [hlog3D_nn]) (by linarith only [b.hlog3D, b.hlx16]) 2)
              hinvZ (by positivity) (by positivity)
        _ = 8 * lx ^ 2 * (X : ℝ) ^ (-(1 / 5 : ℝ)) := by ring
        _ ≤ 8 * lx ^ 2 * (X : ℝ) ^ (-(99 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le b.hX1 (by norm_num)) (by positivity)
    have ht2 : ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ) ≤ 2 * lx ^ 2 * (X : ℝ) ^ (-(99 / 1000 : ℝ)) := by
      have h3D_p : ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) := by
        calc ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) ≤ (X : ℝ) ^ (1 / 2500 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h3D_le_X) (by norm_num)
          _ ≤ (X : ℝ) ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le b.hX1 (by norm_num)
      rw [div_eq_mul_one_div]
      calc ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) * ((1 : ℝ) / Real.sqrt (Z : ℝ))
          ≤ (X : ℝ) ^ (1 / 1000 : ℝ) * (2 * (X : ℝ) ^ (-(1 / 10 : ℝ))) :=
            mul_le_mul h3D_p hinv_sqrtZ (by positivity) (by positivity)
        _ = 2 * (X : ℝ) ^ (-(99 / 1000 : ℝ)) := by rw [mul_left_comm, ← Real.rpow_add b.hXpos]; norm_num
        _ ≤ 2 * lx ^ 2 * (X : ℝ) ^ (-(99 / 1000 : ℝ)) := by
            have h1 : (1 : ℝ) ≤ lx ^ 2 := one_le_pow₀ (by linarith only [b.hlx16])
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (X : ℝ) ^ (-(99 / 1000 : ℝ)))
            linarith only [h2]
    calc (8 * lx * (X : ℝ) ^ 2) *
            ((H : ℝ) * ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
              ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ)))
        ≤ (8 * lx * (X : ℝ) ^ 2) * ((X : ℝ) ^ (34 / 1000 : ℝ) * (10 * lx ^ 2 * (X : ℝ) ^ (-(99 / 1000 : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul b.hH_le_rpow (by linarith only [ht1, ht2]) (by positivity) (by positivity)
      _ = 80 * lx ^ 3 * ((X : ℝ) ^ (2 : ℝ) * (X : ℝ) ^ (34 / 1000 : ℝ) * (X : ℝ) ^ (-(99 / 1000 : ℝ))) := by
          rw [← Real.rpow_natCast (X : ℝ) 2]; norm_num; ring
      _ = 80 * lx ^ 3 * (X : ℝ) ^ (1935 / 1000 : ℝ) := by
          rw [← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos]; norm_num
      _ ≤ (1 / 18 : ℝ) * B ^ 2 :=
          rpow_crush_Bsq h (by norm_num) (by norm_num) (by omega) (by norm_num)
  set br := ((Real.log (Z : ℝ) + 1) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
      (H : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) +
      (H : ℝ) * ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
        ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ))
  have hbr_nn : 0 ≤ br := by
    dsimp only [br]
    have hlogZ_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast h.hZ_ge)
    have hosc_nn : 0 ≤ 1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ) := by
      have : (L : ℝ) + R₀ = (R₁ : ℝ) := by dsimp only [R₀]; ring
      rw [this]; positivity
    have hlogQ_nn : 0 ≤ Real.log (Q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q₂ by omega))
    positivity
  have hmain : C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
      (((L : ℝ) / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * br) ≤
      (8 * lx * (X : ℝ) ^ 2) * br := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpref hbr_nn
  have hBsq_nn : 0 ≤ B ^ 2 := sq_nonneg _
  dsimp only [br] at hmain
  rw [mul_add] at hmain
  linarith only [hmain, h4a, h4b, hBsq_nn]

/-- Bound on Term 5 (W^{Err1, diag}) in Range 2. -/
private lemma range2_term_Wd_asymp {A Y₀ X R₁ R₂ Q₁ Q₂ D H : ℕ} {M_sw C_R2 Msw : ℝ}
    (h : BigXData A Y₀ X M_sw C_R2) (b : R2BlockData A Y₀ X R₁ R₂ Q₁ Q₂ D H M_sw C_R2 Msw)
    (hQ_lt : Q₁ < Q₂) :
    let L := R₂ - R₁
    let R₀ : ℝ := (R₁ : ℝ) - (L : ℝ)
    C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
      (((L : ℝ) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
        (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)) ≤
      (1 / 6 : ℝ) * ((X : ℝ) / ((Kparam A X : ℝ) * (Real.log (X : ℝ)) ^ (A + 5 : ℕ))) ^ 2 := by
  intro L R₀
  set K := Kparam A X
  set lx := Real.log (X : ℝ)
  set B := (X : ℝ) / ((K : ℝ) * lx ^ (A + 5 : ℕ))
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by have := b.hD_ge4; omega)
  have hD1D : ((D + 1 : ℕ) : ℝ) / (D : ℝ) ≤ 2 := by rw [div_le_iff₀ hDpos]; exact b.hD1_le
  have hlogQ_nn : 0 ≤ Real.log (Q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q₂ by omega))
  have hosc : 1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ) ≤ 100 * lx ^ (A + 6 : ℕ) * (X : ℝ) ^ (2 / 1000 : ℝ) := by
    calc 1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)
        ≤ 50 * (K : ℝ) * (X : ℝ) ^ (2 / 1000 : ℝ) := b.hosc_le
      _ ≤ 50 * (2 * lx ^ (A + 6 : ℕ)) * (X : ℝ) ^ (2 / 1000 : ℝ) := by gcongr; exact h.hK_hi
      _ = 100 * lx ^ (A + 6 : ℕ) * (X : ℝ) ^ (2 / 1000 : ℝ) := by ring
  have hosc_nn : 0 ≤ 1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ) := by
    have : (L : ℝ) + R₀ = (R₁ : ℝ) := by dsimp only [R₀]; ring
    rw [this]; positivity
  have hrew : C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
        (((L : ℝ) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
          (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)) =
      C_R2 * (((D + 1 : ℕ) : ℝ) / (D : ℝ)) * (L : ℝ) * ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) *
        (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) * (H : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) := by
    field_simp [hDpos.ne']
  have hbound : C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
      (((L : ℝ) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
        (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)) ≤
      1600 * lx ^ (A + 8 : ℕ) * (X : ℝ) ^ (1791 / 1000 : ℝ) := by
    rw [hrew]
    calc C_R2 * (((D + 1 : ℕ) : ℝ) / (D : ℝ)) * (L : ℝ) * ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) *
            (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) * (H : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)
        ≤ lx * 2 * (X : ℝ) ^ (49 / 100 : ℝ) * (2 * (X : ℝ)) *
            (100 * lx ^ (A + 6 : ℕ) * (X : ℝ) ^ (2 / 1000 : ℝ)) * (X : ℝ) ^ (34 / 1000 : ℝ) *
            (2 * (X : ℝ) ^ (265 / 1000 : ℝ)) * (2 * lx) := by
          apply mul_le_mul _ (by linarith only [b.hlogQ2, b.hlx16]) (by linarith only [hlogQ_nn]) (by positivity)
          apply mul_le_mul _ b.hsqrtQ2 (Real.sqrt_nonneg _) (by positivity)
          apply mul_le_mul _ b.hH_le_rpow (Nat.cast_nonneg _) (by positivity)
          apply mul_le_mul _ hosc hosc_nn (by positivity)
          apply mul_le_mul _ b.hLQ_le_2X (by positivity) (by positivity)
          apply mul_le_mul _ b.hL_le_X49 (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul b.hCR2_le hD1D (by positivity) (by linarith only [b.hlx16])
      _ = 1600 * (lx * lx ^ (A + 6 : ℕ) * lx) *
            ((X : ℝ) ^ (49 / 100 : ℝ) * (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (2 / 1000 : ℝ) *
              (X : ℝ) ^ (34 / 1000 : ℝ) * (X : ℝ) ^ (265 / 1000 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 1600 * lx ^ (A + 8 : ℕ) * (X : ℝ) ^ (1791 / 1000 : ℝ) := by
          have hl : lx * lx ^ (A + 6 : ℕ) * lx = lx ^ (A + 8 : ℕ) := by
            rw [← pow_succ', ← pow_succ]
          rw [hl, ← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos]
          norm_num
  have hcr := rpow_crush_Bsq h (c := 1600) (e := 1791 / 1000) (m := A + 8) (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hBsq_nn : 0 ≤ B ^ 2 := sq_nonneg _
  linarith only [hbound, hcr, hBsq_nn]

/-- Bound on Term 6 (W^{Err1, off}) in Range 2 using vaughanMainTerms_asymp. -/
private lemma range2_term_Wo_asymp {A Y₀ X R₁ R₂ Q₁ Q₂ D H : ℕ} {M_sw C_R2 Msw : ℝ}
    (h : BigXData A Y₀ X M_sw C_R2) (b : R2BlockData A Y₀ X R₁ R₂ Q₁ Q₂ D H M_sw C_R2 Msw)
    (hQ_lt : Q₁ < Q₂) :
    let L := R₂ - R₁
    let R₀ : ℝ := (R₁ : ℝ) - (L : ℝ)
    let U := Uparam X
    C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
      (((L : ℝ) / (D : ℝ)) *
        (((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 / (Q₁ : ℝ) +
         (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2 *
           (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
           (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
           vaughanMainTerms Q₂ Q₂ D H U)) ≤
      (1 / 6 : ℝ) * ((X : ℝ) / ((Kparam A X : ℝ) * (Real.log (X : ℝ)) ^ (A + 5 : ℕ))) ^ 2 := by
  intro L R₀ U
  set K := Kparam A X
  set lx := Real.log (X : ℝ)
  set B := (X : ℝ) / ((K : ℝ) * lx ^ (A + 5 : ℕ))
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by have := b.hD_ge4; omega)
  have hR1pos : (0 : ℝ) < (R₁ : ℝ) :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos b.hXpos _)) b.hR1_lo
  have hQ1pos : (0 : ℝ) < (Q₁ : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos b.hXpos _) b.hQ1_ge
  have hD1D : ((D + 1 : ℕ) : ℝ) / (D : ℝ) ≤ 2 := by rw [div_le_iff₀ hDpos]; exact b.hD1_le
  have hpref : C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) * ((L : ℝ) / (D : ℝ)) ≤ 2 * lx * (L : ℝ) ^ 2 := by
    have hrew : C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) * ((L : ℝ) / (D : ℝ)) =
        C_R2 * (((D + 1 : ℕ) : ℝ) / (D : ℝ)) * (L : ℝ) ^ 2 := by field_simp [hDpos.ne']
    rw [hrew]
    calc C_R2 * (((D + 1 : ℕ) : ℝ) / (D : ℝ)) * (L : ℝ) ^ 2
        ≤ (lx * 2) * (L : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul b.hCR2_le hD1D (by positivity) (by linarith only [b.hlx16])) (sq_nonneg _)
      _ = 2 * lx * (L : ℝ) ^ 2 := by ring
  -- Part 6a: off-diagonal strip term.
  have h6a : (2 * lx * (L : ℝ) ^ 2) *
      (((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 / (Q₁ : ℝ)) ≤
      (1 / 18 : ℝ) * B ^ 2 := by
    have hmid : 3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1 ≤ 13 * lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (3 / 100 : ℝ) := by
      have h1 : 3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) ≤ 12 * lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (3 / 100 : ℝ) := by
        rw [div_eq_mul_one_div]
        calc 3 * ((Q₂ - Q₁ : ℕ) : ℝ) * ((1 : ℝ) / (D : ℝ))
            ≤ (3 * (2 * (X : ℝ) ^ (53 / 100 : ℝ))) * (2 * lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left b.hQlen_le_X53 (by norm_num)) b.hinv_D (by positivity) (by positivity)
          _ = 12 * lx ^ (2 * A + 20 : ℕ) * ((X : ℝ) ^ (53 / 100 : ℝ) * (X : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
          _ = 12 * lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (3 / 100 : ℝ) := by rw [← Real.rpow_add b.hXpos]; norm_num
      have h1le : (1 : ℝ) ≤ lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (3 / 100 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [b.hlx16])) (Real.one_le_rpow b.hX1 (by norm_num))
      linarith only [h1, h1le]
    have hH2 : (H : ℝ) ^ 2 ≤ (X : ℝ) ^ (68 / 1000 : ℝ) := by
      calc (H : ℝ) ^ 2 ≤ ((X : ℝ) ^ (34 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) b.hH_le_rpow 2
        _ = (X : ℝ) ^ (68 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ (34 / 1000 : ℝ)) 2, ← Real.rpow_mul b.hXpos.le]; norm_num
    have hinvQ1 : (1 : ℝ) / (Q₁ : ℝ) ≤ (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [div_le_iff₀ hQ1pos]
      calc (1 : ℝ) = (X : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add b.hXpos]; norm_num
        _ ≤ (X : ℝ) ^ (-(1 / 2 : ℝ)) * (Q₁ : ℝ) := mul_le_mul_of_nonneg_left b.hQ1_ge (by positivity)
    have hrew : (2 * lx * (L : ℝ) ^ 2) *
          (((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 / (Q₁ : ℝ)) =
        2 * lx * (L : ℝ) * ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) *
          (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 * ((1 : ℝ) / (Q₁ : ℝ)) := by
      field_simp [hQ1pos.ne']
    rw [hrew]
    calc 2 * lx * (L : ℝ) * ((L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) *
            (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 * ((1 : ℝ) / (Q₁ : ℝ))
        ≤ 2 * lx * (X : ℝ) ^ (49 / 100 : ℝ) * (2 * (X : ℝ)) *
            (13 * lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (3 / 100 : ℝ)) *
            (X : ℝ) ^ (68 / 1000 : ℝ) * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
          apply mul_le_mul _ hinvQ1 (by positivity) (by positivity)
          apply mul_le_mul _ hH2 (sq_nonneg _) (by positivity)
          apply mul_le_mul _ hmid (by positivity) (by positivity)
          apply mul_le_mul _ b.hLQ_le_2X (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left b.hL_le_X49 (by positivity)
      _ = 52 * (lx * lx ^ (2 * A + 20 : ℕ)) *
            ((X : ℝ) ^ (49 / 100 : ℝ) * (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (3 / 100 : ℝ) *
              (X : ℝ) ^ (68 / 1000 : ℝ) * (X : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = 52 * lx ^ (2 * A + 21 : ℕ) * (X : ℝ) ^ (1088 / 1000 : ℝ) := by
          rw [← pow_succ', ← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos,
            ← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos]; norm_num
      _ ≤ (1 / 18 : ℝ) * B ^ 2 :=
          rpow_crush_Bsq h (by norm_num) (by norm_num) (by omega) (by norm_num)
  -- Part 6b: Vaughan exponential sum bound (crucial cancellation of R1^2 and K^2).
  have h6b : (2 * lx * (L : ℝ) ^ 2) *
      ((((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2 *
        (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
        (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
        vaughanMainTerms Q₂ Q₂ D H U) ≤ (1 / 18 : ℝ) * B ^ 2 := by
    have hQD1 : ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1 ≤ 2 * (X : ℝ) / ((R₁ : ℝ) * (D : ℝ)) := by
      have h1 : ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) ≤ (X : ℝ) / ((R₁ : ℝ) * (D : ℝ)) := by
        have hq : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (X : ℝ) / (R₁ : ℝ) :=
          (by exact_mod_cast Nat.sub_le Q₂ Q₁ : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (Q₂ : ℝ)).trans b.hQ2_le_XR1
        have := div_le_div_of_nonneg_right hq hDpos.le
        rwa [div_div] at this
      have h2 : (1 : ℝ) ≤ (X : ℝ) / ((R₁ : ℝ) * (D : ℝ)) := by
        rw [one_le_div (by positivity)]
        calc (R₁ : ℝ) * (D : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul b.hR1_le b.hD_le_half (Nat.cast_nonneg _) (by positivity)
          _ = (X : ℝ) ^ (99 / 100 : ℝ) := by rw [← Real.rpow_add b.hXpos]; norm_num
          _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le b.hX1 (by norm_num)
          _ = (X : ℝ) := Real.rpow_one _
      have h2x : (X : ℝ) / ((R₁ : ℝ) * (D : ℝ)) + (X : ℝ) / ((R₁ : ℝ) * (D : ℝ)) =
          2 * (X : ℝ) / ((R₁ : ℝ) * (D : ℝ)) := by ring
      linarith only [h1, h2, h2x]
    have hLQD : (L : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ≤ 4 * (X : ℝ) / ((K : ℝ) * (D : ℝ)) := by
      calc (L : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1)
          ≤ (2 * (R₁ : ℝ) / (K : ℝ)) * (2 * (X : ℝ) / ((R₁ : ℝ) * (D : ℝ))) :=
            mul_le_mul b.hL_le_XR1 hQD1 (by positivity) (by positivity)
        _ = 4 * (X : ℝ) / ((K : ℝ) * (D : ℝ)) := by field_simp [hR1pos.ne', b.hK_pos.ne', hDpos.ne']; ring
    have hLQD2 : (L : ℝ) ^ 2 * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2 ≤
        64 * lx ^ (4 * A + 40 : ℕ) * (X : ℝ) / (K : ℝ) ^ 2 := by
      have hinvD2 : (1 : ℝ) / (D : ℝ) ^ 2 ≤ 4 * lx ^ (4 * A + 40 : ℕ) * (X : ℝ) ^ (-1 : ℝ) := by
        have hsq := pow_le_pow_left₀ (by positivity) b.hinv_D 2
        rw [div_pow, one_pow] at hsq
        refine hsq.trans_eq ?_
        dsimp only [lx]
        rw [mul_pow, mul_pow, ← pow_mul, show (2 * A + 20) * 2 = 4 * A + 40 by omega,
          ← Real.rpow_natCast ((X : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul b.hXpos.le]
        norm_num
      calc (L : ℝ) ^ 2 * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2
          = ((L : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1)) ^ 2 := (mul_pow _ _ _).symm
        _ ≤ (4 * (X : ℝ) / ((K : ℝ) * (D : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) hLQD 2
        _ = (16 * (X : ℝ) ^ 2 / (K : ℝ) ^ 2) * ((1 : ℝ) / (D : ℝ) ^ 2) := by field_simp [b.hK_pos.ne', hDpos.ne']; ring
        _ ≤ (16 * (X : ℝ) ^ 2 / (K : ℝ) ^ 2) * (4 * lx ^ (4 * A + 40 : ℕ) * (X : ℝ) ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hinvD2 (by positivity)
        _ = 64 * lx ^ (4 * A + 40 : ℕ) * ((X : ℝ) ^ (2 : ℝ) * (X : ℝ) ^ (-1 : ℝ)) / (K : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast (X : ℝ) 2]; norm_num; ring
        _ = 64 * lx ^ (4 * A + 40 : ℕ) * (X : ℝ) / (K : ℝ) ^ 2 := by
            rw [← Real.rpow_add b.hXpos]; norm_num
    have hosc2 : (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 ≤ 2500 * (K : ℝ) ^ 2 * (X : ℝ) ^ (4 / 1000 : ℝ) := by
      have hosc_nn : 0 ≤ 1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ) := by
        have : (L : ℝ) + R₀ = (R₁ : ℝ) := by dsimp only [R₀]; ring
        rw [this]; positivity
      calc (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2
          ≤ (50 * (K : ℝ) * (X : ℝ) ^ (2 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ hosc_nn b.hosc_le 2
        _ = 2500 * (K : ℝ) ^ 2 * (X : ℝ) ^ (4 / 1000 : ℝ) := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (2 / 1000 : ℝ)) 2,
              ← Real.rpow_mul b.hXpos.le]; norm_num
    have hQ2_p : (Q₂ : ℝ) ^ (1 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) b.hQ2_le_X (by norm_num)
    have hlog4 : (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 ≤ 81 * lx ^ 4 := by
      have hlogQ_nn : 0 ≤ Real.log (Q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q₂ by omega))
      calc (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 ≤ (3 * lx) ^ 4 :=
            pow_le_pow_left₀ (by linarith only [hlogQ_nn]) (by linarith only [b.hlogQ2, b.hlx16]) 4
        _ = 81 * lx ^ 4 := by ring
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by have := h.hK_ge; omega)
    have hvaugh : vaughanMainTerms Q₂ Q₂ D H U ≤ 20000 * lx ^ (2 * A + 12 : ℕ) * (X : ℝ) ^ (987 / 1000 : ℝ) := by
      have hv1 := vaughanMainTerms_asymp b.hX1 hK1 b.hR1_lo b.hQ2_le_XR1 b.hD_le_half b.hH_le_48 h.hU_lo h.hU_hi
      have hK2 : (K : ℝ) ^ 2 ≤ 4 * lx ^ (2 * A + 12 : ℕ) := by
        calc (K : ℝ) ^ 2 ≤ (2 * lx ^ (A + 6 : ℕ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h.hK_hi 2
          _ = 4 * lx ^ (2 * A + 12 : ℕ) := by rw [mul_pow, ← pow_mul, show (A + 6) * 2 = 2 * A + 12 by omega]; norm_num
      calc vaughanMainTerms Q₂ Q₂ D H U
          ≤ 5000 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) := hv1
        _ ≤ 5000 * (4 * lx ^ (2 * A + 12 : ℕ)) * (X : ℝ) ^ (987 / 1000 : ℝ) := by gcongr
        _ = 20000 * lx ^ (2 * A + 12 : ℕ) * (X : ℝ) ^ (987 / 1000 : ℝ) := by ring
    have hvm_nn := vaughanMainTerms_nonneg Q₂ Q₂ D H U
    have hrew : (2 * lx * (L : ℝ) ^ 2) *
          ((((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2 *
            (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
            (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
            vaughanMainTerms Q₂ Q₂ D H U) =
        2 * lx * ((L : ℝ) ^ 2 * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2) *
          (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
          (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
          vaughanMainTerms Q₂ Q₂ D H U := by ring
    rw [hrew]
    calc 2 * lx * ((L : ℝ) ^ 2 * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2) *
            (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
            (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
            vaughanMainTerms Q₂ Q₂ D H U
        ≤ 2 * lx * (64 * lx ^ (4 * A + 40 : ℕ) * (X : ℝ) / (K : ℝ) ^ 2) *
            (2500 * (K : ℝ) ^ 2 * (X : ℝ) ^ (4 / 1000 : ℝ)) *
            (X : ℝ) ^ (1 / 1000 : ℝ) * (81 * lx ^ 4) *
            (20000 * lx ^ (2 * A + 12 : ℕ) * (X : ℝ) ^ (987 / 1000 : ℝ)) := by
          apply mul_le_mul _ hvaugh hvm_nn (by positivity)
          apply mul_le_mul _ hlog4 (by positivity) (by positivity)
          apply mul_le_mul _ hQ2_p (by positivity) (by positivity)
          apply mul_le_mul _ hosc2 (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hLQD2 (by positivity)
      _ = 518400000000 * (lx * lx ^ (4 * A + 40 : ℕ) * lx ^ 4 * lx ^ (2 * A + 12 : ℕ)) *
            ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (4 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (987 / 1000 : ℝ)) := by
          rw [Real.rpow_one]; field_simp [b.hK_pos.ne']; ring
      _ = 518400000000 * lx ^ (6 * A + 57 : ℕ) * (X : ℝ) ^ (1992 / 1000 : ℝ) := by
          have hl : lx * lx ^ (4 * A + 40 : ℕ) * lx ^ 4 * lx ^ (2 * A + 12 : ℕ) = lx ^ (6 * A + 57 : ℕ) := by
            rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; omega
          rw [hl, ← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos, ← Real.rpow_add b.hXpos]; norm_num
      _ ≤ (1 / 18 : ℝ) * B ^ 2 :=
          rpow_crush_Bsq h (by norm_num) (by norm_num) (by omega) (by norm_num)
  set br := ((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 / (Q₁ : ℝ) +
      (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2 *
        (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
        (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
        vaughanMainTerms Q₂ Q₂ D H U
  have hbr_nn : 0 ≤ br := by
    dsimp only [br]
    have hvm_nn := vaughanMainTerms_nonneg Q₂ Q₂ D H U
    positivity
  have hmain : C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) * (((L : ℝ) / (D : ℝ)) * br) ≤
      (2 * lx * (L : ℝ) ^ 2) * br := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpref hbr_nn
  have hBsq_nn : 0 ≤ B ^ 2 := sq_nonneg _
  dsimp only [br] at hmain
  rw [mul_add] at hmain
  linarith only [hmain, h6a, h6b, hBsq_nn]

/-- Per-rectangle dyadic Range 2 bound for D in [D0, sqrt(X)] and large X. -/
lemma rect_range2_dyadic_asymp {A Y₀ X R₁ R₂ Q₁ Q₂ D : ℕ} {M_sw C_R2 : ℝ}
    (h : BigXData A Y₀ X M_sw C_R2) (hMsw_pos : 0 < M_sw) (hCR2_pos : 0 < C_R2)
    (hR2_bound : ∀ (R₁ R₂ Q₁ Q₂ D F₀ H U Z : ℕ) (Msw : ℝ),
      4 ≤ D → R₁ < R₂ → 2 * (R₂ - R₁) ≤ R₁ →
      Q₁ < Q₂ → Q₂ < 2 * Q₁ →
      2 ≤ F₀ → 2 * F₀ ≤ D → 4 * D < Q₁ →
      1 ≤ H → 2 ≤ U → 1 ≤ Z →
      U * U < Q₁ → 2 * H < Q₁ → 2 * Z < Q₁ → H ≤ Q₁ →
      let Kmax := 3 * (Q₂ - Q₁) / D + 1
      Kmax < Q₁ → 2 * H * Kmax < Q₁ →
      (H : ℝ) * (Kmax : ℝ) ^ 2 * (D : ℝ) ≤ (Q₁ : ℝ) ^ 3 →
      0 ≤ Msw →
      (∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
        2 ≤ f → f ≤ F₀ → χ.IsPrimitive →
        ‖∑ q ∈ (Finset.Ioc Q₁ Q₂).filter Nat.Prime, χ (q : ZMod f)‖ ≤ Msw) →
      let L := R₂ - R₁
      let R₀ : ℝ := (R₁ : ℝ) - (L : ℝ)
      (∑ d ∈ (Finset.Icc D (2 * D)).filter (fun d => Odd d ∧ Squarefree d),
        |disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d|) ^ 2 ≤
        C_R2 * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
          ((L : ℝ) * (2 * Real.log ((4 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((4 * D : ℕ) : ℝ) + 1) *
             (((F₀ : ℝ) / ((D / 2 : ℕ) : ℝ)) * Msw ^ 2 +
               ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) *
                 (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (((D / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                   8 * ((Q₂ - Q₁ : ℕ) : ℝ))) +
           ((Q₂ - Q₁ : ℕ) : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1) + (D : ℝ)) *
             (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 +
           (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (H : ℝ) *
             (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) *
             (H : ℝ) ^ (1 / 5000 : ℝ) / ((D : ℝ) ^ 2) +
           ((L : ℝ) / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 *
             (((Real.log (Z : ℝ) + 1) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
                 (H : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) +
              (H : ℝ) * ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
                 ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ))) +
           ((L : ℝ) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
             (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) +
           ((L : ℝ) / (D : ℝ)) *
             (((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 / (Q₁ : ℝ) +
              (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2 *
                (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
                (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
                vaughanMainTerms Q₂ Q₂ D H U)))
    (hsw_global : ∀ (Y₁ Y₂ q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      Y₀ ≤ Y₁ → Y₁ ≤ Y₂ → Y₂ ≤ 2 * Y₁ →
      2 ≤ q → (q : ℝ) ≤ (Real.log (Y₂ : ℝ)) ^ ((2 * A + 35 : ℕ) : ℝ) → χ.IsPrimitive →
      ‖∑ p ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, χ (p : ZMod q)‖ ≤
        M_sw * (Y₂ : ℝ) / (Real.log (Y₂ : ℝ)) ^ ((4 * A + 60 : ℕ) : ℝ))
    (hR1_lo : rMin X - 1 ≤ R₁) (hR_lt : R₁ < R₂) (hR2_hi : R₂ ≤ rMax X)
    (hL_lo : R₁ / (12 * Kparam A X) ≤ R₂ - R₁)
    (hL_hi : R₂ - R₁ ≤ 2 * R₁ / Kparam A X)
    (h2L_le : 2 * (R₂ - R₁) ≤ R₁)
    (hQ1_lo : X / (2 * R₁) ≤ Q₁) (hQ_lt : Q₁ < Q₂) (hQ2_hi : Q₂ ≤ X / R₂) (hQ2_lt : Q₂ < 2 * Q₁)
    (hD_lo : D0param A X ≤ D) (hD_hi : D ≤ Nat.sqrt X) :
    ∑ d ∈ (Finset.Icc D (2 * D)).filter (fun d => Odd d ∧ Squarefree d),
        |disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d| ≤
      (X : ℝ) / ((Kparam A X : ℝ) * (Real.log (X : ℝ)) ^ (A + 5 : ℕ)) := by
  set K := Kparam A X
  set D₀ := D0param A X
  set F₀ := F0param A X
  set U := Uparam X
  set Z := Zparam X
  set L := R₂ - R₁
  set lx := Real.log (X : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by have := h.hX64; omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by have := h.hX64; omega)
  have hlx16 : 16 ≤ lx := h.hlog16
  have hlx_pos : 0 < lx := by linarith only [hlx16]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by have := h.hK_ge; omega)
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hD_ge4 : 4 ≤ D := h.hD0_ge.trans hD_lo
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hCR2_le : C_R2 ≤ lx := by
    have h1 : C_R2 ≤ max 1 (max M_sw C_R2) := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : max 1 (max M_sw C_R2) * 1000000 ≤ lx := h.hconst
    have h3 : (0 : ℝ) ≤ max 1 (max M_sw C_R2) := by positivity
    linarith only [h1, h2, h3]
  have hMsw_const : M_sw ≤ lx := by
    have h1 : M_sw ≤ max 1 (max M_sw C_R2) := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : max 1 (max M_sw C_R2) * 1000000 ≤ lx := h.hconst
    have h3 : (0 : ℝ) ≤ max 1 (max M_sw C_R2) := by positivity
    linarith only [h1, h2, h3]
  have hR1_loR : (1 / 2 : ℝ) * (X : ℝ) ^ (47 / 100 : ℝ) ≤ (R₁ : ℝ) :=
    h.hrMin_sub_lo.trans (by exact_mod_cast hR1_lo)
  have hR1_leR : (R₁ : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) :=
    (by exact_mod_cast (le_trans hR_lt.le hR2_hi) : (R₁ : ℝ) ≤ (rMax X : ℝ)).trans h.hrMax_hi
  have hR1_pos : (0 : ℝ) < (R₁ : ℝ) := lt_of_lt_of_le (by positivity) hR1_loR
  have hR1_posN : 0 < R₁ := by exact_mod_cast hR1_pos
  have hQ1_ge_qLo : X / (2 * rMax X) ≤ Q₁ :=
    (Nat.div_le_div_left (Nat.mul_le_mul_left 2 (le_trans hR_lt.le hR2_hi)) (by omega)).trans hQ1_lo
  have hQ1_ge : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (Q₁ : ℝ) := h.hsqrt_le_qLo.trans (by exact_mod_cast hQ1_ge_qLo)
  have hQ2_ge : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (Q₂ : ℝ) := hQ1_ge.trans (by exact_mod_cast hQ_lt.le)
  have hQ2_le_XR1 : (Q₂ : ℝ) ≤ (X : ℝ) / (R₁ : ℝ) := by
    have h1 : Q₂ ≤ X / R₁ := hQ2_hi.trans (Nat.div_le_div_left hR_lt.le hR1_posN)
    rw [le_div_iff₀ hR1_pos]
    exact_mod_cast (Nat.mul_le_mul_right R₁ h1).trans (by rw [mul_comm]; exact Nat.mul_div_le X R₁)
  have hQ2_le_X : (Q₂ : ℝ) ≤ (X : ℝ) :=
    hQ2_le_XR1.trans (div_le_self hXpos.le (by exact_mod_cast hR1_posN))
  have hinv_R1 : (1 : ℝ) / (R₁ : ℝ) ≤ 2 * (X : ℝ) ^ (-(47 / 100 : ℝ)) := by
    rw [div_le_iff₀ hR1_pos]
    calc (1 : ℝ) = 2 * (X : ℝ) ^ (-(47 / 100 : ℝ)) * ((1 / 2 : ℝ) * (X : ℝ) ^ (47 / 100 : ℝ)) := by
          have : (X : ℝ) ^ (-(47 / 100 : ℝ)) * (X : ℝ) ^ (47 / 100 : ℝ) = 1 := by rw [← Real.rpow_add hXpos]; norm_num
          linarith only [this]
      _ ≤ 2 * (X : ℝ) ^ (-(47 / 100 : ℝ)) * (R₁ : ℝ) := mul_le_mul_of_nonneg_left hR1_loR (by positivity)
  have hQ2_rpow : (Q₂ : ℝ) ≤ 2 * (X : ℝ) ^ (53 / 100 : ℝ) := by
    calc (Q₂ : ℝ) ≤ (X : ℝ) * ((1 : ℝ) / (R₁ : ℝ)) := by rw [← div_eq_mul_one_div]; exact hQ2_le_XR1
      _ ≤ (X : ℝ) * (2 * (X : ℝ) ^ (-(47 / 100 : ℝ))) := mul_le_mul_of_nonneg_left hinv_R1 hXpos.le
      _ = 2 * ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-(47 / 100 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = 2 * (X : ℝ) ^ (53 / 100 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
  have hQlen_le_X53 : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ (53 / 100 : ℝ) :=
    (by exact_mod_cast Nat.sub_le Q₂ Q₁ : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (Q₂ : ℝ)).trans hQ2_rpow
  have hL_le_XR1 : (L : ℝ) ≤ 2 * (R₁ : ℝ) / (K : ℝ) := by
    have h1 : (L : ℝ) ≤ ((2 * R₁ / K : ℕ) : ℝ) := by exact_mod_cast hL_hi
    refine h1.trans ?_
    rw [le_div_iff₀ hK_pos]; exact_mod_cast Nat.div_mul_le_self (2 * R₁) K
  have hL_le_X49 : (L : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) :=
    (by exact_mod_cast (Nat.sub_le R₂ R₁).trans hR2_hi : (L : ℝ) ≤ (rMax X : ℝ)).trans h.hrMax_hi
  have hL_ge_R1 : (R₁ : ℝ) / (24 * (K : ℝ)) ≤ (L : ℝ) := by
    have h12K_le : 12 * K ≤ R₁ := by have := h.h24K_rMin; have := h.hK_ge; omega
    set q := R₁ / (12 * K)
    have hq1 : 1 ≤ q := Nat.div_pos h12K_le (by have := h.hK_ge; omega)
    have hR1_lt : R₁ < (12 * K) * (q + 1) := Nat.lt_mul_div_succ R₁ (by have := h.hK_ge; omega)
    have hR1_le24 : R₁ ≤ 24 * K * L := by
      calc R₁ ≤ (12 * K) * (q + 1) := hR1_lt.le
        _ ≤ (12 * K) * (2 * q) := Nat.mul_le_mul_left _ (by omega)
        _ = 24 * K * q := by ring
        _ ≤ 24 * K * L := Nat.mul_le_mul_left _ hL_lo
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hR1_le24.trans_eq (by ring)
  have hLQ_le : (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ 2 * (X : ℝ) / (K : ℝ) := by
    have hQlen_XR1 : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (X : ℝ) / (R₁ : ℝ) :=
      (by exact_mod_cast Nat.sub_le Q₂ Q₁ : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (Q₂ : ℝ)).trans hQ2_le_XR1
    calc (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (2 * (R₁ : ℝ) / (K : ℝ)) * ((X : ℝ) / (R₁ : ℝ)) :=
          mul_le_mul hL_le_XR1 hQlen_XR1 (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (X : ℝ) / (K : ℝ) := by field_simp [hR1_pos.ne', hK_pos.ne']
  have hLQ_le_2X : (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ 2 * (X : ℝ) :=
    hLQ_le.trans (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ K by have := h.hK_ge; omega)))
  have hD_le_half : (D : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : (D : ℝ) ^ 2 ≤ (X : ℝ) := by
      rw [sq]
      exact_mod_cast (Nat.mul_le_mul hD_hi hD_hi).trans (Nat.sqrt_le X)
    exact (Real.le_sqrt (Nat.cast_nonneg _) hXpos.le).mpr hsq
  have hD_ge_lo : (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) / lx ^ (2 * A + 20 : ℕ)) ≤ (D : ℝ) :=
    h.hD0_lo.trans (by exact_mod_cast hD_lo)
  have hinv_D : (1 : ℝ) / (D : ℝ) ≤ 2 * lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [div_le_iff₀ hDpos]
    calc (1 : ℝ) = 2 * lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) / lx ^ (2 * A + 20 : ℕ))) := by
          have : (X : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) = 1 := by rw [← Real.rpow_add hXpos]; norm_num
          have hne : lx ^ (2 * A + 20 : ℕ) ≠ 0 := by positivity
          field_simp [hne]; linarith only [this]
      _ ≤ 2 * lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (-(1 / 2 : ℝ)) * (D : ℝ) :=
          mul_le_mul_of_nonneg_left hD_ge_lo (by positivity)
  have h4D_lt_Q1 : 4 * D < Q₁ :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 4 hD_hi) (lt_of_lt_of_le h.h4sqrt_lt_qLo hQ1_ge_qLo)
  have h4D_le_X : 4 * D ≤ X := (h4D_lt_Q1.le.trans hQ_lt.le).trans (by exact_mod_cast hQ2_le_X)
  have h3D_le_X : 3 * D ≤ X := by omega
  have hlog4D : Real.log ((4 * D : ℕ) : ℝ) ≤ lx :=
    Real.log_le_log (by exact_mod_cast (show 0 < 4 * D by omega)) (by exact_mod_cast h4D_le_X)
  have hlog3D : Real.log ((3 * D : ℕ) : ℝ) ≤ lx :=
    Real.log_le_log (by exact_mod_cast (show 0 < 3 * D by omega)) (by exact_mod_cast h3D_le_X)
  have hlog2_4D : ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) ≤ 3 * lx := by
    have h1 := log2_le_two_log (4 * D) (by omega)
    rw [Nat.cast_add, Nat.cast_one]; linarith only [h1, hlog4D, hlx16]
  have hD1_le : ((D + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast (show D + 1 ≤ 2 * D by omega)
  have hD1_div_half : ((D + 1 : ℕ) : ℝ) / ((D / 2 : ℕ) : ℝ) ≤ 4 := by
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < D / 2 by omega))]
    exact_mod_cast (show D + 1 ≤ 4 * (D / 2) by omega)
  -- Choose H = ceil((D / L) * X^(1/500)).
  let H : ℕ := Nat.ceil (((D : ℝ) / (L : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ))
  have hDL_ge1 : (1 : ℝ) ≤ ((D : ℝ) / (L : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ) := by
    have hcr : lx ^ (2 * A + 20 : ℕ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) :=
      (pow_le_pow_right₀ (by linarith only [hlx16]) (by omega)).trans h.hlog_crush
    have hinvL : (1 : ℝ) / (L : ℝ) ≥ (X : ℝ) ^ (-(49 / 100 : ℝ)) := by
      rw [ge_iff_le, le_div_iff₀ hL_posR]
      calc (X : ℝ) ^ (-(49 / 100 : ℝ)) * (L : ℝ) ≤ (X : ℝ) ^ (-(49 / 100 : ℝ)) * (X : ℝ) ^ (49 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left hL_le_X49 (by positivity)
        _ = 1 := by rw [← Real.rpow_add hXpos]; norm_num
    have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) := by linarith only [h.hX_pow]
    have hD_low : (X : ℝ) ^ (498 / 1000 : ℝ) ≤ (D : ℝ) := by
      have h1 : (X : ℝ) ^ (498 / 1000 : ℝ) * (2 * lx ^ (2 * A + 20 : ℕ)) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
        calc (X : ℝ) ^ (498 / 1000 : ℝ) * (2 * lx ^ (2 * A + 20 : ℕ))
            ≤ (X : ℝ) ^ (498 / 1000 : ℝ) * ((X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h2 hcr (by positivity) (by positivity)) (by positivity)
          _ = (X : ℝ) ^ (1 / 2 : ℝ) := by rw [← mul_assoc, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
      have h2' : (X : ℝ) ^ (498 / 1000 : ℝ) ≤ (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) / lx ^ (2 * A + 20 : ℕ)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith only [h1]
      exact h2'.trans hD_ge_lo
    calc (1 : ℝ) = (X : ℝ) ^ (498 / 1000 : ℝ) * (X : ℝ) ^ (-(49 / 100 : ℝ)) * (X : ℝ) ^ (-(8 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
      _ ≤ (X : ℝ) ^ (498 / 1000 : ℝ) * (X : ℝ) ^ (-(49 / 100 : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by positivity)
      _ ≤ ((D : ℝ) * ((1 : ℝ) / (L : ℝ))) * (X : ℝ) ^ (1 / 500 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hD_low hinvL (by positivity) (by positivity)) (by positivity)
      _ = ((D : ℝ) / (L : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ) := by rw [← div_eq_mul_one_div]
  have hH_ge_DL : ((D : ℝ) / (L : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ) ≤ (H : ℝ) := Nat.le_ceil _
  have hH_pos : 1 ≤ H := by exact_mod_cast (hDL_ge1.trans hH_ge_DL)
  have hH_le_2DL : (H : ℝ) ≤ 2 * (((D : ℝ) / (L : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ ((D : ℝ) / (L : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ))
    linarith only [hlt, hDL_ge1]
  have hH_le_48 : (H : ℝ) ≤ 48 * (K : ℝ) * ((D : ℝ) / (R₁ : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ) := by
    have hinvL : (1 : ℝ) / (L : ℝ) ≤ 24 * (K : ℝ) / (R₁ : ℝ) := by
      rw [div_le_div_iff₀ hL_posR hR1_pos, one_mul]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 24 * (K : ℝ))).mp hL_ge_R1
      linarith only [this]
    calc (H : ℝ) ≤ 2 * ((D : ℝ) * ((1 : ℝ) / (L : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ)) := by
          rw [← div_eq_mul_one_div]; exact hH_le_2DL
      _ ≤ 2 * ((D : ℝ) * (24 * (K : ℝ) / (R₁ : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ)) := by gcongr
      _ = 48 * (K : ℝ) * ((D : ℝ) / (R₁ : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ) := by ring
  have hH_le_rpow : (H : ℝ) ≤ (X : ℝ) ^ (34 / 1000 : ℝ) := by
    have h96K : 96 * (K : ℝ) ≤ (X : ℝ) ^ (1 / 500 : ℝ) := by
      have hcr : lx ^ (A + 6 : ℕ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) :=
        (pow_le_pow_right₀ (by linarith only [hlx16]) (by omega)).trans h.hlog_crush
      calc 96 * (K : ℝ) ≤ 96 * (2 * lx ^ (A + 6 : ℕ)) := mul_le_mul_of_nonneg_left h.hK_hi (by norm_num)
        _ = 192 * lx ^ (A + 6 : ℕ) := by ring
        _ ≤ (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) :=
            mul_le_mul (by linarith only [h.hX_pow]) hcr (by positivity) (by positivity)
        _ = (X : ℝ) ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    calc (H : ℝ) ≤ 48 * (K : ℝ) * ((D : ℝ) * ((1 : ℝ) / (R₁ : ℝ))) * (X : ℝ) ^ (1 / 500 : ℝ) := by
          rw [← div_eq_mul_one_div]; exact hH_le_48
      _ ≤ 48 * (K : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) * (2 * (X : ℝ) ^ (-(47 / 100 : ℝ)))) * (X : ℝ) ^ (1 / 500 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul hD_le_half hinv_R1 (by positivity) (by positivity)) (by positivity)
      _ = (96 * (K : ℝ)) * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-(47 / 100 : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ)) := by ring
      _ ≤ (X : ℝ) ^ (1 / 500 : ℝ) * (X : ℝ) ^ (32 / 1000 : ℝ) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
          exact mul_le_mul_of_nonneg_right h96K (by positivity)
      _ = (X : ℝ) ^ (34 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
  have hosc_le : 1 + (H : ℝ) * ((L : ℝ) + ((R₁ : ℝ) - (L : ℝ))) / (D : ℝ) ≤
      50 * (K : ℝ) * (X : ℝ) ^ (2 / 1000 : ℝ) := by
    have hsum : (L : ℝ) + ((R₁ : ℝ) - (L : ℝ)) = (R₁ : ℝ) := by ring
    rw [hsum]
    have h1 : (H : ℝ) * (R₁ : ℝ) / (D : ℝ) ≤ 48 * (K : ℝ) * (X : ℝ) ^ (2 / 1000 : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right hH_le_48 (by positivity : (0 : ℝ) ≤ (R₁ : ℝ) / (D : ℝ))
      have hL : (H : ℝ) * ((R₁ : ℝ) / (D : ℝ)) = (H : ℝ) * (R₁ : ℝ) / (D : ℝ) := by ring
      have hR : 48 * (K : ℝ) * ((D : ℝ) / (R₁ : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ) * ((R₁ : ℝ) / (D : ℝ)) =
          48 * (K : ℝ) * (X : ℝ) ^ (2 / 1000 : ℝ) := by
        have : (1 / 500 : ℝ) = 2 / 1000 := by norm_num
        rw [this]; field_simp [hDpos.ne', hR1_pos.ne']
      linarith only [h2, hL, hR]
    have h2 : (1 : ℝ) ≤ (K : ℝ) * (X : ℝ) ^ (2 / 1000 : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ K by have := h.hK_ge; omega))
        (Real.one_le_rpow hX1 (by norm_num))
    linarith only [h1, h2]
  -- Bound Kmax and verify remaining hypotheses of range2_rect_dyadic_bound.
  let Kmax : ℕ := 3 * (Q₂ - Q₁) / D + 1
  have hKmax_rpow : (Kmax : ℝ) ≤ (X : ℝ) ^ (32 / 1000 : ℝ) := by
    have hdiv : ((3 * (Q₂ - Q₁) / D : ℕ) : ℝ) ≤ 3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hDpos]; exact_mod_cast Nat.div_mul_le_self (3 * (Q₂ - Q₁)) D
    have h1 : 3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) ≤ 12 * lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (3 / 100 : ℝ) := by
      rw [div_eq_mul_one_div]
      calc 3 * ((Q₂ - Q₁ : ℕ) : ℝ) * ((1 : ℝ) / (D : ℝ))
          ≤ (3 * (2 * (X : ℝ) ^ (53 / 100 : ℝ))) * (2 * lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hQlen_le_X53 (by norm_num)) hinv_D (by positivity) (by positivity)
        _ = 12 * lx ^ (2 * A + 20 : ℕ) * ((X : ℝ) ^ (53 / 100 : ℝ) * (X : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = 12 * lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (3 / 100 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    have h1le : (1 : ℝ) ≤ lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (3 / 100 : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hlx16])) (Real.one_le_rpow hX1 (by norm_num))
    have h13 : 13 * lx ^ (2 * A + 20 : ℕ) ≤ (X : ℝ) ^ (2 / 1000 : ℝ) := by
      have hcr : lx ^ (2 * A + 20 : ℕ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) :=
        (pow_le_pow_right₀ (by linarith only [hlx16]) (by omega)).trans h.hlog_crush
      calc 13 * lx ^ (2 * A + 20 : ℕ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) :=
            mul_le_mul (by linarith only [h.hX_pow]) hcr (by positivity) (by positivity)
        _ = (X : ℝ) ^ (2 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    have hKmax_cast : (Kmax : ℝ) = ((3 * (Q₂ - Q₁) / D : ℕ) : ℝ) + 1 := by dsimp only [Kmax]; push_cast; rfl
    calc (Kmax : ℝ) ≤ 13 * lx ^ (2 * A + 20 : ℕ) * (X : ℝ) ^ (3 / 100 : ℝ) := by linarith only [hKmax_cast, hdiv, h1, h1le]
      _ ≤ (X : ℝ) ^ (2 / 1000 : ℝ) * (X : ℝ) ^ (3 / 100 : ℝ) := mul_le_mul_of_nonneg_right h13 (by positivity)
      _ = (X : ℝ) ^ (32 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
  have h2H_lt_Q1 : 2 * H < Q₁ := by
    have hR : ((2 * H : ℕ) : ℝ) < (Q₁ : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have h2lt : (2 : ℝ) < (X : ℝ) ^ (1 / 1000 : ℝ) := by linarith only [h.hX_pow]
      calc 2 * (H : ℝ) ≤ 2 * (X : ℝ) ^ (34 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hH_le_rpow (by norm_num)
        _ < (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (34 / 1000 : ℝ) := mul_lt_mul_of_pos_right h2lt (by positivity)
        _ = (X : ℝ) ^ (35 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ ≤ (Q₁ : ℝ) := hQ1_ge
    exact_mod_cast hR
  have hKmax_lt_Q1 : Kmax < Q₁ := by
    have hR : (Kmax : ℝ) < (Q₁ : ℝ) := by
      have h2lt : (1 : ℝ) < (X : ℝ) ^ (1 / 1000 : ℝ) := by linarith only [h.hX_pow]
      calc (Kmax : ℝ) ≤ (X : ℝ) ^ (32 / 1000 : ℝ) := hKmax_rpow
        _ < (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (32 / 1000 : ℝ) := by
            have := mul_lt_mul_of_pos_right h2lt (Real.rpow_pos_of_pos hXpos (32 / 1000 : ℝ))
            linarith only [this]
        _ = (X : ℝ) ^ (33 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ ≤ (Q₁ : ℝ) := hQ1_ge
    exact_mod_cast hR
  have h2HK_lt_Q1 : 2 * H * Kmax < Q₁ := by
    have hR : ((2 * H * Kmax : ℕ) : ℝ) < (Q₁ : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      have h2lt : (2 : ℝ) < (X : ℝ) ^ (1 / 1000 : ℝ) := by linarith only [h.hX_pow]
      calc 2 * (H : ℝ) * (Kmax : ℝ)
          ≤ 2 * (X : ℝ) ^ (34 / 1000 : ℝ) * (X : ℝ) ^ (32 / 1000 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hH_le_rpow (by norm_num)) hKmax_rpow (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (X : ℝ) ^ (66 / 1000 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hXpos]; norm_num
        _ < (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (66 / 1000 : ℝ) := mul_lt_mul_of_pos_right h2lt (by positivity)
        _ = (X : ℝ) ^ (67 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ ≤ (Q₁ : ℝ) := hQ1_ge
    exact_mod_cast hR
  have hvar_Q1 : (H : ℝ) * (Kmax : ℝ) ^ 2 * (D : ℝ) ≤ (Q₁ : ℝ) ^ 3 := by
    have hK2 : (Kmax : ℝ) ^ 2 ≤ (X : ℝ) ^ (64 / 1000 : ℝ) := by
      calc (Kmax : ℝ) ^ 2 ≤ ((X : ℝ) ^ (32 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hKmax_rpow 2
        _ = (X : ℝ) ^ (64 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ (32 / 1000 : ℝ)) 2, ← Real.rpow_mul hXpos.le]; norm_num
    calc (H : ℝ) * (Kmax : ℝ) ^ 2 * (D : ℝ)
        ≤ (X : ℝ) ^ (34 / 1000 : ℝ) * (X : ℝ) ^ (64 / 1000 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul (mul_le_mul hH_le_rpow hK2 (sq_nonneg _) (by positivity)) hD_le_half (Nat.cast_nonneg _) (by positivity)
      _ = (X : ℝ) ^ (598 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
      _ ≤ (X : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 3 := by
          rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hXpos.le]; norm_num
      _ ≤ (Q₁ : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hQ1_ge 3
  -- Siegel-Walfisz bound on (Q1, Q2].
  let Msw : ℝ := M_sw * (Q₂ : ℝ) / (Real.log (Q₂ : ℝ)) ^ ((4 * A + 60 : ℕ) : ℝ)
  have hlogQ2_ge : (1 / 2 : ℝ) * lx ≤ Real.log (Q₂ : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hQ2_ge
    rw [Real.log_rpow hXpos] at h1; exact h1
  have hlogQ2_pos : 0 < Real.log (Q₂ : ℝ) := by linarith only [hlogQ2_ge, hlx16]
  have hsw_rect : ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
      2 ≤ f → f ≤ F₀ → χ.IsPrimitive →
      ‖∑ q ∈ (Finset.Ioc Q₁ Q₂).filter Nat.Prime, χ (q : ZMod f)‖ ≤ Msw := by
    intro f _ χ hf2 hfF hprim
    have hf_le : (f : ℝ) ≤ (Real.log (Q₂ : ℝ)) ^ ((2 * A + 35 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact (by exact_mod_cast hfF : (f : ℝ) ≤ (F₀ : ℝ)).trans
        (h.hF0_sw.trans (pow_le_pow_left₀ (by positivity) hlogQ2_ge (2 * A + 35)))
    exact hsw_global Q₁ Q₂ f χ (le_trans h.hY0_le_qLo hQ1_ge_qLo) hQ_lt.le hQ2_lt.le hf2 hf_le hprim
  have hL_Msw : (L : ℝ) * Msw ≤ 2 * (X : ℝ) / ((K : ℝ) * lx ^ (4 * A + 58 : ℕ)) := by
    have hden_ge : lx ^ (4 * A + 59 : ℕ) ≤ (Real.log (Q₂ : ℝ)) ^ (4 * A + 60 : ℕ) := by
      have h1 : lx ^ (4 * A + 59 : ℕ) * (2 : ℝ) ^ (4 * A + 60 : ℕ) ≤ lx ^ (4 * A + 60 : ℕ) := by
        calc lx ^ (4 * A + 59 : ℕ) * (2 : ℝ) ^ (4 * A + 60 : ℕ)
            ≤ lx ^ (4 * A + 59 : ℕ) * lx := mul_le_mul_of_nonneg_left h.hpow2_log (by positivity)
          _ = lx ^ (4 * A + 60 : ℕ) := by rw [← pow_succ]
      have h2 : lx ^ (4 * A + 59 : ℕ) ≤ ((1 / 2 : ℝ) * lx) ^ (4 * A + 60 : ℕ) := by
        rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        exact h1
      exact h2.trans (pow_le_pow_left₀ (by positivity) hlogQ2_ge (4 * A + 60))
    have hMsw_le : Msw ≤ lx * ((X : ℝ) / (R₁ : ℝ)) / lx ^ (4 * A + 59 : ℕ) := by
      dsimp only [Msw]; rw [Real.rpow_natCast]
      exact div_le_div₀ (by positivity) (mul_le_mul hMsw_const hQ2_le_XR1 (Nat.cast_nonneg _) hlx_pos.le)
        (by positivity) hden_ge
    calc (L : ℝ) * Msw ≤ (2 * (R₁ : ℝ) / (K : ℝ)) * (lx * ((X : ℝ) / (R₁ : ℝ)) / lx ^ (4 * A + 59 : ℕ)) :=
          mul_le_mul hL_le_XR1 hMsw_le (by dsimp only [Msw]; positivity) (by positivity)
      _ = 2 * (X : ℝ) / ((K : ℝ) * lx ^ (4 * A + 58 : ℕ)) := by
          have hpow : lx ^ (4 * A + 59 : ℕ) = lx * lx ^ (4 * A + 58 : ℕ) := by rw [← pow_succ']
          rw [hpow]; field_simp [hR1_pos.ne', hK_pos.ne', hlx_pos.ne']
  have hsqrtQ2 : Real.sqrt (Q₂ : ℝ) ≤ 2 * (X : ℝ) ^ (265 / 1000 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc (Q₂ : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * (X : ℝ) ^ (53 / 100 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hQ2_rpow (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (265 / 1000 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hXpos.le]; norm_num
      _ ≤ 2 * (X : ℝ) ^ (265 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2))
            (by positivity)
  have hlogQ2_le : Real.log (Q₂ : ℝ) ≤ lx :=
    Real.log_le_log (lt_of_lt_of_le (by positivity) hQ2_ge) hQ2_le_X
  have hblk : R2BlockData A Y₀ X R₁ R₂ Q₁ Q₂ D H M_sw C_R2 Msw :=
    ⟨hXpos, hX1, hlx16, hK_pos, hCR2_le, hMsw_const, hD_ge4, hD_le_half, hinv_D, hD1_le,
     hD1_div_half, hlog4D, hlog3D, hlog2_4D, hL_le_XR1, hL_le_X49, hQ1_ge, hQ2_le_XR1,
     hQ2_le_X, hQ2_rpow, hQlen_le_X53, hLQ_le, hLQ_le_2X, hsqrtQ2, hlogQ2_le,
     by dsimp only [Msw]; positivity, hL_Msw, hH_ge_DL, hH_le_48, hH_le_rpow, hosc_le,
     hR1_loR, hR1_leR⟩
  -- Invoke range2_rect_dyadic_bound and combine all 6 term bounds.
  have hr2 := hR2_bound R₁ R₂ Q₁ Q₂ D F₀ H U Z Msw
    hD_ge4 hR_lt h2L_le hQ_lt hQ2_lt h.hF0_ge (h.h2F0_D0.trans hD_lo) h4D_lt_Q1
    hH_pos h.hU_ge h.hZ_ge (lt_of_lt_of_le h.hU2_lt_qLo hQ1_ge_qLo) h2H_lt_Q1
    (lt_of_lt_of_le h.h2Z_lt_qLo hQ1_ge_qLo) (by omega)
    hKmax_lt_Q1 h2HK_lt_Q1 hvar_Q1 (by dsimp only [Msw]; positivity) hsw_rect
  dsimp only at hr2
  have hb1 := range2_term_MT_asymp h hblk hCR2_pos
  have hb2 := range2_term_tail_asymp h hblk hL_pos hH_pos
  have hb3 := range2_term_U_asymp h hblk h3D_le_X
  have hb4 := range2_term_V_asymp h hblk h3D_le_X hQ_lt
  have hb5 := range2_term_Wd_asymp h hblk hQ_lt
  have hb6 := range2_term_Wo_asymp h hblk hQ_lt
  dsimp only at hb1 hb2 hb3 hb4 hb5 hb6
  set S := ∑ d ∈ (Finset.Icc D (2 * D)).filter (fun d => Odd d ∧ Squarefree d),
    |disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d|
  set B := (X : ℝ) / ((K : ℝ) * lx ^ (A + 5 : ℕ))
  have hS_sq : S ^ 2 ≤ B ^ 2 := by
    rw [mul_add, mul_add, mul_add, mul_add, mul_add] at hr2
    linarith only [hr2, hb1, hb2, hb3, hb4, hb5, hb6]
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  nlinarith only [hS_sq, hS_nn, hB_nn]

/-- Main unconditional theorem: the Chen switching remainder summed over all odd squarefree
moduli d <= sqrt(X) satisfies the Bombieri-Vinogradov bound X / (log X)^A for every A. -/
theorem switch_through_square_root_main :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X ≥ X₀,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => Odd d ∧ Squarefree d ∧ d ^ 2 ≤ X),
        |disc (Bset X) d|) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  intro A
  obtain ⟨C_R2, hCR2_pos, hR2_bound⟩ := range2_rect_dyadic_bound
  obtain ⟨M_sw, Y₀, hMsw_pos, _, hsw_raw⟩ :=
    prime_char_sum_sw ((4 * A + 60 : ℕ) : ℝ) ((2 * A + 35 : ℕ) : ℝ) (by positivity) (by positivity)
  obtain ⟨X₀, hX₀, hBig⟩ := eventually_bigXData A Y₀ M_sw C_R2
  refine ⟨10, by norm_num, X₀, hX₀, ?_⟩
  intro X hX
  have h := hBig X hX
  set K := Kparam A X
  set D₀ := D0param A X
  set lx := Real.log (X : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by have := h.hX64; omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by have := h.hX64; omega)
  have hlx16 : 16 ≤ lx := h.hlog16
  have hlx_pos : 0 < lx := by linarith only [hlx16]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by have := h.hK_ge; omega)
  -- Apply geometric rectangle dissection of Bset X.
  obtain ⟨Rects, hRect_card, hRect_props, hdissect⟩ :=
    bset_dyadic_rect_dissection X K h.hX64 (by have := h.hK_ge; omega)
      (by have := h.h24K_rMin; omega) h.h4rMin_rMax h.h4rMax_sq h.h64rMax h.hstrip_gap
      (by have := h.hX64; omega)
  -- Bound each rectangle by Range 1 + dyadic Range 2.
  have hper_rect : ∀ rect ∈ Rects,
      ∑ d ∈ (Finset.Icc 1 X).filter (fun d => Odd d ∧ Squarefree d ∧ d ^ 2 ≤ X),
        |disc (primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) d| ≤
      4 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 4 : ℕ)) := by
    intro rect hrect
    obtain ⟨hR1_lo, hR_lt, hR2_hi, hL_lo, hL_hi, h2L_le, hQ1_lo, hQ_lt, hQ2_hi, hQ2_lt⟩ :=
      hRect_props rect hrect
    have hsplit := disc_sum_Dall_split
      (primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) X D₀
      (by have := h.hD0_ge; omega)
    have hr1 := rect_range1_asymp h hMsw_pos hsw_raw hR1_lo hR_lt hR2_hi hL_hi hQ1_lo hQ_lt hQ2_hi hQ2_lt
    set Jset := (Finset.range (Nat.log 2 (Nat.sqrt X) + 1)).filter (fun j => 2 ^ j * D₀ ≤ Nat.sqrt X)
    have hJcard : (Jset.card : ℝ) ≤ 3 * lx := by
      have hc1 : Jset.card ≤ Nat.log 2 (Nat.sqrt X) + 1 :=
        (Finset.card_filter_le _ _).trans (by simp)
      have hsqrt1 : 1 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by have := h.hX64; omega)
      have hsqrtX : (Nat.sqrt X : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le_self X
      have hlog := log2_le_two_log (Nat.sqrt X) hsqrt1
      have hlog_le : Real.log (Nat.sqrt X : ℝ) ≤ lx :=
        Real.log_le_log (by exact_mod_cast hsqrt1) hsqrtX
      have hcR : (Jset.card : ℝ) ≤ ((Nat.log 2 (Nat.sqrt X) : ℕ) : ℝ) + 1 := by exact_mod_cast hc1
      linarith only [hcR, hlog, hlog_le, hlx16]
    have hr2_sum : ∑ j ∈ Jset,
        ∑ d ∈ (Finset.Icc (2 ^ j * D₀) (2 * (2 ^ j * D₀))).filter (fun d => Odd d ∧ Squarefree d),
          |disc (primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) d| ≤
        3 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 4 : ℕ)) := by
      have hper_j : ∀ j ∈ Jset,
          ∑ d ∈ (Finset.Icc (2 ^ j * D₀) (2 * (2 ^ j * D₀))).filter (fun d => Odd d ∧ Squarefree d),
            |disc (primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) d| ≤
          (X : ℝ) / ((K : ℝ) * lx ^ (A + 5 : ℕ)) := by
        intro j hj
        have hDj_lo : D₀ ≤ 2 ^ j * D₀ := Nat.le_mul_of_pos_left D₀ Nat.one_le_two_pow
        have hDj_hi : 2 ^ j * D₀ ≤ Nat.sqrt X := (Finset.mem_filter.mp hj).2
        exact rect_range2_dyadic_asymp h hMsw_pos hCR2_pos hR2_bound hsw_raw
          hR1_lo hR_lt hR2_hi hL_lo hL_hi h2L_le hQ1_lo hQ_lt hQ2_hi hQ2_lt hDj_lo hDj_hi
      calc ∑ j ∈ Jset, _
          ≤ ∑ _j ∈ Jset, ((X : ℝ) / ((K : ℝ) * lx ^ (A + 5 : ℕ))) := Finset.sum_le_sum hper_j
        _ = (Jset.card : ℝ) * ((X : ℝ) / ((K : ℝ) * lx ^ (A + 5 : ℕ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * lx) * ((X : ℝ) / ((K : ℝ) * lx ^ (A + 5 : ℕ))) :=
            mul_le_mul_of_nonneg_right hJcard (by positivity)
        _ = 3 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 4 : ℕ)) := by
            have hpow : lx ^ (A + 5 : ℕ) = lx * lx ^ (A + 4 : ℕ) := by rw [← pow_succ']
            rw [hpow]; field_simp [hK_pos.ne', hlx_pos.ne']
    have hadd : (X : ℝ) / ((K : ℝ) * lx ^ (A + 4 : ℕ)) + 3 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 4 : ℕ)) =
        4 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 4 : ℕ)) := by ring
    linarith only [hsplit, hr1, hr2_sum, hadd]
  -- Sum over all rectangles.
  have hRects_cardR : (Rects.card : ℝ) ≤ 120 * (K : ℝ) * lx := by
    have hlog2X : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 3 * lx := by
      have h1 := log2_le_two_log X (by have := h.hX64; omega)
      rw [Nat.cast_add, Nat.cast_one]; linarith only [h1, hlx16]
    calc (Rects.card : ℝ) ≤ 40 * (K : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) := by exact_mod_cast hRect_card
      _ ≤ 40 * (K : ℝ) * (3 * lx) := mul_le_mul_of_nonneg_left hlog2X (by positivity)
      _ = 120 * (K : ℝ) * lx := by ring
  have hrect_tot : (∑ rect ∈ Rects,
      ∑ d ∈ (Finset.Icc 1 X).filter (fun d => Odd d ∧ Squarefree d ∧ d ^ 2 ≤ X),
        |disc (primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) d|) ≤
      (X : ℝ) / lx ^ A := by
    calc ∑ rect ∈ Rects, _
        ≤ ∑ _rect ∈ Rects, (4 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 4 : ℕ))) := Finset.sum_le_sum hper_rect
      _ = (Rects.card : ℝ) * (4 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 4 : ℕ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (120 * (K : ℝ) * lx) * (4 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 4 : ℕ))) :=
          mul_le_mul_of_nonneg_right hRects_cardR (by positivity)
      _ = 480 * (X : ℝ) / lx ^ (A + 3 : ℕ) := by
          have hpow : lx ^ (A + 4 : ℕ) = lx * lx ^ (A + 3 : ℕ) := by rw [← pow_succ']
          rw [hpow]; field_simp [hK_pos.ne', hlx_pos.ne']; ring
      _ ≤ (X : ℝ) / lx ^ A := by
          have hpow : lx ^ (A + 3 : ℕ) = lx ^ 3 * lx ^ A := by rw [← pow_add]; congr 1; omega
          rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
          have h480 : (480 : ℝ) ≤ lx ^ 3 :=
            (by norm_num : (480 : ℝ) ≤ 16 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hlx16 3)
          have hmul := mul_le_mul_of_nonneg_left h480 (by positivity : (0 : ℝ) ≤ (X : ℝ) * lx ^ A)
          linarith only [hmul]
  -- Bound the boundary strips and 4 * sqrt X.
  have hstrip_tot : 200 * ((X : ℝ) / (K : ℝ) + 1) * (lx + 1) ^ 2 ≤ (X : ℝ) / lx ^ A := by
    have hXK : (X : ℝ) / (K : ℝ) ≤ (X : ℝ) / lx ^ (A + 6 : ℕ) :=
      div_le_div_of_nonneg_left hXpos.le (by positivity) h.hK_lo
    have h1_le : (1 : ℝ) ≤ (X : ℝ) / lx ^ (A + 6 : ℕ) := by
      rw [one_le_div (by positivity)]
      exact ((pow_le_pow_right₀ (by linarith only [hlx16]) (by omega)).trans h.hlog_crush).trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 1000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    have hlog2 : (lx + 1) ^ 2 ≤ 4 * lx ^ 2 := by
      calc (lx + 1) ^ 2 ≤ (2 * lx) ^ 2 := pow_le_pow_left₀ (by linarith only [hlx16]) (by linarith only [hlx16]) 2
        _ = 4 * lx ^ 2 := by ring
    calc 200 * ((X : ℝ) / (K : ℝ) + 1) * (lx + 1) ^ 2
        ≤ 200 * (2 * ((X : ℝ) / lx ^ (A + 6 : ℕ))) * (4 * lx ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hXK, h1_le]) (by norm_num)) hlog2 (sq_nonneg _) (by positivity)
      _ = 1600 * (X : ℝ) / lx ^ (A + 4 : ℕ) := by
          have hpow : lx ^ (A + 6 : ℕ) = lx ^ 2 * lx ^ (A + 4 : ℕ) := by rw [← pow_add]; congr 1; omega
          rw [hpow]; field_simp [hlx_pos.ne']; ring
      _ ≤ (X : ℝ) / lx ^ A := by
          have hpow : lx ^ (A + 4 : ℕ) = lx ^ 4 * lx ^ A := by rw [← pow_add]; congr 1; omega
          rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
          have h1600 : (1600 : ℝ) ≤ lx ^ 4 :=
            (by norm_num : (1600 : ℝ) ≤ 16 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hlx16 4)
          have hmul := mul_le_mul_of_nonneg_left h1600 (by positivity : (0 : ℝ) ≤ (X : ℝ) * lx ^ A)
          linarith only [hmul]
  have hsqrt_tot : 4 * Real.sqrt (X : ℝ) ≤ (X : ℝ) / lx ^ A := by
    rw [Real.sqrt_eq_rpow, le_div_iff₀ (by positivity)]
    have hcr : lx ^ A ≤ (X : ℝ) ^ (1 / 1000 : ℝ) :=
      (pow_le_pow_right₀ (by linarith only [hlx16]) (by omega)).trans h.hlog_crush
    calc 4 * (X : ℝ) ^ (1 / 2 : ℝ) * lx ^ A
        = (4 * lx ^ A) * (X : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ ≤ ((X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [h.hX_pow]) hcr (by positivity) (by positivity)) (by positivity)
      _ = (X : ℝ) ^ (502 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  have hnn : 0 ≤ (X : ℝ) / lx ^ A := by positivity
  have h10 : 10 * (X : ℝ) / lx ^ A = 10 * ((X : ℝ) / lx ^ A) := by ring
  linarith only [hdissect, hrect_tot, hstrip_tot, hsqrt_tot, hnn, h10]

end SwitchSqrt
