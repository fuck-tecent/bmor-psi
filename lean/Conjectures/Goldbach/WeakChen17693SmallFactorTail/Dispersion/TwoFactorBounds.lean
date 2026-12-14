import Mathlib
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorGeom

open Finset BigOperators
open scoped Classical

namespace WeakChen17693

private lemma range2_p1
    {N R₁ R₂ Q₁ Q₂ D₁ B F₀ K_cut K : ℕ}
    {u v σ₁ σ₂ L C_dyad M_box L_τ' C_τ1 C_τ2 C_τ4 M_sw : ℝ}
    {E_K E_F0 A_sw : ℕ}
    (hN : 64 ≤ N) (hL : 10 ≤ L) (hLN : L = Real.log (N : ℝ))
    (_hu_lo : 1087 / 2500 ≤ u) (huv : u < v) (hv_hi : v ≤ 1 / 2)
    (hσ₁_hi : σ₁ ≤ u - 4 / 1000) (hσ₂_hi : σ₂ ≤ 1 / 10)
    (hbudget : (5 / 2) * σ₂ + (1 / 2) * σ₁ + (5 / 4) * v ≤ 996 / 1000)
    (hCdyad : 0 < C_dyad) (hMbox : 1 ≤ M_box) (hLτ' : 1 ≤ L_τ')
    (hCτ1 : 0 < C_τ1) (hCτ2 : 0 < C_τ2) (hCτ4 : 1 ≤ C_τ4) (hMsw : 0 < M_sw)
    (hD₁ : 4 ≤ D₁) (hD1_N : (D₁ : ℝ) ≤ (N : ℝ) ^ σ₁)
    (hB : 1 ≤ B) (hB_N : (B : ℝ) ≤ (N : ℝ) ^ σ₂)
    (hR : R₁ < R₂) (hQ : Q₁ < Q₂)
    (hR2_Nv : (R₂ : ℝ) ≤ (N : ℝ) ^ v)
    (hQ2_1u : (Q₂ : ℝ) ≤ (N : ℝ) ^ (1 - u))
    (hR2Q2_N : (R₂ : ℝ) * (Q₂ : ℝ) ≤ (N : ℝ))
    (hF0_lo : (1 / 2 : ℝ) * L ^ E_F0 ≤ (F₀ : ℝ))
    (hF0_hi : (F₀ : ℝ) ≤ L ^ E_F0)
    (hKc_hi : (K_cut : ℝ) ≤ L ^ 3) (hK_hi : (K : ℝ) ≤ L ^ E_K) :
    let X_scale : ℝ := (N : ℝ) ^ (1 / 20000 : ℝ)
    let W_osc : ℝ := 24 * (K_cut : ℝ) * (K : ℝ)
    let M_τ1 : ℝ := C_τ1 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let M_τ2 : ℝ := C_τ2 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let M_τ4 : ℝ := C_τ4 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let Msw_R : ℝ := (3 : ℝ) ^ A_sw * M_sw * (R₂ : ℝ) / L ^ A_sw
    (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (L_τ' * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
        (((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) *
          ((2 * Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) ^ 2 *
            (Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) *
            (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw_R ^ 2 +
              ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) *
                (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                  8 * ((R₂ - R₁ : ℕ) : ℝ)))) +
          6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2)) ≤
      (10 ^ 9 : ℝ) *
        ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 * L_τ' * L ^ (E_F0 + 6) *
            (N : ℝ) ^ 2 / L ^ (2 * A_sw) +
         L_τ' * L ^ 7 * (N : ℝ) ^ 2 / L ^ E_F0 +
         L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by
  intro X_scale W_osc M_τ1 M_τ2 M_τ4 Msw_R
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (show 0 < D₁ by omega)
  have hD0_pos : (0 : ℝ) < ((D₁ / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < D₁ / 2 by omega)
  have hD_div : (2 * (D₁ : ℝ)) / ((D₁ / 2 : ℕ) : ℝ) ≤ 6 := by
    rw [div_le_iff₀ hD0_pos]
    have : 2 * D₁ ≤ 6 * (D₁ / 2) := by omega
    exact_mod_cast this
  have hLR_R2 : ((R₂ - R₁ : ℕ) : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast Nat.sub_le R₂ R₁
  have hLQ_Q2 : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast Nat.sub_le Q₂ Q₁
  have hLQ_pos : (0 : ℝ) < ((Q₂ - Q₁ : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q₂ - Q₁ by omega)
  have hLRLQ_N : ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (N : ℝ) :=
    (mul_le_mul hLR_R2 hLQ_Q2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hR2Q2_N
  have hD1_leN : (D₁ : ℝ) ≤ (N : ℝ) :=
    hD1_N.trans ((Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith : σ₁ ≤ 1)).trans
      (by rw [Real.rpow_one]))
  have hB_leN : (B : ℝ) ≤ (N : ℝ) :=
    hB_N.trans ((Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith : σ₂ ≤ 1)).trans
      (by rw [Real.rpow_one]))
  have hR2_leN : (R₂ : ℝ) ≤ (N : ℝ) :=
    hR2_Nv.trans ((Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith : v ≤ 1)).trans
      (by rw [Real.rpow_one]))
  have hN6_log : ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ 6 → Real.log (M : ℝ) ≤ 6 * L := by
    intro M hM1 hMN6
    calc Real.log (M : ℝ) ≤ Real.log ((N : ℝ) ^ 6) := Real.log_le_log (by exact_mod_cast hM1) hMN6
      _ = 6 * L := by rw [Real.log_pow, hLN]; ring
  have h6DB_N6 : ((6 * D₁ * B : ℕ) : ℝ) ≤ (N : ℝ) ^ 6 := by
    push_cast
    have h6 : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 6 ≤ N by omega)
    calc 6 * (D₁ : ℝ) * (B : ℝ) ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) := by
          apply mul_le_mul
          · exact mul_le_mul h6 hD1_leN (by positivity) (by positivity)
          · exact hB_leN
          · positivity
          · positivity
      _ ≤ (N : ℝ) ^ 6 := by
          calc (N : ℝ) * (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 3 := by ring
            _ ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hNR1 (by omega)
  have h36_DB : 3 * D₁ * B ≤ 6 * D₁ * B :=
    Nat.mul_le_mul_right B (Nat.mul_le_mul_right D₁ (by omega))
  have h3DB_N6 : ((3 * D₁ * B : ℕ) : ℝ) ≤ (N : ℝ) ^ 6 :=
    (by exact_mod_cast h36_DB : ((3 * D₁ * B : ℕ) : ℝ) ≤ ((6 * D₁ * B : ℕ) : ℝ)).trans h6DB_N6
  have hB4R2_N6 : ((B ^ 4 * R₂ : ℕ) : ℝ) ≤ (N : ℝ) ^ 6 := by
    push_cast
    calc (B : ℝ) ^ 4 * (R₂ : ℝ) ≤ (N : ℝ) ^ 4 * (N : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_leN 4) hR2_leN (by positivity) (by positivity)
      _ ≤ (N : ℝ) ^ 6 := by
          calc (N : ℝ) ^ 4 * (N : ℝ) = (N : ℝ) ^ 5 := by ring
            _ ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hNR1 (by omega)
  have hlogB_1 : 1 + Real.log (B : ℝ) ≤ 2 * L := by
    have : Real.log (B : ℝ) ≤ L := by
      rw [hLN]; exact Real.log_le_log (by exact_mod_cast hB) hB_leN
    linarith
  have hlog3DB_1 : 1 + Real.log ((3 * D₁ * B : ℕ) : ℝ) ≤ 7 * L :=
    (two_log_add_one_le (by exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB))
      (hN6_log _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB) h3DB_N6) (by linarith)).2.2.1
  have hlog6DB_pair := two_log_add_one_le
    (by exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB))
    (hN6_log _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB) h6DB_N6) (by linarith)
  have hlog2_6DB : ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) ≤ 18 * L := by
    have := nat_log2_add_one_le_three_log
      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB)
      (hN6_log _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB) h6DB_N6) (by linarith)
    linarith
  have hlog2_3DB : ((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) ≤ 18 * L := by
    have hle : ((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right h36_DB) 1
    exact hle.trans hlog2_6DB
  have hlogR2_6 : 2 * Real.log (R₂ : ℝ) + 6 ≤ 8 * L := by
    have : Real.log (R₂ : ℝ) ≤ L := by
      rw [hLN]; exact Real.log_le_log (by exact_mod_cast (show 1 ≤ R₂ by omega)) hR2_leN
    linarith
  have hlogB4R2_1 : 1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ) ≤ 7 * L :=
    (two_log_add_one_le
      (by exact_mod_cast Nat.mul_pos (pow_pos hB 4) (show 0 < R₂ by omega))
      (hN6_log _ (Nat.mul_pos (pow_pos hB 4) (show 0 < R₂ by omega)) hB4R2_N6) (by linarith)).2.2.1
  have hlog3D_1 : 1 + Real.log ((3 * D₁ : ℕ) : ℝ) ≤ 7 * L := by
    have hle : ((3 * D₁ : ℕ) : ℝ) ≤ ((3 * D₁ * B : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right (3 * D₁) hB
    exact (add_le_add_right (Real.log_le_log (by positivity) hle) 1).trans hlog3DB_1
  have hlogBR2_6 : 2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6 ≤ 18 * L := by
    have hle : ((B * R₂ : ℕ) : ℝ) ≤ ((B ^ 4 * R₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right R₂ (Nat.le_self_pow (by omega) B)
    have h1 : Real.log ((B * R₂ : ℕ) : ℝ) ≤ 6 * L :=
      (Real.log_le_log (by exact_mod_cast Nat.mul_pos hB (show 0 < R₂ by omega)) hle).trans
        (hN6_log _ (Nat.mul_pos (pow_pos hB 4) (show 0 < R₂ by omega)) hB4R2_N6)
    linarith
  have hWosc_sq : W_osc ^ 2 ≤ 576 * L ^ (2 * E_K + 6) := by
    have hW : W_osc ≤ 24 * L ^ (E_K + 3) := by
      dsimp [W_osc]
      calc 24 * (K_cut : ℝ) * (K : ℝ) ≤ 24 * (L ^ 3 * L ^ E_K) := by
            have := mul_le_mul hKc_hi hK_hi (Nat.cast_nonneg _) (by positivity)
            linarith
        _ = 24 * L ^ (E_K + 3) := by rw [← pow_add, add_comm]
    calc W_osc ^ 2 ≤ (24 * L ^ (E_K + 3)) ^ 2 := pow_le_pow_left₀ (by dsimp [W_osc]; positivity) hW 2
      _ = 576 * L ^ (2 * E_K + 6) := by rw [mul_pow, ← pow_mul]; ring_nf
  have hL_pow_mono : ∀ {a b : ℕ}, a ≤ b → L ^ a ≤ L ^ b :=
    fun hab => pow_le_pow_right₀ (by linarith) hab
  have hDLQ2LR : (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ≤
      (N : ℝ) ^ (1999 / 1000 : ℝ) := by
    calc (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ)
        = (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ σ₁ * (N : ℝ) ^ (1 - u) * (N : ℝ) := by
          apply mul_le_mul
          · exact mul_le_mul hD1_N (hLQ_Q2.trans hQ2_1u) (Nat.cast_nonneg _) (by positivity)
          · exact hLRLQ_N
          · positivity
          · positivity
      _ = (N : ℝ) ^ (σ₁ + (1 - u) + 1) := by
          rw [Real.rpow_add hNR_pos (σ₁ + (1 - u)) 1, Real.rpow_one, Real.rpow_add hNR_pos σ₁ (1 - u)]
      _ ≤ (N : ℝ) ^ (1999 / 1000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
  have hLQ2LR2 : ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    calc ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2
        = (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2 := by ring
      _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hLRLQ_N 2
  have hlog_head : (1 + Real.log (B : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
    calc _ ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hB : (1 : ℝ) ≤ B)]) hlogB_1 2
      _ = 4 * L ^ 2 := by ring
  -- Piece 1 (`(2 * D₁) * L_Q * A1`):
  have hP1 : (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (L_τ' * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
        (((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) *
          ((2 * Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) ^ 2 *
            (Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) *
            (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw_R ^ 2 +
              ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) *
                (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                  8 * ((R₂ - R₁ : ℕ) : ℝ)))) +
          6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2)) ≤
      (10 ^ 9 : ℝ) *
        ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 * L_τ' * L ^ (E_F0 + 6) *
            (N : ℝ) ^ 2 / L ^ (2 * A_sw) +
         L_τ' * L ^ 7 * (N : ℝ) ^ 2 / L ^ E_F0 +
         L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by
    have hLQMsw : ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * Msw_R ^ 2 ≤
        (3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 * (N : ℝ) ^ 2 / L ^ (2 * A_sw) := by
      dsimp [Msw_R]
      have h1 : ((Q₂ - Q₁ : ℕ) : ℝ) * (R₂ : ℝ) ≤ (N : ℝ) :=
        (mul_le_mul_of_nonneg_right hLQ_Q2 (Nat.cast_nonneg _)).trans (by linarith [hR2Q2_N])
      have h2 : (((Q₂ - Q₁ : ℕ) : ℝ) * (R₂ : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      calc ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((3 : ℝ) ^ A_sw * M_sw * (R₂ : ℝ) / L ^ A_sw) ^ 2
          = ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 / L ^ (2 * A_sw)) *
              (((Q₂ - Q₁ : ℕ) : ℝ) * (R₂ : ℝ)) ^ 2 := by
            rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm A_sw 2]; ring
        _ ≤ ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 / L ^ (2 * A_sw)) * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have hF0_pos : (0 : ℝ) < (F₀ : ℝ) := lt_of_lt_of_le (by positivity) hF0_lo
    have h1F0 : 1 / (F₀ : ℝ) ≤ 2 / L ^ E_F0 := by
      rw [div_le_div_iff₀ hF0_pos (by positivity)]; linarith
    have h6DB1 : (1 : ℝ) ≤ ((6 * D₁ * B : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB)
    have h3DB1 : (1 : ℝ) ≤ ((3 * D₁ * B : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB)
    have hlog_mid : ((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) *
        ((2 * Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) ^ 2 *
          (Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1)) ≤ 21300 * L ^ 4 := by
      calc _ ≤ (18 * L) * ((13 * L) ^ 2 * (7 * L)) := by
            apply mul_le_mul hlog2_3DB
            · apply mul_le_mul
              · exact pow_le_pow_left₀ (by linarith [Real.log_nonneg h6DB1]) hlog6DB_pair.1 2
              · exact hlog6DB_pair.2.1
              · linarith [Real.log_nonneg h6DB1]
              · positivity
            · positivity
            · positivity
        _ = 21294 * L ^ 4 := by ring
        _ ≤ 21300 * L ^ 4 := by nlinarith only [pow_nonneg (show 0 ≤ L by linarith) 4]
    have hlog_tail : 6 * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 ≤ 300 * L ^ 4 := by
      have h1 : (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 ≤ 49 * L ^ 2 := by
        calc _ ≤ (7 * L) ^ 2 := pow_le_pow_left₀ (by linarith [Real.log_nonneg h3DB1]) hlog3DB_1 2
          _ = 49 * L ^ 2 := by ring
      have h2 : L ^ 2 ≤ L ^ 4 := hL_pow_mono (by omega)
      nlinarith only [h1, h2]
    -- Dominate inner bracket first:
    have hinner1 :
        (((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) *
          ((2 * Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) ^ 2 *
            (Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) *
            (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw_R ^ 2 +
              ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) *
                (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                  8 * ((R₂ - R₁ : ℕ) : ℝ)))) +
          6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2) ≤
        21300 * L ^ 4 * (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw_R ^ 2) +
        21300 * L ^ 4 * (18 * L) *
          (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ))) +
        3100000 * L ^ 5 * ((R₂ - R₁ : ℕ) : ℝ) := by
      have hm1 : ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) *
          (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
            8 * ((R₂ - R₁ : ℕ) : ℝ)) ≤
          (18 * L) * (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
            8 * ((R₂ - R₁ : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hlog2_6DB (by positivity)
      have hm2 : ((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) *
          ((2 * Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) ^ 2 *
            (Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) *
            (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw_R ^ 2 +
              ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) *
                (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                  8 * ((R₂ - R₁ : ℕ) : ℝ)))) ≤
          (21300 * L ^ 4) *
            (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw_R ^ 2 +
              (18 * L) * (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                8 * ((R₂ - R₁ : ℕ) : ℝ))) := by
        rw [← mul_assoc]
        exact mul_le_mul hlog_mid (add_le_add le_rfl hm1) (by positivity) (by positivity)
      have hm3 : 6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 ≤
          300 * L ^ 5 * ((R₂ - R₁ : ℕ) : ℝ) := by
        have hL45 : L ^ 4 ≤ L ^ 5 := hL_pow_mono (by omega)
        calc 6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2
            = ((R₂ - R₁ : ℕ) : ℝ) * (6 * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2) := by ring
          _ ≤ ((R₂ - R₁ : ℕ) : ℝ) * (300 * L ^ 5) :=
              mul_le_mul_of_nonneg_left (hlog_tail.trans (by nlinarith only [hL45])) (Nat.cast_nonneg _)
          _ = _ := by ring
      linarith [show (21300 * L ^ 4) *
            (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw_R ^ 2 +
              (18 * L) * (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                8 * ((R₂ - R₁ : ℕ) : ℝ))) + 300 * L ^ 5 * ((R₂ - R₁ : ℕ) : ℝ) =
          21300 * L ^ 4 * (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw_R ^ 2) +
          21300 * L ^ 4 * (18 * L) *
            (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ))) +
          3067500 * L ^ 5 * ((R₂ - R₁ : ℕ) : ℝ) by ring,
        show (0 : ℝ) ≤ L ^ 5 * ((R₂ - R₁ : ℕ) : ℝ) by positivity]
    have hmul_out :
        (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
          (L_τ' * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
            (21300 * L ^ 4 * (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw_R ^ 2) +
             21300 * L ^ 4 * (18 * L) *
               (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ))) +
             3100000 * L ^ 5 * ((R₂ - R₁ : ℕ) : ℝ))) ≤
        (10 ^ 9 : ℝ) *
          ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 * L_τ' * L ^ (E_F0 + 6) *
              (N : ℝ) ^ 2 / L ^ (2 * A_sw) +
           L_τ' * L ^ 7 * (N : ℝ) ^ 2 / L ^ E_F0 +
           L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by
      have ha : (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (4 * L ^ 2) * L_τ' *
          (21300 * L ^ 4 * (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw_R ^ 2)) ≤
          (10 ^ 9 : ℝ) * ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 * L_τ' * L ^ (E_F0 + 6) *
            (N : ℝ) ^ 2 / L ^ (2 * A_sw)) := by
        calc _ = 85200 * L_τ' * L ^ 6 * (((2 * (D₁ : ℝ)) / ((D₁ / 2 : ℕ) : ℝ)) * (F₀ : ℝ)) *
                (((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * Msw_R ^ 2) := by ring
          _ ≤ 85200 * L_τ' * L ^ 6 * (6 * L ^ E_F0) *
                ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 * (N : ℝ) ^ 2 / L ^ (2 * A_sw)) := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left
                  (mul_le_mul hD_div hF0_hi (Nat.cast_nonneg _) (by norm_num)) (by positivity)
              · exact hLQMsw
              · positivity
              · positivity
          _ = 511200 * ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 * L_τ' * L ^ (E_F0 + 6) *
                (N : ℝ) ^ 2 / L ^ (2 * A_sw)) := by rw [pow_add, mul_comm (L ^ E_F0)]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hb : (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (4 * L ^ 2) * L_τ' *
          (21300 * L ^ 4 * (18 * L) *
            (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)))) ≤
          (10 ^ 9 : ℝ) * (L_τ' * L ^ 7 * (N : ℝ) ^ 2 / L ^ E_F0) := by
        calc _ = 6134400 * L_τ' * L ^ 7 * (((2 * (D₁ : ℝ)) / ((D₁ / 2 : ℕ) : ℝ)) * (1 / (F₀ : ℝ))) *
                (((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) := by ring
          _ ≤ 6134400 * L_τ' * L ^ 7 * (6 * (2 / L ^ E_F0)) * (N : ℝ) ^ 2 := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left
                  (mul_le_mul hD_div h1F0 (by positivity) (by norm_num)) (by positivity)
              · exact hLQ2LR2
              · positivity
              · positivity
          _ = 73612800 * (L_τ' * L ^ 7 * (N : ℝ) ^ 2 / L ^ E_F0) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hc : (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (4 * L ^ 2) * L_τ' *
          (3100000 * L ^ 5 * ((R₂ - R₁ : ℕ) : ℝ)) ≤
          (10 ^ 9 : ℝ) * (L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by
        have hL7 : L ^ 7 ≤ L ^ (2 * E_K + 15) := hL_pow_mono (by omega)
        calc _ = 24800000 * L_τ' * L ^ 7 *
                ((D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ)) := by ring
          _ ≤ 24800000 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left hL7 (by positivity)
              · exact hDLQ2LR
              · positivity
              · positivity
          _ ≤ _ := by
              have : (0 : ℝ) ≤ L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by positivity
              linarith
      calc (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
            (L_τ' * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
              (21300 * L ^ 4 * (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw_R ^ 2) +
               21300 * L ^ 4 * (18 * L) *
                 (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ))) +
               3100000 * L ^ 5 * ((R₂ - R₁ : ℕ) : ℝ)))
          ≤ (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
            (L_τ' * ((Q₂ - Q₁ : ℕ) : ℝ) * (4 * L ^ 2) *
              (21300 * L ^ 4 * (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw_R ^ 2) +
               21300 * L ^ 4 * (18 * L) *
                 (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ))) +
               3100000 * L ^ 5 * ((R₂ - R₁ : ℕ) : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hlog_head (by positivity)
        _ = (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (4 * L ^ 2) * L_τ' *
              (21300 * L ^ 4 * (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw_R ^ 2)) +
            (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (4 * L ^ 2) * L_τ' *
              (21300 * L ^ 4 * (18 * L) *
                (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)))) +
            (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (4 * L ^ 2) * L_τ' *
              (3100000 * L ^ 5 * ((R₂ - R₁ : ℕ) : ℝ)) := by ring
        _ ≤ _ := by linarith
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hinner1
        (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (sq_nonneg _)))
      (by positivity)).trans hmul_out
  exact hP1

private lemma range2_p2
    {N R₁ R₂ Q₁ Q₂ D₁ B F₀ K_cut K : ℕ}
    {u v σ₁ σ₂ L C_dyad M_box L_τ' C_τ1 C_τ2 C_τ4 M_sw : ℝ}
    {E_K E_F0 A_sw : ℕ}
    (hN : 64 ≤ N) (hL : 10 ≤ L) (hLN : L = Real.log (N : ℝ))
    (_hu_lo : 1087 / 2500 ≤ u) (huv : u < v) (hv_hi : v ≤ 1 / 2)
    (hσ₁_hi : σ₁ ≤ u - 4 / 1000) (hσ₂_hi : σ₂ ≤ 1 / 10)
    (hbudget : (5 / 2) * σ₂ + (1 / 2) * σ₁ + (5 / 4) * v ≤ 996 / 1000)
    (hCdyad : 0 < C_dyad) (hMbox : 1 ≤ M_box) (hLτ' : 1 ≤ L_τ')
    (hCτ1 : 0 < C_τ1) (hCτ2 : 0 < C_τ2) (hCτ4 : 1 ≤ C_τ4) (hMsw : 0 < M_sw)
    (hD₁ : 4 ≤ D₁) (hD1_N : (D₁ : ℝ) ≤ (N : ℝ) ^ σ₁)
    (hB : 1 ≤ B) (hB_N : (B : ℝ) ≤ (N : ℝ) ^ σ₂)
    (hR : R₁ < R₂) (hQ : Q₁ < Q₂)
    (hR2_Nv : (R₂ : ℝ) ≤ (N : ℝ) ^ v)
    (hQ2_1u : (Q₂ : ℝ) ≤ (N : ℝ) ^ (1 - u))
    (hR2Q2_N : (R₂ : ℝ) * (Q₂ : ℝ) ≤ (N : ℝ))
    (hF0_lo : (1 / 2 : ℝ) * L ^ E_F0 ≤ (F₀ : ℝ))
    (hF0_hi : (F₀ : ℝ) ≤ L ^ E_F0)
    (hKc_hi : (K_cut : ℝ) ≤ L ^ 3) (hK_hi : (K : ℝ) ≤ L ^ E_K) :
    let X_scale : ℝ := (N : ℝ) ^ (1 / 20000 : ℝ)
    let W_osc : ℝ := 24 * (K_cut : ℝ) * (K : ℝ)
    let M_τ1 : ℝ := C_τ1 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let M_τ2 : ℝ := C_τ2 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let M_τ4 : ℝ := C_τ4 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let Msw_R : ℝ := (3 : ℝ) ^ A_sw * M_sw * (R₂ : ℝ) / L ^ A_sw
    (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
        ((4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * L_τ')) *
            (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 5 +
          (((R₂ - R₁ : ℕ) : ℝ) / L_τ') * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 4)) ≤
      (10 ^ 9 : ℝ) * (L ^ 7 * (N : ℝ) ^ 2 / L_τ' +
        L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by
  intro X_scale W_osc M_τ1 M_τ2 M_τ4 Msw_R
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (show 0 < D₁ by omega)
  have hD0_pos : (0 : ℝ) < ((D₁ / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < D₁ / 2 by omega)
  have hD_div : (2 * (D₁ : ℝ)) / ((D₁ / 2 : ℕ) : ℝ) ≤ 6 := by
    rw [div_le_iff₀ hD0_pos]
    have : 2 * D₁ ≤ 6 * (D₁ / 2) := by omega
    exact_mod_cast this
  have hLR_R2 : ((R₂ - R₁ : ℕ) : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast Nat.sub_le R₂ R₁
  have hLQ_Q2 : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast Nat.sub_le Q₂ Q₁
  have hLQ_pos : (0 : ℝ) < ((Q₂ - Q₁ : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q₂ - Q₁ by omega)
  have hLRLQ_N : ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (N : ℝ) :=
    (mul_le_mul hLR_R2 hLQ_Q2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hR2Q2_N
  have hD1_leN : (D₁ : ℝ) ≤ (N : ℝ) :=
    hD1_N.trans ((Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith : σ₁ ≤ 1)).trans
      (by rw [Real.rpow_one]))
  have hB_leN : (B : ℝ) ≤ (N : ℝ) :=
    hB_N.trans ((Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith : σ₂ ≤ 1)).trans
      (by rw [Real.rpow_one]))
  have hR2_leN : (R₂ : ℝ) ≤ (N : ℝ) :=
    hR2_Nv.trans ((Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith : v ≤ 1)).trans
      (by rw [Real.rpow_one]))
  have hN6_log : ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ 6 → Real.log (M : ℝ) ≤ 6 * L := by
    intro M hM1 hMN6
    calc Real.log (M : ℝ) ≤ Real.log ((N : ℝ) ^ 6) := Real.log_le_log (by exact_mod_cast hM1) hMN6
      _ = 6 * L := by rw [Real.log_pow, hLN]; ring
  have h6DB_N6 : ((6 * D₁ * B : ℕ) : ℝ) ≤ (N : ℝ) ^ 6 := by
    push_cast
    have h6 : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 6 ≤ N by omega)
    calc 6 * (D₁ : ℝ) * (B : ℝ) ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) := by
          apply mul_le_mul
          · exact mul_le_mul h6 hD1_leN (by positivity) (by positivity)
          · exact hB_leN
          · positivity
          · positivity
      _ ≤ (N : ℝ) ^ 6 := by
          calc (N : ℝ) * (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 3 := by ring
            _ ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hNR1 (by omega)
  have h36_DB : 3 * D₁ * B ≤ 6 * D₁ * B :=
    Nat.mul_le_mul_right B (Nat.mul_le_mul_right D₁ (by omega))
  have h3DB_N6 : ((3 * D₁ * B : ℕ) : ℝ) ≤ (N : ℝ) ^ 6 :=
    (by exact_mod_cast h36_DB : ((3 * D₁ * B : ℕ) : ℝ) ≤ ((6 * D₁ * B : ℕ) : ℝ)).trans h6DB_N6
  have hB4R2_N6 : ((B ^ 4 * R₂ : ℕ) : ℝ) ≤ (N : ℝ) ^ 6 := by
    push_cast
    calc (B : ℝ) ^ 4 * (R₂ : ℝ) ≤ (N : ℝ) ^ 4 * (N : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_leN 4) hR2_leN (by positivity) (by positivity)
      _ ≤ (N : ℝ) ^ 6 := by
          calc (N : ℝ) ^ 4 * (N : ℝ) = (N : ℝ) ^ 5 := by ring
            _ ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hNR1 (by omega)
  have hlogB_1 : 1 + Real.log (B : ℝ) ≤ 2 * L := by
    have : Real.log (B : ℝ) ≤ L := by
      rw [hLN]; exact Real.log_le_log (by exact_mod_cast hB) hB_leN
    linarith
  have hlog3DB_1 : 1 + Real.log ((3 * D₁ * B : ℕ) : ℝ) ≤ 7 * L :=
    (two_log_add_one_le (by exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB))
      (hN6_log _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB) h3DB_N6) (by linarith)).2.2.1
  have hlog6DB_pair := two_log_add_one_le
    (by exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB))
    (hN6_log _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB) h6DB_N6) (by linarith)
  have hlog2_6DB : ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) ≤ 18 * L := by
    have := nat_log2_add_one_le_three_log
      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB)
      (hN6_log _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB) h6DB_N6) (by linarith)
    linarith
  have hlog2_3DB : ((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) ≤ 18 * L := by
    have hle : ((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right h36_DB) 1
    exact hle.trans hlog2_6DB
  have hlogR2_6 : 2 * Real.log (R₂ : ℝ) + 6 ≤ 8 * L := by
    have : Real.log (R₂ : ℝ) ≤ L := by
      rw [hLN]; exact Real.log_le_log (by exact_mod_cast (show 1 ≤ R₂ by omega)) hR2_leN
    linarith
  have hlogB4R2_1 : 1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ) ≤ 7 * L :=
    (two_log_add_one_le
      (by exact_mod_cast Nat.mul_pos (pow_pos hB 4) (show 0 < R₂ by omega))
      (hN6_log _ (Nat.mul_pos (pow_pos hB 4) (show 0 < R₂ by omega)) hB4R2_N6) (by linarith)).2.2.1
  have hlog3D_1 : 1 + Real.log ((3 * D₁ : ℕ) : ℝ) ≤ 7 * L := by
    have hle : ((3 * D₁ : ℕ) : ℝ) ≤ ((3 * D₁ * B : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right (3 * D₁) hB
    exact (add_le_add_right (Real.log_le_log (by positivity) hle) 1).trans hlog3DB_1
  have hlogBR2_6 : 2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6 ≤ 18 * L := by
    have hle : ((B * R₂ : ℕ) : ℝ) ≤ ((B ^ 4 * R₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right R₂ (Nat.le_self_pow (by omega) B)
    have h1 : Real.log ((B * R₂ : ℕ) : ℝ) ≤ 6 * L :=
      (Real.log_le_log (by exact_mod_cast Nat.mul_pos hB (show 0 < R₂ by omega)) hle).trans
        (hN6_log _ (Nat.mul_pos (pow_pos hB 4) (show 0 < R₂ by omega)) hB4R2_N6)
    linarith
  have hWosc_sq : W_osc ^ 2 ≤ 576 * L ^ (2 * E_K + 6) := by
    have hW : W_osc ≤ 24 * L ^ (E_K + 3) := by
      dsimp [W_osc]
      calc 24 * (K_cut : ℝ) * (K : ℝ) ≤ 24 * (L ^ 3 * L ^ E_K) := by
            have := mul_le_mul hKc_hi hK_hi (Nat.cast_nonneg _) (by positivity)
            linarith
        _ = 24 * L ^ (E_K + 3) := by rw [← pow_add, add_comm]
    calc W_osc ^ 2 ≤ (24 * L ^ (E_K + 3)) ^ 2 := pow_le_pow_left₀ (by dsimp [W_osc]; positivity) hW 2
      _ = 576 * L ^ (2 * E_K + 6) := by rw [mul_pow, ← pow_mul]; ring_nf
  have hL_pow_mono : ∀ {a b : ℕ}, a ≤ b → L ^ a ≤ L ^ b :=
    fun hab => pow_le_pow_right₀ (by linarith) hab
  have hDLQ2LR : (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ≤
      (N : ℝ) ^ (1999 / 1000 : ℝ) := by
    calc (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ)
        = (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ σ₁ * (N : ℝ) ^ (1 - u) * (N : ℝ) := by
          apply mul_le_mul
          · exact mul_le_mul hD1_N (hLQ_Q2.trans hQ2_1u) (Nat.cast_nonneg _) (by positivity)
          · exact hLRLQ_N
          · positivity
          · positivity
      _ = (N : ℝ) ^ (σ₁ + (1 - u) + 1) := by
          rw [Real.rpow_add hNR_pos (σ₁ + (1 - u)) 1, Real.rpow_one, Real.rpow_add hNR_pos σ₁ (1 - u)]
      _ ≤ (N : ℝ) ^ (1999 / 1000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
  have hLQ2LR2 : ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    calc ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2
        = (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2 := by ring
      _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hLRLQ_N 2
  have hlog_head : (1 + Real.log (B : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
    calc _ ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hB : (1 : ℝ) ≤ B)]) hlogB_1 2
      _ = 4 * L ^ 2 := by ring
  -- Piece 2 (`(2 * D₁) * L_Q * A2`):
  have hP2 : (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
        ((4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * L_τ')) *
            (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 5 +
          (((R₂ - R₁ : ℕ) : ℝ) / L_τ') * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 4)) ≤
      (10 ^ 9 : ℝ) * (L ^ 7 * (N : ℝ) ^ 2 / L_τ' +
        L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by
    have h3DB1 : (1 : ℝ) ≤ ((3 * D₁ * B : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB)
    have hp5 : (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 5 ≤ 16807 * L ^ 5 := by
      calc _ ≤ (7 * L) ^ 5 := pow_le_pow_left₀ (by linarith [Real.log_nonneg h3DB1]) hlog3DB_1 5
        _ = 16807 * L ^ 5 := by ring
    have hp4 : (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 4 ≤ 2401 * L ^ 4 := by
      calc _ ≤ (7 * L) ^ 4 := pow_le_pow_left₀ (by linarith [Real.log_nonneg h3DB1]) hlog3DB_1 4
        _ = 2401 * L ^ 4 := by ring
    have h1Lτ : 1 / L_τ' ≤ L_τ' := by
      have : 1 / L_τ' ≤ 1 := div_le_one_of_le₀ hLτ' (by positivity)
      linarith
    have ha : (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (4 * L ^ 2) *
        ((4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * L_τ')) * (16807 * L ^ 5)) ≤
        (10 ^ 9 : ℝ) * (L ^ 7 * (N : ℝ) ^ 2 / L_τ') := by
      calc _ = (268912 * L ^ 7 / L_τ') * ((2 * (D₁ : ℝ)) / ((D₁ / 2 : ℕ) : ℝ)) *
              (((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ (268912 * L ^ 7 / L_τ') * 6 * (N : ℝ) ^ 2 := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hD_div (by positivity)
            · exact hLQ2LR2
            · positivity
            · positivity
        _ = 1613472 * (L ^ 7 * (N : ℝ) ^ 2 / L_τ') := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hb : (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (4 * L ^ 2) *
        ((((R₂ - R₁ : ℕ) : ℝ) / L_τ') * (2401 * L ^ 4)) ≤
        (10 ^ 9 : ℝ) * (L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by
      have hL6 : L ^ 6 ≤ L ^ (2 * E_K + 15) := hL_pow_mono (by omega)
      calc _ = 19208 * (1 / L_τ') * L ^ 6 *
              ((D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ)) := by ring
        _ ≤ 19208 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by
            apply mul_le_mul
            · apply mul_le_mul _ hL6 (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left h1Lτ (by norm_num)
            · exact hDLQ2LR
            · positivity
            · positivity
        _ ≤ _ := by
            have : (0 : ℝ) ≤ L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by positivity
            linarith
    calc _ ≤ (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
          (((Q₂ - Q₁ : ℕ) : ℝ) * (4 * L ^ 2) *
            ((4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * L_τ')) * (16807 * L ^ 5) +
              (((R₂ - R₁ : ℕ) : ℝ) / L_τ') * (2401 * L ^ 4))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hlog_head (Nat.cast_nonneg _)
          · exact add_le_add
              (mul_le_mul_of_nonneg_left hp5 (by positivity))
              (mul_le_mul_of_nonneg_left hp4 (by positivity))
          · positivity
          · positivity
      _ = (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (4 * L ^ 2) *
            ((4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * L_τ')) * (16807 * L ^ 5)) +
          (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (4 * L ^ 2) *
            ((((R₂ - R₁ : ℕ) : ℝ) / L_τ') * (2401 * L ^ 4)) := by ring
      _ ≤ _ := by linarith
  exact hP2

private lemma range2_partB
    {N R₁ R₂ Q₁ Q₂ D₁ B F₀ K_cut K : ℕ}
    {u v σ₁ σ₂ L C_dyad M_box L_τ' C_τ1 C_τ2 C_τ4 M_sw : ℝ}
    {E_K E_F0 A_sw : ℕ}
    (hN : 64 ≤ N) (hL : 10 ≤ L) (hLN : L = Real.log (N : ℝ))
    (_hu_lo : 1087 / 2500 ≤ u) (huv : u < v) (hv_hi : v ≤ 1 / 2)
    (hσ₁_hi : σ₁ ≤ u - 4 / 1000) (hσ₂_hi : σ₂ ≤ 1 / 10)
    (hbudget : (5 / 2) * σ₂ + (1 / 2) * σ₁ + (5 / 4) * v ≤ 996 / 1000)
    (hCdyad : 0 < C_dyad) (hMbox : 1 ≤ M_box) (hLτ' : 1 ≤ L_τ')
    (hCτ1 : 0 < C_τ1) (hCτ2 : 0 < C_τ2) (hCτ4 : 1 ≤ C_τ4) (hMsw : 0 < M_sw)
    (hD₁ : 4 ≤ D₁) (hD1_N : (D₁ : ℝ) ≤ (N : ℝ) ^ σ₁)
    (hB : 1 ≤ B) (hB_N : (B : ℝ) ≤ (N : ℝ) ^ σ₂)
    (hR : R₁ < R₂) (hQ : Q₁ < Q₂)
    (hR2_Nv : (R₂ : ℝ) ≤ (N : ℝ) ^ v)
    (hQ2_1u : (Q₂ : ℝ) ≤ (N : ℝ) ^ (1 - u))
    (hR2Q2_N : (R₂ : ℝ) * (Q₂ : ℝ) ≤ (N : ℝ))
    (hF0_lo : (1 / 2 : ℝ) * L ^ E_F0 ≤ (F₀ : ℝ))
    (hF0_hi : (F₀ : ℝ) ≤ L ^ E_F0)
    (hKc_hi : (K_cut : ℝ) ≤ L ^ 3) (hK_hi : (K : ℝ) ≤ L ^ E_K) :
    let X_scale : ℝ := (N : ℝ) ^ (1 / 20000 : ℝ)
    let W_osc : ℝ := 24 * (K_cut : ℝ) * (K : ℝ)
    let M_τ1 : ℝ := C_τ1 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let M_τ2 : ℝ := C_τ2 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let M_τ4 : ℝ := C_τ4 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let Msw_R : ℝ := (3 : ℝ) ^ A_sw * M_sw * (R₂ : ℝ) / L ^ A_sw
    ((2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (M_τ1 * X_scale ^ 3 * W_osc ^ 2 * (B : ℝ) ^ 2 *
        (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
        (2 * Real.log (R₂ : ℝ) + 6)) ≤
      (10 ^ 8 : ℝ) * C_τ1 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) ∧
    ((2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
        (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
        ((B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) +
         ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * Real.sqrt (((Q₂ - Q₁ : ℕ) : ℝ) / (D₁ : ℝ)) +
         (((R₂ - R₁ : ℕ) : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ)) *
           (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ)))) ≤
      (10 ^ 8 : ℝ) * C_τ4 ^ 4 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by
  intro X_scale W_osc M_τ1 M_τ2 M_τ4 Msw_R
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (show 0 < D₁ by omega)
  have hD0_pos : (0 : ℝ) < ((D₁ / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < D₁ / 2 by omega)
  have hD_div : (2 * (D₁ : ℝ)) / ((D₁ / 2 : ℕ) : ℝ) ≤ 6 := by
    rw [div_le_iff₀ hD0_pos]
    have : 2 * D₁ ≤ 6 * (D₁ / 2) := by omega
    exact_mod_cast this
  have hLR_R2 : ((R₂ - R₁ : ℕ) : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast Nat.sub_le R₂ R₁
  have hLQ_Q2 : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast Nat.sub_le Q₂ Q₁
  have hLQ_pos : (0 : ℝ) < ((Q₂ - Q₁ : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q₂ - Q₁ by omega)
  have hLRLQ_N : ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (N : ℝ) :=
    (mul_le_mul hLR_R2 hLQ_Q2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hR2Q2_N
  have hD1_leN : (D₁ : ℝ) ≤ (N : ℝ) :=
    hD1_N.trans ((Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith : σ₁ ≤ 1)).trans
      (by rw [Real.rpow_one]))
  have hB_leN : (B : ℝ) ≤ (N : ℝ) :=
    hB_N.trans ((Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith : σ₂ ≤ 1)).trans
      (by rw [Real.rpow_one]))
  have hR2_leN : (R₂ : ℝ) ≤ (N : ℝ) :=
    hR2_Nv.trans ((Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith : v ≤ 1)).trans
      (by rw [Real.rpow_one]))
  have hN6_log : ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ 6 → Real.log (M : ℝ) ≤ 6 * L := by
    intro M hM1 hMN6
    calc Real.log (M : ℝ) ≤ Real.log ((N : ℝ) ^ 6) := Real.log_le_log (by exact_mod_cast hM1) hMN6
      _ = 6 * L := by rw [Real.log_pow, hLN]; ring
  have h6DB_N6 : ((6 * D₁ * B : ℕ) : ℝ) ≤ (N : ℝ) ^ 6 := by
    push_cast
    have h6 : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 6 ≤ N by omega)
    calc 6 * (D₁ : ℝ) * (B : ℝ) ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) := by
          apply mul_le_mul
          · exact mul_le_mul h6 hD1_leN (by positivity) (by positivity)
          · exact hB_leN
          · positivity
          · positivity
      _ ≤ (N : ℝ) ^ 6 := by
          calc (N : ℝ) * (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 3 := by ring
            _ ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hNR1 (by omega)
  have h36_DB : 3 * D₁ * B ≤ 6 * D₁ * B :=
    Nat.mul_le_mul_right B (Nat.mul_le_mul_right D₁ (by omega))
  have h3DB_N6 : ((3 * D₁ * B : ℕ) : ℝ) ≤ (N : ℝ) ^ 6 :=
    (by exact_mod_cast h36_DB : ((3 * D₁ * B : ℕ) : ℝ) ≤ ((6 * D₁ * B : ℕ) : ℝ)).trans h6DB_N6
  have hB4R2_N6 : ((B ^ 4 * R₂ : ℕ) : ℝ) ≤ (N : ℝ) ^ 6 := by
    push_cast
    calc (B : ℝ) ^ 4 * (R₂ : ℝ) ≤ (N : ℝ) ^ 4 * (N : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_leN 4) hR2_leN (by positivity) (by positivity)
      _ ≤ (N : ℝ) ^ 6 := by
          calc (N : ℝ) ^ 4 * (N : ℝ) = (N : ℝ) ^ 5 := by ring
            _ ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hNR1 (by omega)
  have hlogB_1 : 1 + Real.log (B : ℝ) ≤ 2 * L := by
    have : Real.log (B : ℝ) ≤ L := by
      rw [hLN]; exact Real.log_le_log (by exact_mod_cast hB) hB_leN
    linarith
  have hlog3DB_1 : 1 + Real.log ((3 * D₁ * B : ℕ) : ℝ) ≤ 7 * L :=
    (two_log_add_one_le (by exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB))
      (hN6_log _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB) h3DB_N6) (by linarith)).2.2.1
  have hlog6DB_pair := two_log_add_one_le
    (by exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB))
    (hN6_log _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB) h6DB_N6) (by linarith)
  have hlog2_6DB : ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) ≤ 18 * L := by
    have := nat_log2_add_one_le_three_log
      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB)
      (hN6_log _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB) h6DB_N6) (by linarith)
    linarith
  have hlog2_3DB : ((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) ≤ 18 * L := by
    have hle : ((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right h36_DB) 1
    exact hle.trans hlog2_6DB
  have hlogR2_6 : 2 * Real.log (R₂ : ℝ) + 6 ≤ 8 * L := by
    have : Real.log (R₂ : ℝ) ≤ L := by
      rw [hLN]; exact Real.log_le_log (by exact_mod_cast (show 1 ≤ R₂ by omega)) hR2_leN
    linarith
  have hlogB4R2_1 : 1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ) ≤ 7 * L :=
    (two_log_add_one_le
      (by exact_mod_cast Nat.mul_pos (pow_pos hB 4) (show 0 < R₂ by omega))
      (hN6_log _ (Nat.mul_pos (pow_pos hB 4) (show 0 < R₂ by omega)) hB4R2_N6) (by linarith)).2.2.1
  have hlog3D_1 : 1 + Real.log ((3 * D₁ : ℕ) : ℝ) ≤ 7 * L := by
    have hle : ((3 * D₁ : ℕ) : ℝ) ≤ ((3 * D₁ * B : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right (3 * D₁) hB
    exact (add_le_add_right (Real.log_le_log (by positivity) hle) 1).trans hlog3DB_1
  have hlogBR2_6 : 2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6 ≤ 18 * L := by
    have hle : ((B * R₂ : ℕ) : ℝ) ≤ ((B ^ 4 * R₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right R₂ (Nat.le_self_pow (by omega) B)
    have h1 : Real.log ((B * R₂ : ℕ) : ℝ) ≤ 6 * L :=
      (Real.log_le_log (by exact_mod_cast Nat.mul_pos hB (show 0 < R₂ by omega)) hle).trans
        (hN6_log _ (Nat.mul_pos (pow_pos hB 4) (show 0 < R₂ by omega)) hB4R2_N6)
    linarith
  have hWosc_sq : W_osc ^ 2 ≤ 576 * L ^ (2 * E_K + 6) := by
    have hW : W_osc ≤ 24 * L ^ (E_K + 3) := by
      dsimp [W_osc]
      calc 24 * (K_cut : ℝ) * (K : ℝ) ≤ 24 * (L ^ 3 * L ^ E_K) := by
            have := mul_le_mul hKc_hi hK_hi (Nat.cast_nonneg _) (by positivity)
            linarith
        _ = 24 * L ^ (E_K + 3) := by rw [← pow_add, add_comm]
    calc W_osc ^ 2 ≤ (24 * L ^ (E_K + 3)) ^ 2 := pow_le_pow_left₀ (by dsimp [W_osc]; positivity) hW 2
      _ = 576 * L ^ (2 * E_K + 6) := by rw [mul_pow, ← pow_mul]; ring_nf
  have hL_pow_mono : ∀ {a b : ℕ}, a ≤ b → L ^ a ≤ L ^ b :=
    fun hab => pow_le_pow_right₀ (by linarith) hab
  have hDLQ2LR : (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ≤
      (N : ℝ) ^ (1999 / 1000 : ℝ) := by
    calc (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ)
        = (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ σ₁ * (N : ℝ) ^ (1 - u) * (N : ℝ) := by
          apply mul_le_mul
          · exact mul_le_mul hD1_N (hLQ_Q2.trans hQ2_1u) (Nat.cast_nonneg _) (by positivity)
          · exact hLRLQ_N
          · positivity
          · positivity
      _ = (N : ℝ) ^ (σ₁ + (1 - u) + 1) := by
          rw [Real.rpow_add hNR_pos (σ₁ + (1 - u)) 1, Real.rpow_one, Real.rpow_add hNR_pos σ₁ (1 - u)]
      _ ≤ (N : ℝ) ^ (1999 / 1000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
  have hLQ2LR2 : ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    calc ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2
        = (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2 := by ring
      _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hLRLQ_N 2
  have hlog_head : (1 + Real.log (B : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
    calc _ ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hB : (1 : ℝ) ≤ B)]) hlogB_1 2
      _ = 4 * L ^ 2 := by ring
  -- Common helper `(R₂ - R₁) * √R₂ + R₂ ≤ 2 * R₂ * (N : ℝ)^(v / 2)`:
  have hR_32 : ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ) ≤
      2 * (R₂ : ℝ) * (N : ℝ) ^ (v / 2) := by
    have hs1 : (1 : ℝ) ≤ Real.sqrt (R₂ : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ R₂ by omega))
    have hs2 : Real.sqrt (R₂ : ℝ) ≤ (N : ℝ) ^ (v / 2) := by
      calc Real.sqrt (R₂ : ℝ) ≤ Real.sqrt ((N : ℝ) ^ v) := Real.sqrt_le_sqrt hR2_Nv
        _ = (N : ℝ) ^ (v / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNR_pos.le]; ring_nf
    calc ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)
        ≤ (R₂ : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ) * Real.sqrt (R₂ : ℝ) := by
          nlinarith only [hLR_R2, hs1, show (0 : ℝ) ≤ (R₂ : ℝ) from Nat.cast_nonneg R₂, Real.sqrt_nonneg (R₂ : ℝ)]
      _ = 2 * (R₂ : ℝ) * Real.sqrt (R₂ : ℝ) := by ring
      _ ≤ 2 * (R₂ : ℝ) * (N : ℝ) ^ (v / 2) :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
  have hX3 : X_scale ^ 3 = (N : ℝ) ^ (3 / 20000 : ℝ) := by
    dsimp [X_scale]; rw [← Real.rpow_natCast, ← Real.rpow_mul hNR_pos.le]; norm_num
  -- Piece 3 (`(2 * D₁) * L_Q * A3`, `Wdiag`):
  have hP3 : (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (M_τ1 * X_scale ^ 3 * W_osc ^ 2 * (B : ℝ) ^ 2 *
        (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
        (2 * Real.log (R₂ : ℝ) + 6)) ≤
      (10 ^ 8 : ℝ) * C_τ1 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by
    have hN_exp : (N : ℝ) ^ (1 / 50000 : ℝ) * (N : ℝ) ^ (3 / 20000 : ℝ) *
        (D₁ : ℝ) * ((B : ℝ) ^ 2) * (((Q₂ - Q₁ : ℕ) : ℝ) * (R₂ : ℝ)) * (N : ℝ) ^ (v / 2) ≤
        (N : ℝ) ^ (1999 / 1000 : ℝ) := by
      have hB2 : (B : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 * σ₂) := by
        calc (B : ℝ) ^ 2 ≤ ((N : ℝ) ^ σ₂) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_N 2
          _ = (N : ℝ) ^ (2 * σ₂) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNR_pos.le]; ring_nf
      have hQR : ((Q₂ - Q₁ : ℕ) : ℝ) * (R₂ : ℝ) ≤ (N : ℝ) :=
        (mul_le_mul_of_nonneg_right hLQ_Q2 (Nat.cast_nonneg _)).trans (by linarith [hR2Q2_N])
      calc _ ≤ (N : ℝ) ^ (1 / 50000 : ℝ) * (N : ℝ) ^ (3 / 20000 : ℝ) *
              (N : ℝ) ^ σ₁ * (N : ℝ) ^ (2 * σ₂) * (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (v / 2) := by
            rw [Real.rpow_one]
            apply mul_le_mul_of_nonneg_right
            · apply mul_le_mul _ hQR (by positivity) (by positivity)
              apply mul_le_mul _ hB2 (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left hD1_N (by positivity)
            · positivity
        _ = (N : ℝ) ^ ((1 / 50000 : ℝ) + 3 / 20000 + σ₁ + 2 * σ₂ + 1 + v / 2) := by
            simp only [← Real.rpow_add hNR_pos]
        _ ≤ (N : ℝ) ^ (1999 / 1000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
    have hL_7_15 : L ^ (2 * E_K + 7) ≤ L_τ' * L ^ (2 * E_K + 15) := by
      calc L ^ (2 * E_K + 7) = 1 * L ^ (2 * E_K + 7) := (one_mul _).symm
        _ ≤ L_τ' * L ^ (2 * E_K + 15) := mul_le_mul hLτ' (hL_pow_mono (by omega)) (by positivity) (by positivity)
    dsimp [M_τ1]
    rw [hX3]
    calc (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
          (C_τ1 * (N : ℝ) ^ (1 / 50000 : ℝ) * (N : ℝ) ^ (3 / 20000 : ℝ) * W_osc ^ 2 * (B : ℝ) ^ 2 *
            (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
            (2 * Real.log (R₂ : ℝ) + 6))
        ≤ (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
          (C_τ1 * (N : ℝ) ^ (1 / 50000 : ℝ) * (N : ℝ) ^ (3 / 20000 : ℝ) * (576 * L ^ (2 * E_K + 6)) *
            (B : ℝ) ^ 2 * (2 * (R₂ : ℝ) * (N : ℝ) ^ (v / 2)) * (8 * L)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul _ hlogR2_6 (by linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ R₂ by omega) : (1 : ℝ) ≤ R₂)]) (by positivity)
          apply mul_le_mul _ hR_32 (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hWosc_sq (by positivity)
      _ = 18432 * C_τ1 * L ^ (2 * E_K + 7) *
            ((N : ℝ) ^ (1 / 50000 : ℝ) * (N : ℝ) ^ (3 / 20000 : ℝ) *
              (D₁ : ℝ) * ((B : ℝ) ^ 2) * (((Q₂ - Q₁ : ℕ) : ℝ) * (R₂ : ℝ)) * (N : ℝ) ^ (v / 2)) := by
          rw [pow_succ]; ring
      _ ≤ 18432 * C_τ1 * (L_τ' * L ^ (2 * E_K + 15)) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hL_7_15 (by positivity)
          · exact hN_exp
          · positivity
          · positivity
      _ ≤ _ := by
          have : (0 : ℝ) ≤ C_τ1 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by positivity
          linarith
  -- Piece 4 (`(2 * D₁) * L_Q * A4`, `Woff`):
  have hP4 : (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
        (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
        ((B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) +
         ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * Real.sqrt (((Q₂ - Q₁ : ℕ) : ℝ) / (D₁ : ℝ)) +
         (((R₂ - R₁ : ℕ) : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ)) *
           (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ)))) ≤
      (10 ^ 8 : ℝ) * C_τ4 ^ 4 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by
    have hM4 : M_τ4 ^ 4 * X_scale ^ 3 = C_τ4 ^ 4 * (N : ℝ) ^ (23 / 100000 : ℝ) := by
      dsimp [M_τ4]; rw [hX3, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 50000 : ℝ)) 4,
        ← Real.rpow_mul hNR_pos.le, mul_assoc, ← Real.rpow_add hNR_pos]; norm_num
    have hB2 : (B : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 * σ₂) := by
      calc (B : ℝ) ^ 2 ≤ ((N : ℝ) ^ σ₂) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_N 2
        _ = (N : ℝ) ^ (2 * σ₂) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNR_pos.le]; ring_nf
    have hsqrtD : Real.sqrt (D₁ : ℝ) ≤ (N : ℝ) ^ (σ₁ / 2) := by
      calc Real.sqrt (D₁ : ℝ) ≤ Real.sqrt ((N : ℝ) ^ σ₁) := Real.sqrt_le_sqrt hD1_N
        _ = (N : ℝ) ^ (σ₁ / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNR_pos.le]; ring_nf
    have h4a : (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * ((B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ)) ≤
        (N : ℝ) ^ (1998 / 1000 : ℝ) := by
      calc (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * ((B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ))
          = (D₁ : ℝ) * (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) := by ring
        _ ≤ (N : ℝ) ^ σ₁ * (N : ℝ) ^ (2 * σ₂) * (N : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
            exact mul_le_mul (mul_le_mul hD1_N hB2 (by positivity) (by positivity))
              hLRLQ_N (by positivity) (by positivity)
        _ = (N : ℝ) ^ (σ₁ + 2 * σ₂ + 1) := by simp only [← Real.rpow_add hNR_pos]
        _ ≤ (N : ℝ) ^ (1998 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
    have h4b : (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) *
        (((R₂ - R₁ : ℕ) : ℝ) ^ 2 * Real.sqrt (((Q₂ - Q₁ : ℕ) : ℝ) / (D₁ : ℝ))) ≤
        (N : ℝ) ^ (1998 / 1000 : ℝ) := by
      have hid : (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) *
          (((R₂ - R₁ : ℕ) : ℝ) ^ 2 * Real.sqrt (((Q₂ - Q₁ : ℕ) : ℝ) / (D₁ : ℝ))) =
          Real.sqrt (D₁ : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) *
            Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) *
            Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) := by
        have hsD_pos : 0 < Real.sqrt (D₁ : ℝ) := Real.sqrt_pos.mpr hD1_pos
        have hD_div_s : (D₁ : ℝ) / Real.sqrt (D₁ : ℝ) = Real.sqrt (D₁ : ℝ) := by
          rw [div_eq_iff hsD_pos.ne', Real.mul_self_sqrt hD1_pos.le]
        rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
        calc (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) *
              (((R₂ - R₁ : ℕ) : ℝ) ^ 2 * (Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) / Real.sqrt (D₁ : ℝ)))
            = ((D₁ : ℝ) / Real.sqrt (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
                ((R₂ - R₁ : ℕ) : ℝ) * ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) := by ring
          _ = Real.sqrt (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * ((R₂ - R₁ : ℕ) : ℝ) *
                (Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ)) *
                Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) := by
              rw [hD_div_s, Real.mul_self_sqrt (Nat.cast_nonneg (R₂ - R₁))]
          _ = _ := by ring
      rw [hid]
      have hsN : Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hLRLQ_N
      have hsR : Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) ≤ (N : ℝ) ^ (v / 2) := by
        calc Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) ^ v) :=
              Real.sqrt_le_sqrt (hLR_R2.trans hR2_Nv)
          _ = (N : ℝ) ^ (v / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNR_pos.le]; ring_nf
      calc _ ≤ (N : ℝ) ^ (σ₁ / 2) * (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (v / 2) := by
            rw [Real.rpow_one]
            apply mul_le_mul _ hsR (Real.sqrt_nonneg _) (by positivity)
            apply mul_le_mul _ hsN (Real.sqrt_nonneg _) (by positivity)
            exact mul_le_mul hsqrtD hLRLQ_N (by positivity) (by positivity)
        _ = (N : ℝ) ^ (σ₁ / 2 + 1 + 1 / 2 + v / 2) := by simp only [← Real.rpow_add hNR_pos]
        _ ≤ (N : ℝ) ^ (1998 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
    have h4c : (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) *
        ((((R₂ - R₁ : ℕ) : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ)) *
          (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ))) ≤
        (N : ℝ) ^ (1998 / 1000 : ℝ) := by
      have hid : (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) *
          ((((R₂ - R₁ : ℕ) : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ)) *
            (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ))) =
          Real.sqrt (D₁ : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) *
            ((R₂ - R₁ : ℕ) : ℝ) * (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) *
            Real.sqrt (Real.sqrt (R₂ : ℝ)) := by
        have hsD_pos : 0 < Real.sqrt (D₁ : ℝ) := Real.sqrt_pos.mpr hD1_pos
        have hD_div_s : (D₁ : ℝ) / Real.sqrt (D₁ : ℝ) = Real.sqrt (D₁ : ℝ) := by
          rw [div_eq_iff hsD_pos.ne', Real.mul_self_sqrt hD1_pos.le]
        calc (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) *
              ((((R₂ - R₁ : ℕ) : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ)) *
                (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ)))
            = ((D₁ : ℝ) / Real.sqrt (D₁ : ℝ)) * (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) *
                ((R₂ - R₁ : ℕ) : ℝ) * (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) *
                Real.sqrt (Real.sqrt (R₂ : ℝ)) := by ring
          _ = _ := by rw [hD_div_s]
      rw [hid]
      have hsB : Real.sqrt (B : ℝ) ≤ (N : ℝ) ^ (σ₂ / 2) := by
        calc Real.sqrt (B : ℝ) ≤ Real.sqrt ((N : ℝ) ^ σ₂) := Real.sqrt_le_sqrt hB_N
          _ = (N : ℝ) ^ (σ₂ / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNR_pos.le]; ring_nf
      have hs4R : Real.sqrt (Real.sqrt (R₂ : ℝ)) ≤ (N : ℝ) ^ (v / 4) := by
        calc Real.sqrt (Real.sqrt (R₂ : ℝ)) ≤ Real.sqrt (Real.sqrt ((N : ℝ) ^ v)) :=
              Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hR2_Nv)
          _ = (N : ℝ) ^ (v / 4) := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hNR_pos.le,
                  ← Real.rpow_mul hNR_pos.le]; ring_nf
      calc _ ≤ (N : ℝ) ^ (σ₁ / 2) * (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ v *
              (N : ℝ) ^ (2 * σ₂) * (N : ℝ) ^ (σ₂ / 2) * (N : ℝ) ^ (v / 4) := by
            rw [Real.rpow_one]
            apply mul_le_mul _ hs4R (Real.sqrt_nonneg _) (by positivity)
            apply mul_le_mul _ hsB (Real.sqrt_nonneg _) (by positivity)
            apply mul_le_mul _ hB2 (sq_nonneg _) (by positivity)
            apply mul_le_mul _ (hLR_R2.trans hR2_Nv) (Nat.cast_nonneg _) (by positivity)
            exact mul_le_mul hsqrtD hLRLQ_N (by positivity) (by positivity)
        _ = (N : ℝ) ^ (σ₁ / 2 + 1 + v + 2 * σ₂ + σ₂ / 2 + v / 4) := by
            simp only [← Real.rpow_add hNR_pos]
        _ ≤ (N : ℝ) ^ (1998 / 1000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
    have hN_tot : (N : ℝ) ^ (23 / 100000 : ℝ) * (3 * (N : ℝ) ^ (1998 / 1000 : ℝ)) ≤
        3 * (N : ℝ) ^ (1999 / 1000 : ℝ) := by
      calc (N : ℝ) ^ (23 / 100000 : ℝ) * (3 * (N : ℝ) ^ (1998 / 1000 : ℝ))
          = 3 * ((N : ℝ) ^ (23 / 100000 : ℝ) * (N : ℝ) ^ (1998 / 1000 : ℝ)) := by ring
        _ = 3 * (N : ℝ) ^ (199823 / 100000 : ℝ) := by rw [← Real.rpow_add hNR_pos]; norm_num
        _ ≤ 3 * (N : ℝ) ^ (1999 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num)) (by norm_num)
    have hlog2_B4 : (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 ≤ 49 * L ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((B ^ 4 * R₂ : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (pow_pos hB 4) (show 0 < R₂ by omega)
      calc _ ≤ (7 * L) ^ 2 := pow_le_pow_left₀ (by linarith [Real.log_nonneg h1]) hlogB4R2_1 2
        _ = 49 * L ^ 2 := by ring
    have hL_8_15 : L ^ (2 * E_K + 8) ≤ L_τ' * L ^ (2 * E_K + 15) := by
      calc L ^ (2 * E_K + 8) = 1 * L ^ (2 * E_K + 8) := (one_mul _).symm
        _ ≤ L_τ' * L ^ (2 * E_K + 15) := mul_le_mul hLτ' (hL_pow_mono (by omega)) (by positivity) (by positivity)
    rw [mul_assoc (M_τ4 ^ 4) (X_scale ^ 3), ← mul_assoc (M_τ4 ^ 4), hM4]
    calc (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
          (C_τ4 ^ 4 * (N : ℝ) ^ (23 / 100000 : ℝ) * W_osc ^ 2 *
            (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
            ((B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) +
             ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * Real.sqrt (((Q₂ - Q₁ : ℕ) : ℝ) / (D₁ : ℝ)) +
             (((R₂ - R₁ : ℕ) : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ)) *
               (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ))))
        = 2 * C_τ4 ^ 4 * (W_osc ^ 2 * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2) *
            ((N : ℝ) ^ (23 / 100000 : ℝ) *
              ((D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * ((B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ)) +
               (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) *
                 (((R₂ - R₁ : ℕ) : ℝ) ^ 2 * Real.sqrt (((Q₂ - Q₁ : ℕ) : ℝ) / (D₁ : ℝ))) +
               (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) *
                 ((((R₂ - R₁ : ℕ) : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ)) *
                   (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ))))) := by ring
      _ ≤ 2 * C_τ4 ^ 4 * ((576 * L ^ (2 * E_K + 6)) * (49 * L ^ 2)) *
            (3 * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul hWosc_sq hlog2_B4 (sq_nonneg _) (by positivity)) (by positivity)
          · exact (mul_le_mul_of_nonneg_left (by linarith [h4a, h4b, h4c]) (by positivity)).trans hN_tot
          · positivity
          · positivity
      _ = 169344 * C_τ4 ^ 4 * L ^ (2 * E_K + 8) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by
          have hp : L ^ (2 * E_K + 6) * L ^ 2 = L ^ (2 * E_K + 8) := by rw [← pow_add]
          calc _ = 169344 * C_τ4 ^ 4 * (L ^ (2 * E_K + 6) * L ^ 2) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by ring
            _ = _ := by rw [hp]
      _ ≤ 169344 * C_τ4 ^ 4 * (L_τ' * L ^ (2 * E_K + 15)) * (N : ℝ) ^ (1999 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_8_15 (by positivity)) (by positivity)
      _ ≤ _ := by
          have : (0 : ℝ) ≤ C_τ4 ^ 4 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by positivity
          linarith
  exact ⟨hP3, hP4⟩

private lemma range2_partC
    {N R₁ R₂ Q₁ Q₂ D₁ B F₀ K_cut K : ℕ}
    {u v σ₁ σ₂ L C_dyad M_box L_τ' C_τ1 C_τ2 C_τ4 M_sw : ℝ}
    {E_K E_F0 A_sw : ℕ}
    (hN : 64 ≤ N) (hL : 10 ≤ L) (hLN : L = Real.log (N : ℝ))
    (_hu_lo : 1087 / 2500 ≤ u) (huv : u < v) (hv_hi : v ≤ 1 / 2)
    (hσ₁_hi : σ₁ ≤ u - 4 / 1000) (hσ₂_hi : σ₂ ≤ 1 / 10)
    (hbudget : (5 / 2) * σ₂ + (1 / 2) * σ₁ + (5 / 4) * v ≤ 996 / 1000)
    (hCdyad : 0 < C_dyad) (hMbox : 1 ≤ M_box) (hLτ' : 1 ≤ L_τ')
    (hCτ1 : 0 < C_τ1) (hCτ2 : 0 < C_τ2) (hCτ4 : 1 ≤ C_τ4) (hMsw : 0 < M_sw)
    (hD₁ : 4 ≤ D₁) (hD1_N : (D₁ : ℝ) ≤ (N : ℝ) ^ σ₁)
    (hB : 1 ≤ B) (hB_N : (B : ℝ) ≤ (N : ℝ) ^ σ₂)
    (hR : R₁ < R₂) (hQ : Q₁ < Q₂)
    (hR2_Nv : (R₂ : ℝ) ≤ (N : ℝ) ^ v)
    (hQ2_1u : (Q₂ : ℝ) ≤ (N : ℝ) ^ (1 - u))
    (hR2Q2_N : (R₂ : ℝ) * (Q₂ : ℝ) ≤ (N : ℝ))
    (hF0_lo : (1 / 2 : ℝ) * L ^ E_F0 ≤ (F₀ : ℝ))
    (hF0_hi : (F₀ : ℝ) ≤ L ^ E_F0)
    (hKc_hi : (K_cut : ℝ) ≤ L ^ 3) (hK_hi : (K : ℝ) ≤ L ^ E_K) :
    let X_scale : ℝ := (N : ℝ) ^ (1 / 20000 : ℝ)
    let W_osc : ℝ := 24 * (K_cut : ℝ) * (K : ℝ)
    let M_τ1 : ℝ := C_τ1 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let M_τ2 : ℝ := C_τ2 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let M_τ4 : ℝ := C_τ4 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let Msw_R : ℝ := (3 : ℝ) ^ A_sw * M_sw * (R₂ : ℝ) / L ^ A_sw
    ((2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (M_τ1 ^ 3 * X_scale ^ 3 * W_osc ^ 2 *
        (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) *
        (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
        (1 + Real.log (B : ℝ)) *
        (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) *
        (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6)) ≤
      (10 ^ 8 : ℝ) * C_τ1 ^ 3 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) ∧
    ((2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (M_τ2 * X_scale * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * (B : ℝ) ^ 2 *
        (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ)) ≤
      (10 ^ 8 : ℝ) * C_τ2 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) ∧
    ((2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (((D₁ : ℝ) ^ 3 * (B : ℝ) ^ 6 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) /
        (((Q₂ - Q₁ : ℕ) : ℝ) * X_scale ^ 400000)) ≤
      (10 ^ 8 : ℝ) * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by
  intro X_scale W_osc M_τ1 M_τ2 M_τ4 Msw_R
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (show 0 < D₁ by omega)
  have hD0_pos : (0 : ℝ) < ((D₁ / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < D₁ / 2 by omega)
  have hD_div : (2 * (D₁ : ℝ)) / ((D₁ / 2 : ℕ) : ℝ) ≤ 6 := by
    rw [div_le_iff₀ hD0_pos]
    have : 2 * D₁ ≤ 6 * (D₁ / 2) := by omega
    exact_mod_cast this
  have hLR_R2 : ((R₂ - R₁ : ℕ) : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast Nat.sub_le R₂ R₁
  have hLQ_Q2 : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast Nat.sub_le Q₂ Q₁
  have hLQ_pos : (0 : ℝ) < ((Q₂ - Q₁ : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q₂ - Q₁ by omega)
  have hLRLQ_N : ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (N : ℝ) :=
    (mul_le_mul hLR_R2 hLQ_Q2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hR2Q2_N
  have hD1_leN : (D₁ : ℝ) ≤ (N : ℝ) :=
    hD1_N.trans ((Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith : σ₁ ≤ 1)).trans
      (by rw [Real.rpow_one]))
  have hB_leN : (B : ℝ) ≤ (N : ℝ) :=
    hB_N.trans ((Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith : σ₂ ≤ 1)).trans
      (by rw [Real.rpow_one]))
  have hR2_leN : (R₂ : ℝ) ≤ (N : ℝ) :=
    hR2_Nv.trans ((Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith : v ≤ 1)).trans
      (by rw [Real.rpow_one]))
  have hN6_log : ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ 6 → Real.log (M : ℝ) ≤ 6 * L := by
    intro M hM1 hMN6
    calc Real.log (M : ℝ) ≤ Real.log ((N : ℝ) ^ 6) := Real.log_le_log (by exact_mod_cast hM1) hMN6
      _ = 6 * L := by rw [Real.log_pow, hLN]; ring
  have h6DB_N6 : ((6 * D₁ * B : ℕ) : ℝ) ≤ (N : ℝ) ^ 6 := by
    push_cast
    have h6 : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 6 ≤ N by omega)
    calc 6 * (D₁ : ℝ) * (B : ℝ) ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) := by
          apply mul_le_mul
          · exact mul_le_mul h6 hD1_leN (by positivity) (by positivity)
          · exact hB_leN
          · positivity
          · positivity
      _ ≤ (N : ℝ) ^ 6 := by
          calc (N : ℝ) * (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 3 := by ring
            _ ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hNR1 (by omega)
  have h36_DB : 3 * D₁ * B ≤ 6 * D₁ * B :=
    Nat.mul_le_mul_right B (Nat.mul_le_mul_right D₁ (by omega))
  have h3DB_N6 : ((3 * D₁ * B : ℕ) : ℝ) ≤ (N : ℝ) ^ 6 :=
    (by exact_mod_cast h36_DB : ((3 * D₁ * B : ℕ) : ℝ) ≤ ((6 * D₁ * B : ℕ) : ℝ)).trans h6DB_N6
  have hB4R2_N6 : ((B ^ 4 * R₂ : ℕ) : ℝ) ≤ (N : ℝ) ^ 6 := by
    push_cast
    calc (B : ℝ) ^ 4 * (R₂ : ℝ) ≤ (N : ℝ) ^ 4 * (N : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_leN 4) hR2_leN (by positivity) (by positivity)
      _ ≤ (N : ℝ) ^ 6 := by
          calc (N : ℝ) ^ 4 * (N : ℝ) = (N : ℝ) ^ 5 := by ring
            _ ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hNR1 (by omega)
  have hlogB_1 : 1 + Real.log (B : ℝ) ≤ 2 * L := by
    have : Real.log (B : ℝ) ≤ L := by
      rw [hLN]; exact Real.log_le_log (by exact_mod_cast hB) hB_leN
    linarith
  have hlog3DB_1 : 1 + Real.log ((3 * D₁ * B : ℕ) : ℝ) ≤ 7 * L :=
    (two_log_add_one_le (by exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB))
      (hN6_log _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB) h3DB_N6) (by linarith)).2.2.1
  have hlog6DB_pair := two_log_add_one_le
    (by exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB))
    (hN6_log _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB) h6DB_N6) (by linarith)
  have hlog2_6DB : ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) ≤ 18 * L := by
    have := nat_log2_add_one_le_three_log
      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB)
      (hN6_log _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB) h6DB_N6) (by linarith)
    linarith
  have hlog2_3DB : ((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) ≤ 18 * L := by
    have hle : ((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right h36_DB) 1
    exact hle.trans hlog2_6DB
  have hlogR2_6 : 2 * Real.log (R₂ : ℝ) + 6 ≤ 8 * L := by
    have : Real.log (R₂ : ℝ) ≤ L := by
      rw [hLN]; exact Real.log_le_log (by exact_mod_cast (show 1 ≤ R₂ by omega)) hR2_leN
    linarith
  have hlogB4R2_1 : 1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ) ≤ 7 * L :=
    (two_log_add_one_le
      (by exact_mod_cast Nat.mul_pos (pow_pos hB 4) (show 0 < R₂ by omega))
      (hN6_log _ (Nat.mul_pos (pow_pos hB 4) (show 0 < R₂ by omega)) hB4R2_N6) (by linarith)).2.2.1
  have hlog3D_1 : 1 + Real.log ((3 * D₁ : ℕ) : ℝ) ≤ 7 * L := by
    have hle : ((3 * D₁ : ℕ) : ℝ) ≤ ((3 * D₁ * B : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right (3 * D₁) hB
    exact (add_le_add_right (Real.log_le_log (by positivity) hle) 1).trans hlog3DB_1
  have hlogBR2_6 : 2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6 ≤ 18 * L := by
    have hle : ((B * R₂ : ℕ) : ℝ) ≤ ((B ^ 4 * R₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right R₂ (Nat.le_self_pow (by omega) B)
    have h1 : Real.log ((B * R₂ : ℕ) : ℝ) ≤ 6 * L :=
      (Real.log_le_log (by exact_mod_cast Nat.mul_pos hB (show 0 < R₂ by omega)) hle).trans
        (hN6_log _ (Nat.mul_pos (pow_pos hB 4) (show 0 < R₂ by omega)) hB4R2_N6)
    linarith
  have hWosc_sq : W_osc ^ 2 ≤ 576 * L ^ (2 * E_K + 6) := by
    have hW : W_osc ≤ 24 * L ^ (E_K + 3) := by
      dsimp [W_osc]
      calc 24 * (K_cut : ℝ) * (K : ℝ) ≤ 24 * (L ^ 3 * L ^ E_K) := by
            have := mul_le_mul hKc_hi hK_hi (Nat.cast_nonneg _) (by positivity)
            linarith
        _ = 24 * L ^ (E_K + 3) := by rw [← pow_add, add_comm]
    calc W_osc ^ 2 ≤ (24 * L ^ (E_K + 3)) ^ 2 := pow_le_pow_left₀ (by dsimp [W_osc]; positivity) hW 2
      _ = 576 * L ^ (2 * E_K + 6) := by rw [mul_pow, ← pow_mul]; ring_nf
  have hL_pow_mono : ∀ {a b : ℕ}, a ≤ b → L ^ a ≤ L ^ b :=
    fun hab => pow_le_pow_right₀ (by linarith) hab
  have hDLQ2LR : (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ≤
      (N : ℝ) ^ (1999 / 1000 : ℝ) := by
    calc (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ)
        = (D₁ : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ σ₁ * (N : ℝ) ^ (1 - u) * (N : ℝ) := by
          apply mul_le_mul
          · exact mul_le_mul hD1_N (hLQ_Q2.trans hQ2_1u) (Nat.cast_nonneg _) (by positivity)
          · exact hLRLQ_N
          · positivity
          · positivity
      _ = (N : ℝ) ^ (σ₁ + (1 - u) + 1) := by
          rw [Real.rpow_add hNR_pos (σ₁ + (1 - u)) 1, Real.rpow_one, Real.rpow_add hNR_pos σ₁ (1 - u)]
      _ ≤ (N : ℝ) ^ (1999 / 1000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
  have hLQ2LR2 : ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    calc ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2
        = (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ^ 2 := by ring
      _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hLRLQ_N 2
  have hlog_head : (1 + Real.log (B : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
    calc _ ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hB : (1 : ℝ) ≤ B)]) hlogB_1 2
      _ = 4 * L ^ 2 := by ring
  -- Common helper `(R₂ - R₁) * √R₂ + R₂ ≤ 2 * R₂ * (N : ℝ)^(v / 2)`:
  have hR_32 : ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ) ≤
      2 * (R₂ : ℝ) * (N : ℝ) ^ (v / 2) := by
    have hs1 : (1 : ℝ) ≤ Real.sqrt (R₂ : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ R₂ by omega))
    have hs2 : Real.sqrt (R₂ : ℝ) ≤ (N : ℝ) ^ (v / 2) := by
      calc Real.sqrt (R₂ : ℝ) ≤ Real.sqrt ((N : ℝ) ^ v) := Real.sqrt_le_sqrt hR2_Nv
        _ = (N : ℝ) ^ (v / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNR_pos.le]; ring_nf
    calc ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)
        ≤ (R₂ : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ) * Real.sqrt (R₂ : ℝ) := by
          nlinarith only [hLR_R2, hs1, show (0 : ℝ) ≤ (R₂ : ℝ) from Nat.cast_nonneg R₂, Real.sqrt_nonneg (R₂ : ℝ)]
      _ = 2 * (R₂ : ℝ) * Real.sqrt (R₂ : ℝ) := by ring
      _ ≤ 2 * (R₂ : ℝ) * (N : ℝ) ^ (v / 2) :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
  have hX3 : X_scale ^ 3 = (N : ℝ) ^ (3 / 20000 : ℝ) := by
    dsimp [X_scale]; rw [← Real.rpow_natCast, ← Real.rpow_mul hNR_pos.le]; norm_num
  -- Piece 5 (`(2 * D₁) * L_Q * A5`, `V`):
  have hP5 : (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (M_τ1 ^ 3 * X_scale ^ 3 * W_osc ^ 2 *
        (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) *
        (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
        (1 + Real.log (B : ℝ)) *
        (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) *
        (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6)) ≤
      (10 ^ 8 : ℝ) * C_τ1 ^ 3 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by
    have hM13 : M_τ1 ^ 3 * X_scale ^ 3 = C_τ1 ^ 3 * (N : ℝ) ^ (21 / 100000 : ℝ) := by
      dsimp [M_τ1]; rw [hX3, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 50000 : ℝ)) 3,
        ← Real.rpow_mul hNR_pos.le, mul_assoc, ← Real.rpow_add hNR_pos]; norm_num
    have hB2 : (B : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 * σ₂) := by
      calc (B : ℝ) ^ 2 ≤ ((N : ℝ) ^ σ₂) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_N 2
        _ = (N : ℝ) ^ (2 * σ₂) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNR_pos.le]; ring_nf
    have hN_V : (N : ℝ) ^ (21 / 100000 : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) * ((R₂ - R₁ : ℕ) : ℝ)) *
        (B : ℝ) ^ 2 * (R₂ : ℝ) * (N : ℝ) ^ (v / 2) ≤ (N : ℝ) ^ (1999 / 1000 : ℝ) := by
      have hQLR : ((Q₂ - Q₁ : ℕ) : ℝ) * ((R₂ - R₁ : ℕ) : ℝ) ≤ (N : ℝ) := by linarith
      calc _ ≤ (N : ℝ) ^ (21 / 100000 : ℝ) * (N : ℝ) ^ (1 : ℝ) *
              (N : ℝ) ^ (2 * σ₂) * (N : ℝ) ^ v * (N : ℝ) ^ (v / 2) := by
            rw [Real.rpow_one]
            apply mul_le_mul_of_nonneg_right
            · apply mul_le_mul _ hR2_Nv (Nat.cast_nonneg _) (by positivity)
              apply mul_le_mul _ hB2 (sq_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_left hQLR (by positivity)
            · positivity
        _ = (N : ℝ) ^ ((21 / 100000 : ℝ) + 1 + 2 * σ₂ + v + v / 2) := by
            simp only [← Real.rpow_add hNR_pos]
        _ ≤ (N : ℝ) ^ (1999 / 1000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
    have hlogs_V : W_osc ^ 2 * (1 + Real.log (B : ℝ)) * (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) *
        (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6) ≤ 145152 * L ^ (2 * E_K + 9) := by
      have h1 : (1 : ℝ) ≤ ((3 * D₁ : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 * D₁ by omega)
      have h2 : (1 : ℝ) ≤ ((B * R₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hB (show 0 < R₂ by omega)
      calc _ ≤ (576 * L ^ (2 * E_K + 6)) * (2 * L) * (7 * L) * (18 * L) := by
            apply mul_le_mul _ hlogBR2_6 (by linarith [Real.log_nonneg h2]) (by positivity)
            apply mul_le_mul _ hlog3D_1 (by linarith [Real.log_nonneg h1]) (by positivity)
            exact mul_le_mul hWosc_sq hlogB_1
              (by linarith [Real.log_nonneg (by exact_mod_cast hB : (1 : ℝ) ≤ B)]) (by positivity)
        _ = 145152 * (L ^ (2 * E_K + 6) * L ^ 3) := by ring
        _ = 145152 * L ^ (2 * E_K + 9) := by rw [← pow_add]
    have hL_9_15 : L ^ (2 * E_K + 9) ≤ L_τ' * L ^ (2 * E_K + 15) := by
      calc L ^ (2 * E_K + 9) = 1 * L ^ (2 * E_K + 9) := (one_mul _).symm
        _ ≤ L_τ' * L ^ (2 * E_K + 15) := mul_le_mul hLτ' (hL_pow_mono (by omega)) (by positivity) (by positivity)
    have hD_cancel : (2 * (D₁ : ℝ)) * (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) =
        2 * ((R₂ - R₁ : ℕ) : ℝ) := by field_simp [hD1_pos.ne']
    have hrew : (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
        (M_τ1 ^ 3 * X_scale ^ 3 * W_osc ^ 2 *
          (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) *
          (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
          (1 + Real.log (B : ℝ)) *
          (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) *
          (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6)) =
        ((2 * (D₁ : ℝ)) * (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ))) * ((Q₂ - Q₁ : ℕ) : ℝ) *
          (M_τ1 ^ 3 * X_scale ^ 3) *
          (W_osc ^ 2 * (1 + Real.log (B : ℝ)) * (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) *
            (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6)) *
          (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) := by ring
    rw [hrew, hD_cancel, hM13]
    calc 2 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) *
          (C_τ1 ^ 3 * (N : ℝ) ^ (21 / 100000 : ℝ)) *
          (W_osc ^ 2 * (1 + Real.log (B : ℝ)) * (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) *
            (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6)) *
          (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ))
        ≤ 2 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) *
          (C_τ1 ^ 3 * (N : ℝ) ^ (21 / 100000 : ℝ)) *
          (145152 * L ^ (2 * E_K + 9)) *
          (B : ℝ) ^ 2 * (2 * (R₂ : ℝ) * (N : ℝ) ^ (v / 2)) := by
          apply mul_le_mul _ hR_32 (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hlogs_V (by positivity)
      _ = 580608 * C_τ1 ^ 3 * L ^ (2 * E_K + 9) *
            ((N : ℝ) ^ (21 / 100000 : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) * ((R₂ - R₁ : ℕ) : ℝ)) *
              (B : ℝ) ^ 2 * (R₂ : ℝ) * (N : ℝ) ^ (v / 2)) := by ring
      _ ≤ 580608 * C_τ1 ^ 3 * (L_τ' * L ^ (2 * E_K + 15)) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hL_9_15 (by positivity)
          · exact hN_V
          · positivity
          · positivity
      _ ≤ _ := by
          have : (0 : ℝ) ≤ C_τ1 ^ 3 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by positivity
          linarith
  -- Piece 6 (`(2 * D₁) * L_Q * A6`, `U`):
  have hP6 : (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (M_τ2 * X_scale * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * (B : ℝ) ^ 2 *
        (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ)) ≤
      (10 ^ 8 : ℝ) * C_τ2 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by
    have hM2X : M_τ2 * X_scale = C_τ2 * (N : ℝ) ^ (7 / 100000 : ℝ) := by
      dsimp [M_τ2, X_scale]; rw [mul_assoc, ← Real.rpow_add hNR_pos]; norm_num
    have hB2 : (B : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 * σ₂) := by
      calc (B : ℝ) ^ 2 ≤ ((N : ℝ) ^ σ₂) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_N 2
        _ = (N : ℝ) ^ (2 * σ₂) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNR_pos.le]; ring_nf
    have hN_U : (N : ℝ) ^ (7 / 100000 : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) *
        ((R₂ - R₁ : ℕ) : ℝ) * (B : ℝ) ^ 2 ≤ (N : ℝ) ^ (1999 / 1000 : ℝ) := by
      calc _ ≤ (N : ℝ) ^ (7 / 100000 : ℝ) * (N : ℝ) ^ (1 : ℝ) *
              (N : ℝ) ^ v * (N : ℝ) ^ (2 * σ₂) := by
            rw [Real.rpow_one]
            apply mul_le_mul _ hB2 (sq_nonneg _) (by positivity)
            apply mul_le_mul _ (hLR_R2.trans hR2_Nv) (Nat.cast_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hLRLQ_N (by positivity)
        _ = (N : ℝ) ^ ((7 / 100000 : ℝ) + 1 + v + 2 * σ₂) := by
            simp only [← Real.rpow_add hNR_pos]
        _ ≤ (N : ℝ) ^ (1999 / 1000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
    have h3DB1 : (1 : ℝ) ≤ ((3 * D₁ * B : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB)
    have hlog2_3DB : (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 ≤ 49 * (L_τ' * L ^ (2 * E_K + 15)) := by
      calc (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 ≤ (7 * L) ^ 2 :=
            pow_le_pow_left₀ (by linarith [Real.log_nonneg h3DB1]) hlog3DB_1 2
        _ = 49 * (1 * L ^ 2) := by ring
        _ ≤ 49 * (L_τ' * L ^ (2 * E_K + 15)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hLτ' (hL_pow_mono (by omega)) (by positivity) (by positivity))
              (by norm_num)
    have hid : (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
        (M_τ2 * X_scale * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * (B : ℝ) ^ 2 *
          (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ)) =
        2 * (M_τ2 * X_scale) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 *
          ((((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) * ((R₂ - R₁ : ℕ) : ℝ) * (B : ℝ) ^ 2) := by
      field_simp [hD1_pos.ne']
    rw [hid, hM2X]
    calc 2 * (C_τ2 * (N : ℝ) ^ (7 / 100000 : ℝ)) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 *
          ((((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) * ((R₂ - R₁ : ℕ) : ℝ) * (B : ℝ) ^ 2)
        = 2 * C_τ2 * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 *
            ((N : ℝ) ^ (7 / 100000 : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) *
              ((R₂ - R₁ : ℕ) : ℝ) * (B : ℝ) ^ 2) := by ring
      _ ≤ 2 * C_τ2 * (49 * (L_τ' * L ^ (2 * E_K + 15))) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hlog2_3DB (by positivity)
          · exact hN_U
          · positivity
          · positivity
      _ ≤ _ := by
          have : (0 : ℝ) ≤ C_τ2 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by positivity
          linarith
  -- Piece 7 (`(2 * D₁) * L_Q * A7`, Poisson `P = 400000` tail):
  have hP7 : (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (((D₁ : ℝ) ^ 3 * (B : ℝ) ^ 6 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) /
        (((Q₂ - Q₁ : ℕ) : ℝ) * X_scale ^ 400000)) ≤
      (10 ^ 8 : ℝ) * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by
    have hX_400k : X_scale ^ (400000 : ℕ) = (N : ℝ) ^ (20 : ℕ) := by
      dsimp [X_scale]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNR_pos.le]
      have : (1 / 20000 : ℝ) * ((400000 : ℕ) : ℝ) = ((20 : ℕ) : ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
    have hnum12 : (D₁ : ℝ) ^ 4 * (B : ℝ) ^ 6 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ (20 : ℕ) := by
      have h1 : (D₁ : ℝ) ^ 4 ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD1_leN 4
      have h2 : (B : ℝ) ^ 6 ≤ (N : ℝ) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_leN 6
      have h3 : ((R₂ - R₁ : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hLR_R2.trans hR2_leN) 2
      calc (D₁ : ℝ) ^ 4 * (B : ℝ) ^ 6 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2
          ≤ (N : ℝ) ^ 4 * (N : ℝ) ^ 6 * (N : ℝ) ^ 2 :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
        _ = (N : ℝ) ^ 12 := by ring
        _ ≤ (N : ℝ) ^ 20 := pow_le_pow_right₀ hNR1 (by omega)
    have hcancel : (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
        (((D₁ : ℝ) ^ 3 * (B : ℝ) ^ 6 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) /
          (((Q₂ - Q₁ : ℕ) : ℝ) * X_scale ^ 400000)) =
        2 * (((D₁ : ℝ) ^ 4 * (B : ℝ) ^ 6 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) / X_scale ^ 400000) := by
      field_simp [hLQ_pos.ne']
    rw [hcancel, hX_400k]
    have hle2 : 2 * (((D₁ : ℝ) ^ 4 * (B : ℝ) ^ 6 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) / (N : ℝ) ^ 20) ≤ 2 := by
      have : ((D₁ : ℝ) ^ 4 * (B : ℝ) ^ 6 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) / (N : ℝ) ^ 20 ≤ 1 :=
        div_le_one_of_le₀ hnum12 (by positivity)
      linarith
    have hge1 : (1 : ℝ) ≤ L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by
      have hL1 : (1 : ℝ) ≤ L ^ (2 * E_K + 15) := one_le_pow₀ (by linarith)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (1999 / 1000 : ℝ) := Real.one_le_rpow hNR1 (by norm_num)
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) :=
            mul_le_mul (mul_le_mul hLτ' hL1 zero_le_one (by positivity)) hN1 zero_le_one (by positivity)
    linarith
  exact ⟨hP5, hP6, hP7⟩

lemma range2_dyadic_sq_simplified
    {N R₁ R₂ Q₁ Q₂ D₁ B F₀ K_cut K : ℕ}
    {u v σ₁ σ₂ L C_dyad M_box L_τ' C_τ1 C_τ2 C_τ4 M_sw : ℝ}
    {E_K E_F0 A_sw : ℕ}
    (hN : 64 ≤ N) (hL : 10 ≤ L) (hLN : L = Real.log (N : ℝ))
    (_hu_lo : 1087 / 2500 ≤ u) (huv : u < v) (hv_hi : v ≤ 1 / 2)
    (hσ₁_hi : σ₁ ≤ u - 4 / 1000) (hσ₂_hi : σ₂ ≤ 1 / 10)
    (hbudget : (5 / 2) * σ₂ + (1 / 2) * σ₁ + (5 / 4) * v ≤ 996 / 1000)
    (hCdyad : 0 < C_dyad) (hMbox : 1 ≤ M_box) (hLτ' : 1 ≤ L_τ')
    (hCτ1 : 0 < C_τ1) (hCτ2 : 0 < C_τ2) (hCτ4 : 1 ≤ C_τ4) (hMsw : 0 < M_sw)
    (hD₁ : 4 ≤ D₁) (hD1_N : (D₁ : ℝ) ≤ (N : ℝ) ^ σ₁)
    (hB : 1 ≤ B) (hB_N : (B : ℝ) ≤ (N : ℝ) ^ σ₂)
    (hR : R₁ < R₂) (hQ : Q₁ < Q₂)
    (hR2_Nv : (R₂ : ℝ) ≤ (N : ℝ) ^ v)
    (hQ2_1u : (Q₂ : ℝ) ≤ (N : ℝ) ^ (1 - u))
    (hR2Q2_N : (R₂ : ℝ) * (Q₂ : ℝ) ≤ (N : ℝ))
    (hF0_lo : (1 / 2 : ℝ) * L ^ E_F0 ≤ (F₀ : ℝ))
    (hF0_hi : (F₀ : ℝ) ≤ L ^ E_F0)
    (hKc_hi : (K_cut : ℝ) ≤ L ^ 3) (hK_hi : (K : ℝ) ≤ L ^ E_K) :
    let X_scale : ℝ := (N : ℝ) ^ (1 / 20000 : ℝ)
    let W_osc : ℝ := 24 * (K_cut : ℝ) * (K : ℝ)
    let M_τ1 : ℝ := C_τ1 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let M_τ2 : ℝ := C_τ2 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let M_τ4 : ℝ := C_τ4 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let Msw_R : ℝ := (3 : ℝ) ^ A_sw * M_sw * (R₂ : ℝ) / L ^ A_sw
    C_dyad * M_box ^ 4 * (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (L_τ' * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
          (((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) *
            ((2 * Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) ^ 2 *
              (Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) *
              (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw_R ^ 2 +
                ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) *
                  (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                    8 * ((R₂ - R₁ : ℕ) : ℝ)))) +
            6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2) +
        ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
          ((4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * L_τ')) *
              (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 5 +
            (((R₂ - R₁ : ℕ) : ℝ) / L_τ') * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 4) +
        M_τ1 * X_scale ^ 3 * W_osc ^ 2 * (B : ℝ) ^ 2 *
          (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
          (2 * Real.log (R₂ : ℝ) + 6) +
        M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
          (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
          ((B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) +
           ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * Real.sqrt (((Q₂ - Q₁ : ℕ) : ℝ) / (D₁ : ℝ)) +
           (((R₂ - R₁ : ℕ) : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ)) *
             (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ))) +
        M_τ1 ^ 3 * X_scale ^ 3 * W_osc ^ 2 *
          (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) *
          (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
          (1 + Real.log (B : ℝ)) *
          (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) *
          (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6) +
        M_τ2 * X_scale * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * (B : ℝ) ^ 2 *
          (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ) +
        ((D₁ : ℝ) ^ 3 * (B : ℝ) ^ 6 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) /
          (((Q₂ - Q₁ : ℕ) : ℝ) * X_scale ^ 400000)) ≤
    C_dyad * M_box ^ 4 * (10 ^ 10 : ℝ) *
      ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 * L_τ' * L ^ (E_F0 + 6) *
          (N : ℝ) ^ 2 / L ^ (2 * A_sw) +
       L_τ' * L ^ 7 * (N : ℝ) ^ 2 / L ^ E_F0 +
       L ^ 7 * (N : ℝ) ^ 2 / L_τ' +
       (1 + C_τ1 + C_τ1 ^ 3 + C_τ2 + C_τ4 ^ 4) *
          L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by
  intro X_scale W_osc M_τ1 M_τ2 M_τ4 Msw_R
  have hP1 := range2_p1 (E_K := E_K) (E_F0 := E_F0) (A_sw := A_sw)
    hN hL hLN _hu_lo huv hv_hi hσ₁_hi hσ₂_hi hbudget
    hCdyad hMbox hLτ' hCτ1 hCτ2 hCτ4 hMsw hD₁ hD1_N hB hB_N hR hQ hR2_Nv hQ2_1u hR2Q2_N
    hF0_lo hF0_hi hKc_hi hK_hi
  have hP2 := range2_p2 (E_K := E_K) (E_F0 := E_F0) (A_sw := A_sw)
    hN hL hLN _hu_lo huv hv_hi hσ₁_hi hσ₂_hi hbudget
    hCdyad hMbox hLτ' hCτ1 hCτ2 hCτ4 hMsw hD₁ hD1_N hB hB_N hR hQ hR2_Nv hQ2_1u hR2Q2_N
    hF0_lo hF0_hi hKc_hi hK_hi
  obtain ⟨hP3, hP4⟩ := range2_partB (E_K := E_K) (E_F0 := E_F0) (A_sw := A_sw)
    hN hL hLN _hu_lo huv hv_hi hσ₁_hi hσ₂_hi hbudget
    hCdyad hMbox hLτ' hCτ1 hCτ2 hCτ4 hMsw hD₁ hD1_N hB hB_N hR hQ hR2_Nv hQ2_1u hR2Q2_N
    hF0_lo hF0_hi hKc_hi hK_hi
  obtain ⟨hP5, hP6, hP7⟩ := range2_partC (E_K := E_K) (E_F0 := E_F0) (A_sw := A_sw)
    hN hL hLN _hu_lo huv hv_hi hσ₁_hi hσ₂_hi hbudget
    hCdyad hMbox hLτ' hCτ1 hCτ2 hCτ4 hMsw hD₁ hD1_N hB hB_N hR hQ hR2_Nv hQ2_1u hR2Q2_N
    hF0_lo hF0_hi hKc_hi hK_hi
  -- Sum all 7 pieces and multiply by `C_dyad * M_box ^ 4`!
  have hsum7 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hP1 hP2) hP3) hP4) hP5)
    (add_le_add hP6 hP7)
  have hdist : C_dyad * M_box ^ 4 * (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
      (L_τ' * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
          (((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) *
            ((2 * Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) ^ 2 *
              (Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) *
              (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw_R ^ 2 +
                ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) *
                  (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                    8 * ((R₂ - R₁ : ℕ) : ℝ)))) +
            6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2) +
        ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
          ((4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * L_τ')) *
              (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 5 +
            (((R₂ - R₁ : ℕ) : ℝ) / L_τ') * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 4) +
        M_τ1 * X_scale ^ 3 * W_osc ^ 2 * (B : ℝ) ^ 2 *
          (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
          (2 * Real.log (R₂ : ℝ) + 6) +
        M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
          (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
          ((B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) +
           ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * Real.sqrt (((Q₂ - Q₁ : ℕ) : ℝ) / (D₁ : ℝ)) +
           (((R₂ - R₁ : ℕ) : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ)) *
             (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ))) +
        M_τ1 ^ 3 * X_scale ^ 3 * W_osc ^ 2 *
          (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) *
          (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
          (1 + Real.log (B : ℝ)) *
          (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) *
          (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6) +
        M_τ2 * X_scale * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * (B : ℝ) ^ 2 *
          (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ) +
        ((D₁ : ℝ) ^ 3 * (B : ℝ) ^ 6 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) /
          (((Q₂ - Q₁ : ℕ) : ℝ) * X_scale ^ 400000)) ≤
      C_dyad * M_box ^ 4 *
        (((10 ^ 9 : ℝ) *
            ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 * L_τ' * L ^ (E_F0 + 6) *
                (N : ℝ) ^ 2 / L ^ (2 * A_sw) +
             L_τ' * L ^ 7 * (N : ℝ) ^ 2 / L ^ E_F0 +
             L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) +
          (10 ^ 9 : ℝ) * (L ^ 7 * (N : ℝ) ^ 2 / L_τ' +
            L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) +
          (10 ^ 8 : ℝ) * C_τ1 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) +
          (10 ^ 8 : ℝ) * C_τ4 ^ 4 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) +
          (10 ^ 8 : ℝ) * C_τ1 ^ 3 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) +
         ((10 ^ 8 : ℝ) * C_τ2 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) +
          (10 ^ 8 : ℝ) * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hsum7 (by positivity : 0 ≤ C_dyad * M_box ^ 4)
    refine (le_of_eq ?_).trans hmul
    generalize X_scale ^ 400000 = XP
    ring
  refine hdist.trans ?_
  have h1 : 0 ≤ (3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 * L_τ' * L ^ (E_F0 + 6) *
      (N : ℝ) ^ 2 / L ^ (2 * A_sw) := by positivity
  have h2 : 0 ≤ L_τ' * L ^ 7 * (N : ℝ) ^ 2 / L ^ E_F0 := by positivity
  have h3 : 0 ≤ L ^ 7 * (N : ℝ) ^ 2 / L_τ' := by positivity
  have h4 : 0 ≤ L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) := by positivity
  have hinner_le :
      ((10 ^ 9 : ℝ) *
          ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 * L_τ' * L ^ (E_F0 + 6) *
              (N : ℝ) ^ 2 / L ^ (2 * A_sw) +
           L_τ' * L ^ 7 * (N : ℝ) ^ 2 / L ^ E_F0 +
           L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) +
        (10 ^ 9 : ℝ) * (L ^ 7 * (N : ℝ) ^ 2 / L_τ' +
          L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) +
        (10 ^ 8 : ℝ) * C_τ1 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) +
        (10 ^ 8 : ℝ) * C_τ4 ^ 4 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) +
        (10 ^ 8 : ℝ) * C_τ1 ^ 3 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) +
       ((10 ^ 8 : ℝ) * C_τ2 * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ) +
        (10 ^ 8 : ℝ) * L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) ≤
      (10 ^ 10 : ℝ) *
        ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 * L_τ' * L ^ (E_F0 + 6) *
            (N : ℝ) ^ 2 / L ^ (2 * A_sw) +
         L_τ' * L ^ 7 * (N : ℝ) ^ 2 / L ^ E_F0 +
         L ^ 7 * (N : ℝ) ^ 2 / L_τ' +
         (1 + C_τ1 + C_τ1 ^ 3 + C_τ2 + C_τ4 ^ 4) *
            L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by
    have hc1 : 0 ≤ C_τ1 * (L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by positivity
    have hc2 : 0 ≤ C_τ1 ^ 3 * (L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by positivity
    have hc3 : 0 ≤ C_τ2 * (L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by positivity
    have hc4 : 0 ≤ C_τ4 ^ 4 * (L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) := by positivity
    linarith
  calc _ ≤ C_dyad * M_box ^ 4 *
        ((10 ^ 10 : ℝ) *
          ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 * L_τ' * L ^ (E_F0 + 6) *
              (N : ℝ) ^ 2 / L ^ (2 * A_sw) +
           L_τ' * L ^ 7 * (N : ℝ) ^ 2 / L ^ E_F0 +
           L ^ 7 * (N : ℝ) ^ 2 / L_τ' +
           (1 + C_τ1 + C_τ1 ^ 3 + C_τ2 + C_τ4 ^ 4) *
              L_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ))) :=
        mul_le_mul_of_nonneg_left hinner_le (by positivity)
    _ = _ := by ring


end WeakChen17693
