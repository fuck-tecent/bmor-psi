import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1MinorantChar

/-!
`Part1MinorantAp`: Asymptotic dyadic `L¹` AP-discrepancy wrapper `part1_type2_box_L1_bound`
around `part1_type2_uniform_bound` for Part 1 Harman Type II boxes.
-/

namespace MaynardPascadi.Part1MinorantAp

open Finset Filter Set Real Complex
open scoped BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Part1Fund
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core
open MaynardPascadi.Part1Type2
open MaynardPascadi.Part1Harman
open MaynardPascadi.Part1ModClean
open MaynardPascadi.Part1MinorantChar

noncomputable section

/-! ### 3. Unified asymptotic Type II dyadic box `L¹` AP-discrepancy bound -/

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have h1 := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at h1


private lemma type2_box_B1_B4 {δ A C_T2 C_V C_g x M N D_q U : ℝ} {D R z₀ : ℕ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) (hA : 0 < A) (hC_T2 : 0 < C_T2) (hCg : 0 < C_g)
    (hxpos : 0 < x) (hx1 : 1 ≤ x) (hlog1 : 1 ≤ Real.log x)
    (hDpos : (0 : ℝ) < (D : ℝ)) (hMpos : 0 < M) (hNpos : 0 < N)
    (hz0_ge2 : 2 ≤ z₀)
    (hD_rpow_hi : (D : ℝ) ≤ x ^ ((3 : ℝ) / 7 + δ / 100))
    (hDRhi : (D : ℝ) * (R : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ))
    (hMlo : x ^ ((1 : ℝ) / 2 + 49 / 10 * δ) ≤ M)
    (hNlo : x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) ≤ N)
    (hMN : M * N ≤ 4 * x)
    (hxδ_big : (10 ^ 25 : ℝ) ≤ x ^ (δ / 100))
    (hDq_eq : D_q = (Real.log x) ^ (A + 4))
    (hU_eq : U = x ^ 2 / (Real.log x) ^ (2 * A + 30))
    (hCT2_le_pow : C_T2 ≤ (C_T2 + 1) ^ 4)
    (hCV_ge1 : (1 : ℝ) ≤ (C_V + 1) ^ 4)
    (hcrush_x : ∀ (c1 : ℝ), 0 ≤ c1 → c1 ≤ 10 ^ 25 → ∀ (e1 : ℝ), e1 ≤ 200 * A + 1000 →
      c1 * (C_T2 + 1) ^ 4 * (C_V + 1) ^ 4 * (Real.log x) ^ e1 ≤ x ^ (δ / 100))
    (hz0_use : ∀ (c0 e0 : ℝ), 0 ≤ c0 → c0 ≤ max (10 ^ 10 * (C_T2 + 1) * (C_g + 1) ^ 2) (10 ^ 10) →
      e0 ≤ 50 * A + 500 → c0 * (Real.log x) ^ e0 ≤ Real.sqrt (z₀ : ℝ)) :
    C_T2 * (D : ℝ) * M * (N ^ 2 * D_q ^ 7 / (D : ℝ)) ≤ U / 16 ∧
    C_T2 * (D : ℝ) * M * ((R : ℝ) * N ^ 2 * D_q ^ 3) ≤ U / 16 ∧
    C_T2 * (D : ℝ) * M * (M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (z₀ : ℝ))) ≤ U / 16 ∧
    C_T2 * (D : ℝ) * M * (M * N * D_q ^ 2 / (z₀ : ℝ)) ≤ U / 16 := by
  have hDq_nn : 0 ≤ D_q := by rw [hDq_eq]; positivity
  have hB1 : C_T2 * (D : ℝ) * M * (N ^ 2 * D_q ^ 7 / (D : ℝ)) ≤ U / 16 := by
    rw [hU_eq, div_div, le_div_iff₀ (by positivity)]
    have hrew : C_T2 * (D : ℝ) * M * (N ^ 2 * D_q ^ 7 / (D : ℝ)) * ((Real.log x) ^ (2 * A + 30) * 16) =
        (16 * C_T2 * D_q ^ 7 * (Real.log x) ^ (2 * A + 30)) * ((M * N) ^ 2 / M) := by field_simp [hDpos.ne', hMpos.ne']
    rw [hrew]
    have hlog_bd : 16 * C_T2 * D_q ^ 7 * (Real.log x) ^ (2 * A + 30) ≤ x ^ (δ / 100) := by
      have h1 : D_q ^ 7 * (Real.log x) ^ (2 * A + 30) = (Real.log x) ^ (9 * A + 58) := by
        rw [hDq_eq]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
        congr 1; push_cast; ring
      rw [mul_assoc (16 * C_T2), h1]
      exact (mul_le_mul_of_nonneg_right (by nlinarith only [hCT2_le_pow, hCV_ge1, hC_T2]) (by positivity)).trans
        (hcrush_x 16 (by norm_num) (by norm_num) (9 * A + 58) (by linarith))
    have hMN_M : (M * N) ^ 2 / M ≤ 16 * x ^ ((3 : ℝ) / 2 - 49 / 10 * δ) := by
      calc (M * N) ^ 2 / M ≤ (4 * x) ^ 2 / x ^ ((1 : ℝ) / 2 + 49 / 10 * δ) :=
            div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hMN 2) (by positivity) hMlo
        _ = 16 * (x ^ (2 : ℝ) / x ^ ((1 : ℝ) / 2 + 49 / 10 * δ)) := by
            rw [mul_pow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ = 16 * x ^ ((3 : ℝ) / 2 - 49 / 10 * δ) := by rw [← Real.rpow_sub hxpos]; congr 2; ring
    calc _ ≤ x ^ (δ / 100) * (16 * x ^ ((3 : ℝ) / 2 - 49 / 10 * δ)) := mul_le_mul hlog_bd hMN_M (by positivity) (by positivity)
      _ ≤ x ^ (δ / 100) * (x ^ (δ / 100) * x ^ ((3 : ℝ) / 2 - 49 / 10 * δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hxδ_big]) (by positivity)) (by positivity)
      _ = x ^ ((3 : ℝ) / 2 - 488 / 100 * δ) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- 2. `C_T2 * D * M * (R * N^2 * D_q^3) = C_T2 * D_q^3 * (M * N)^2 * (D * R / M)`:
  have hB2 : C_T2 * (D : ℝ) * M * ((R : ℝ) * N ^ 2 * D_q ^ 3) ≤ U / 16 := by
    rw [hU_eq, div_div, le_div_iff₀ (by positivity)]
    have hrew : C_T2 * (D : ℝ) * M * ((R : ℝ) * N ^ 2 * D_q ^ 3) * ((Real.log x) ^ (2 * A + 30) * 16) =
        (16 * C_T2 * D_q ^ 3 * (Real.log x) ^ (2 * A + 30)) * ((M * N) ^ 2 * ((D : ℝ) * (R : ℝ) / M)) := by
      field_simp [hMpos.ne']
    rw [hrew]
    have hlog_bd : 16 * C_T2 * D_q ^ 3 * (Real.log x) ^ (2 * A + 30) ≤ x ^ (δ / 100) := by
      have h1 : D_q ^ 3 * (Real.log x) ^ (2 * A + 30) = (Real.log x) ^ (5 * A + 42) := by
        rw [hDq_eq]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
        congr 1; push_cast; ring
      rw [mul_assoc (16 * C_T2), h1]
      exact (mul_le_mul_of_nonneg_right (by nlinarith only [hCT2_le_pow, hCV_ge1, hC_T2]) (by positivity)).trans
        (hcrush_x 16 (by norm_num) (by norm_num) (5 * A + 42) (by linarith))
    have hDRM : (D : ℝ) * (R : ℝ) / M ≤ x ^ (-39 / 10 * δ) := by
      rw [div_le_iff₀ hMpos]
      calc (D : ℝ) * (R : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ) := hDRhi
        _ = x ^ (-39 / 10 * δ) * x ^ ((1 : ℝ) / 2 + 49 / 10 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ (-39 / 10 * δ) * M := mul_le_mul_of_nonneg_left hMlo (by positivity)
    calc _ ≤ x ^ (δ / 100) * ((4 * x) ^ 2 * x ^ (-39 / 10 * δ)) :=
          mul_le_mul hlog_bd (mul_le_mul (pow_le_pow_left₀ (by positivity) hMN 2) hDRM (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = 16 * x ^ (δ / 100) * x ^ (-39 / 10 * δ) * x ^ 2 := by ring
      _ ≤ x ^ (δ / 100) * x ^ (δ / 100) * x ^ (-39 / 10 * δ) * x ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hxδ_big]) (by positivity)) (by positivity)) (by positivity)
      _ = x ^ (-388 / 100 * δ) * x ^ 2 := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
      _ ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_zero x)) (sq_nonneg x)
      _ = x ^ 2 := one_mul _
  -- 3. `C_T2 * D * M * (M * N^2 * D_q^3 / (D * z₀))`: crushed by `z₀`!
  have hB3 : C_T2 * (D : ℝ) * M * (M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (z₀ : ℝ))) ≤ U / 16 := by
    rw [hU_eq, div_div, le_div_iff₀ (by positivity)]
    have hz_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (show 0 < z₀ by omega)
    have hrew : C_T2 * (D : ℝ) * M * (M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (z₀ : ℝ))) * ((Real.log x) ^ (2 * A + 30) * 16) =
        (M * N) ^ 2 * ((16 * C_T2 * D_q ^ 3 * (Real.log x) ^ (2 * A + 30)) / (z₀ : ℝ)) := by
      field_simp [hDpos.ne', hz_pos.ne']
    rw [hrew]
    have hnum_le : 256 * C_T2 * D_q ^ 3 * (Real.log x) ^ (2 * A + 30) ≤ (z₀ : ℝ) := by
      have h1 : D_q ^ 3 * (Real.log x) ^ (2 * A + 30) = (Real.log x) ^ (5 * A + 42) := by
        rw [hDq_eq]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
        congr 1; push_cast; ring
      rw [mul_assoc (256 * C_T2), h1]
      have hsq : 256 * C_T2 * (Real.log x) ^ (5 * A + 42) ≤ Real.sqrt (z₀ : ℝ) :=
        hz0_use (256 * C_T2) (5 * A + 42) (by positivity)
          (le_trans (by have hCg1 : (1 : ℝ) ≤ (C_g + 1) ^ 2 := one_le_pow₀ (by linarith only [hCg]); nlinarith only [hC_T2, hCg1]) (le_max_left _ _))
          (by linarith)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (z₀ : ℝ) := by
        have : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast (show 1 ≤ z₀ by omega)
        exact Real.one_le_sqrt.mpr this
      exact hsq.trans ((le_self_pow₀ (n := 2) hsq1 (by norm_num)).trans_eq (Real.sq_sqrt hz_pos.le))
    have hdiv : (16 * C_T2 * D_q ^ 3 * (Real.log x) ^ (2 * A + 30)) / (z₀ : ℝ) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hz_pos (by norm_num)]; linarith only [hnum_le]
    calc (M * N) ^ 2 * _ ≤ (4 * x) ^ 2 * (1 / 16) := mul_le_mul (pow_le_pow_left₀ (by positivity) hMN 2) hdiv (by positivity) (by positivity)
      _ = x ^ 2 := by ring
  -- 4. `C_T2 * D * M * (M * N * D_q^2 / z₀) = C_T2 * (M * N)^2 * (D / N) * D_q^2 / z₀` (saves BOTH `D/N ≤ x^{-5.8δ}` AND `1/z₀`!):
  have hB4 : C_T2 * (D : ℝ) * M * (M * N * D_q ^ 2 / (z₀ : ℝ)) ≤ U / 16 := by
    rw [hU_eq, div_div, le_div_iff₀ (by positivity)]
    have hz_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (show 0 < z₀ by omega)
    have hrew : C_T2 * (D : ℝ) * M * (M * N * D_q ^ 2 / (z₀ : ℝ)) * ((Real.log x) ^ (2 * A + 30) * 16) =
        (M * N) ^ 2 * ((D : ℝ) / N) * ((16 * C_T2 * D_q ^ 2 * (Real.log x) ^ (2 * A + 30)) / (z₀ : ℝ)) := by
      field_simp [hNpos.ne', hz_pos.ne']
    rw [hrew]
    have hDN : (D : ℝ) / N ≤ 1 := by
      rw [div_le_one hNpos]
      exact hD_rpow_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hNlo)
    have hnum_le : 256 * C_T2 * D_q ^ 2 * (Real.log x) ^ (2 * A + 30) ≤ (z₀ : ℝ) := by
      have h1 : D_q ^ 2 * (Real.log x) ^ (2 * A + 30) = (Real.log x) ^ (4 * A + 38) := by
        rw [hDq_eq]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
        congr 1; push_cast; ring
      rw [mul_assoc (256 * C_T2), h1]
      have hsq : 256 * C_T2 * (Real.log x) ^ (4 * A + 38) ≤ Real.sqrt (z₀ : ℝ) :=
        hz0_use (256 * C_T2) (4 * A + 38) (by positivity)
          (le_trans (by have hCg1 : (1 : ℝ) ≤ (C_g + 1) ^ 2 := one_le_pow₀ (by linarith only [hCg]); nlinarith only [hC_T2, hCg1]) (le_max_left _ _))
          (by linarith)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (z₀ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ z₀ by omega))
      exact hsq.trans ((le_self_pow₀ (n := 2) hsq1 (by norm_num)).trans_eq (Real.sq_sqrt hz_pos.le))
    have hdiv : (16 * C_T2 * D_q ^ 2 * (Real.log x) ^ (2 * A + 30)) / (z₀ : ℝ) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hz_pos (by norm_num)]; linarith only [hnum_le]
    calc (M * N) ^ 2 * ((D : ℝ) / N) * _ ≤ (4 * x) ^ 2 * 1 * (1 / 16) :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hMN 2) hDN (by positivity) (by positivity)) hdiv (by positivity) (by positivity)
      _ = x ^ 2 := by ring
  exact ⟨hB1, hB2, hB3, hB4⟩


private lemma type2_box_B5_B89 {δ A C_T2 C_V C_g x M N T_trunc D_q E_grh J_R U : ℝ} {D R z₀ F₀ K_dec : ℕ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) (hA : 0 < A) (hC_T2 : 0 < C_T2) (hCg : 0 < C_g)
    (hxe : Real.exp 10000 ≤ x) (hxpos : 0 < x) (hx1 : 1 ≤ x)
    (hlogx_big : 512 * C_T2 + 10000 ≤ Real.log x) (hlogx : 10000 ≤ Real.log x) (hlog1 : 1 ≤ Real.log x)
    (hDpos : (0 : ℝ) < (D : ℝ)) (hRpos : (0 : ℝ) < (R : ℝ)) (hMpos : 0 < M) (hNpos : 0 < N)
    (hN1 : 1 ≤ N) (hz0_ge2 : 2 ≤ z₀) (hF0_ge1 : 1 ≤ F₀)
    (hF0_le : (F₀ : ℝ) ≤ (Real.log x) ^ (8 * A + 60))
    (hF0_ge_floor : (Real.log x) ^ (8 * A + 60) < (F₀ : ℝ) + 1)
    (hD_rpow_hi : (D : ℝ) ≤ x ^ ((3 : ℝ) / 7 + δ / 100))
    (hR_le : (R : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 10 - 4 * δ))
    (hNlo : x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) ≤ N)
    (hNhi : N ≤ x ^ ((1 : ℝ) / 2 - 49 / 10 * δ))
    (hMN : M * N ≤ 4 * x)
    (hxδ_big : (10 ^ 25 : ℝ) ≤ x ^ (δ / 100))
    (hJR_nn : 0 ≤ J_R) (hJR_le : J_R ≤ 2 * Real.log x)
    (hT_nn : 0 ≤ T_trunc) (hT_dec : T_trunc⁻¹ ^ (K_dec - 1) ≤ x ^ (-10 : ℝ))
    (hDq_eq : D_q = (Real.log x) ^ (A + 4))
    (hE_eq : E_grh = (C_g * (F₀ : ℝ) * (Real.log (2 * (F₀ : ℝ) * (2 * N))) ^ 2 + 1) * (2 * N / Real.sqrt (z₀ : ℝ)))
    (hU_eq : U = x ^ 2 / (Real.log x) ^ (2 * A + 30))
    (hCT2_ge1 : (1 : ℝ) ≤ (C_T2 + 1) ^ 4) (hCV_ge1 : (1 : ℝ) ≤ (C_V + 1) ^ 4)
    (hCT2_le_pow : C_T2 ≤ (C_T2 + 1) ^ 4)
    (hcrush_x : ∀ (c1 : ℝ), 0 ≤ c1 → c1 ≤ 10 ^ 25 → ∀ (e1 : ℝ), e1 ≤ 200 * A + 1000 →
      c1 * (C_T2 + 1) ^ 4 * (C_V + 1) ^ 4 * (Real.log x) ^ e1 ≤ x ^ (δ / 100))
    (hz0_use : ∀ (c0 e0 : ℝ), 0 ≤ c0 → c0 ≤ max (10 ^ 10 * (C_T2 + 1) * (C_g + 1) ^ 2) (10 ^ 10) →
      e0 ≤ 50 * A + 500 → c0 * (Real.log x) ^ e0 ≤ Real.sqrt (z₀ : ℝ)) :
    C_T2 * (D : ℝ) * M * (M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (z₀ : ℝ) ^ 2)) ≤ U / 16 ∧
    C_T2 * (D : ℝ) * M * (M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ))) ≤ U / 16 ∧
    C_T2 * (D : ℝ) * M * (M * D_q ^ 6 * N * J_R) ≤ U / 16 ∧
    C_T2 * (D : ℝ) * M * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) +
      C_T2 * (D : ℝ) * M * (J_R * (M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1))) ≤ U / 8 := by
  have hDq_nn : 0 ≤ D_q := by rw [hDq_eq]; positivity
  have hE_nn : 0 ≤ E_grh := by rw [hE_eq]; positivity
  -- 5. `C_T2 * D * M * (M * D_q^4 * F₀ / D * (E_grh^2 + D_q^4 * N^2 / z₀^2))`: crushed by `z₀`!
  have hB5 : C_T2 * (D : ℝ) * M * (M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (z₀ : ℝ) ^ 2)) ≤ U / 16 := by
    rw [hU_eq, div_div, le_div_iff₀ (by positivity)]
    have hz_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (show 0 < z₀ by omega)
    
    have hF0_1 : (1 : ℝ) ≤ (F₀ : ℝ) := by exact_mod_cast hF0_ge1
    have hlog_arg : Real.log (2 * (F₀ : ℝ) * (2 * N)) ≤ 2 * Real.log x := by
      have h2FN_le : 2 * (F₀ : ℝ) * (2 * N) ≤ x ^ 2 := by
        have hN_x : N ≤ x := hNhi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x))
        have h4F : 4 * (F₀ : ℝ) ≤ x := by
          have h1 : 4 * (Real.log x) ^ (8 * A + 60) ≤ x ^ (δ / 100) :=
            (mul_le_mul_of_nonneg_right (by nlinarith only [hCT2_ge1, hCV_ge1]) (by positivity)).trans
              (hcrush_x 4 (by norm_num) (by norm_num) (8 * A + 60) (by linarith))
          exact (mul_le_mul_of_nonneg_left hF0_le (by norm_num)).trans
            (h1.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : δ / 100 ≤ 1)).trans_eq (Real.rpow_one x)))
        calc 2 * (F₀ : ℝ) * (2 * N) = (4 * (F₀ : ℝ)) * N := by ring
          _ ≤ x * x := mul_le_mul h4F hN_x hNpos.le hxpos.le
          _ = x ^ 2 := (sq x).symm
      calc Real.log (2 * (F₀ : ℝ) * (2 * N)) ≤ Real.log (x ^ 2) :=
            Real.log_le_log (by positivity) h2FN_le
        _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; ring
    have hE_le : E_grh ≤ (4 * (C_g + 1) * (Real.log x) ^ (8 * A + 62)) * (2 * N / Real.sqrt (z₀ : ℝ)) := by
      rw [hE_eq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hlog_nn : 0 ≤ Real.log (2 * (F₀ : ℝ) * (2 * N)) :=
        Real.log_nonneg (by nlinarith only [hF0_1, hN1])
      have hsq := pow_le_pow_left₀ hlog_nn hlog_arg 2
      have h1 : C_g * (F₀ : ℝ) * (Real.log (2 * (F₀ : ℝ) * (2 * N))) ^ 2 ≤
          4 * C_g * (Real.log x) ^ (8 * A + 62) := by
        calc _ ≤ C_g * (Real.log x) ^ (8 * A + 60) * (2 * Real.log x) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hF0_le hCg.le) hsq (sq_nonneg _) (by positivity)
          _ = 4 * C_g * ((Real.log x) ^ (8 * A + 60) * (Real.log x) ^ (2 : ℝ)) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          _ = 4 * C_g * (Real.log x) ^ (8 * A + 62) := by rw [← Real.rpow_add (by linarith)]; congr 2; ring
      have h2 : (1 : ℝ) ≤ 4 * (Real.log x) ^ (8 * A + 62) := by
        have : (1 : ℝ) ≤ (Real.log x) ^ (8 * A + 62) := Real.one_le_rpow hlog1 (by positivity)
        linarith only [this]
      linarith only [h1, h2]
    have hEsq_add : E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (z₀ : ℝ) ^ 2 ≤
        (65 * (C_g + 1) ^ 2 * (Real.log x) ^ (16 * A + 124)) * (N ^ 2 / (z₀ : ℝ)) := by
      have h1 : E_grh ^ 2 ≤ (64 * (C_g + 1) ^ 2 * (Real.log x) ^ (16 * A + 124)) * (N ^ 2 / (z₀ : ℝ)) := by
        refine (pow_le_pow_left₀ (by positivity) hE_le 2).trans_eq ?_
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hz_pos.le, mul_pow,
          ← Real.rpow_natCast ((Real.log x) ^ (8 * A + 62)), ← Real.rpow_mul (by linarith)]
        push_cast; ring_nf
      have h2 : D_q ^ 4 * N ^ 2 / (z₀ : ℝ) ^ 2 ≤ ((C_g + 1) ^ 2 * (Real.log x) ^ (16 * A + 124)) * (N ^ 2 / (z₀ : ℝ)) := by
        have hDq4 : D_q ^ 4 ≤ (Real.log x) ^ (16 * A + 124) := by
          rw [hDq_eq]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          exact Real.rpow_le_rpow_of_exponent_le hlog1 (by push_cast; linarith)
        have hz1' : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast (show 1 ≤ z₀ by omega)
        have hz1 : (1 : ℝ) / (z₀ : ℝ) ^ 2 ≤ 1 / (z₀ : ℝ) :=
          one_div_le_one_div_of_le hz_pos (by nlinarith only [hz1'])
        have hCg1 : (1 : ℝ) ≤ (C_g + 1) ^ 2 := one_le_pow₀ (by linarith only [hCg])
        calc D_q ^ 4 * N ^ 2 / (z₀ : ℝ) ^ 2 = D_q ^ 4 * N ^ 2 * (1 / (z₀ : ℝ) ^ 2) := by ring
          _ ≤ (Real.log x) ^ (16 * A + 124) * N ^ 2 * (1 / (z₀ : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hDq4 (sq_nonneg N)) hz1 (by positivity) (by positivity)
          _ = 1 * (Real.log x) ^ (16 * A + 124) * (N ^ 2 / (z₀ : ℝ)) := by ring
          _ ≤ (C_g + 1) ^ 2 * (Real.log x) ^ (16 * A + 124) * (N ^ 2 / (z₀ : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCg1 (by positivity)) (by positivity)
      linarith only [h1, h2]
    have hrew : C_T2 * (D : ℝ) * M * (M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) *
          ((65 * (C_g + 1) ^ 2 * (Real.log x) ^ (16 * A + 124)) * (N ^ 2 / (z₀ : ℝ)))) *
          ((Real.log x) ^ (2 * A + 30) * 16) =
        (M * N) ^ 2 * ((1040 * C_T2 * (C_g + 1) ^ 2 * D_q ^ 4 * (F₀ : ℝ) *
          (Real.log x) ^ (16 * A + 124) * (Real.log x) ^ (2 * A + 30)) / (z₀ : ℝ)) := by
      field_simp [hDpos.ne', hz_pos.ne']; ring
    have hstep1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEsq_add (by positivity : 0 ≤ M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ)))
        (by positivity : 0 ≤ C_T2 * (D : ℝ) * M))
      (by positivity : 0 ≤ (Real.log x) ^ (2 * A + 30) * 16)
    refine hstep1.trans ?_
    rw [hrew]
    have hnum_le : 16 * (1040 * C_T2 * (C_g + 1) ^ 2 * D_q ^ 4 * (F₀ : ℝ) *
        (Real.log x) ^ (16 * A + 124) * (Real.log x) ^ (2 * A + 30)) ≤ (z₀ : ℝ) := by
      have hexp : D_q ^ 4 * (F₀ : ℝ) * (Real.log x) ^ (16 * A + 124) * (Real.log x) ^ (2 * A + 30) ≤
          (Real.log x) ^ (30 * A + 230) := by
        have hDq4 : D_q ^ 4 = (Real.log x) ^ (4 * A + 16) := by
          rw [hDq_eq]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
        calc _ ≤ (Real.log x) ^ (4 * A + 16) * (Real.log x) ^ (8 * A + 60) *
              (Real.log x) ^ (16 * A + 124) * (Real.log x) ^ (2 * A + 30) := by
              rw [hDq4]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hF0_le (by positivity)) (by positivity)) (by positivity)
          _ = (Real.log x) ^ (30 * A + 230) := by
              rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 1; ring
      have hsq : 16640 * C_T2 * (C_g + 1) ^ 2 * (Real.log x) ^ (30 * A + 230) ≤ Real.sqrt (z₀ : ℝ) :=
        hz0_use (16640 * C_T2 * (C_g + 1) ^ 2) (30 * A + 230) (by positivity)
          (le_trans (by nlinarith only [hC_T2, (by positivity : 0 ≤ (C_g + 1) ^ 2)]) (le_max_left _ _))
          (by linarith)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (z₀ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ z₀ by omega))
      have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 16640 * C_T2 * (C_g + 1) ^ 2)
      have h16 : 16 * (1040 * C_T2 * (C_g + 1) ^ 2 * D_q ^ 4 * (F₀ : ℝ) *
          (Real.log x) ^ (16 * A + 124) * (Real.log x) ^ (2 * A + 30)) =
          16640 * C_T2 * (C_g + 1) ^ 2 * (D_q ^ 4 * (F₀ : ℝ) * (Real.log x) ^ (16 * A + 124) * (Real.log x) ^ (2 * A + 30)) := by ring
      rw [h16]
      exact (hmul.trans hsq).trans ((le_self_pow₀ (n := 2) hsq1 (by norm_num)).trans_eq (Real.sq_sqrt hz_pos.le))
    have hdiv : (1040 * C_T2 * (C_g + 1) ^ 2 * D_q ^ 4 * (F₀ : ℝ) *
        (Real.log x) ^ (16 * A + 124) * (Real.log x) ^ (2 * A + 30)) / (z₀ : ℝ) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hz_pos (by norm_num)]; linarith only [hnum_le]
    calc (M * N) ^ 2 * _ ≤ (4 * x) ^ 2 * (1 / 16) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hMN 2) hdiv (by positivity) (by positivity)
      _ = x ^ 2 := by ring
  -- 6. `C_T2 * D * M * (M * D_q^6 * N^2 / (D * F₀))`: crushed by `F₀ = ⌊(log x)^{8 A + 60}⌋₊`!
  have hB6 : C_T2 * (D : ℝ) * M * (M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ))) ≤ U / 16 := by
    rw [hU_eq, div_div, le_div_iff₀ (by positivity)]
    have hF0_pos : (0 : ℝ) < (F₀ : ℝ) := Nat.cast_pos.mpr hF0_ge1
    have hrew : C_T2 * (D : ℝ) * M * (M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ))) * ((Real.log x) ^ (2 * A + 30) * 16) =
        (M * N) ^ 2 * ((16 * C_T2 * D_q ^ 6 * (Real.log x) ^ (2 * A + 30)) / (F₀ : ℝ)) := by
      field_simp [hDpos.ne', hF0_pos.ne']
    rw [hrew]
    have hF0_ge : (Real.log x) ^ (8 * A + 60) / 2 ≤ (F₀ : ℝ) := by
      have h2 : (2 : ℝ) ≤ (Real.log x) ^ (8 * A + 60) := by
        calc (2 : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
          _ ≤ (Real.log x) ^ (8 * A + 60) := Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
      linarith only [hF0_ge_floor, h2]
    have hnum_le : 512 * C_T2 * D_q ^ 6 * (Real.log x) ^ (2 * A + 30) ≤ (Real.log x) ^ (8 * A + 60) := by
      have h1 : D_q ^ 6 * (Real.log x) ^ (2 * A + 30) = (Real.log x) ^ (8 * A + 54) := by
        rw [hDq_eq]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
        congr 1; push_cast; ring
      rw [mul_assoc (512 * C_T2), h1]
      have hC_log6 : 512 * C_T2 ≤ (Real.log x) ^ (6 : ℝ) := by
        calc 512 * C_T2 ≤ (Real.log x) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [hlogx_big]
          _ ≤ (Real.log x) ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
      calc 512 * C_T2 * (Real.log x) ^ (8 * A + 54)
          ≤ (Real.log x) ^ (6 : ℝ) * (Real.log x) ^ (8 * A + 54) := mul_le_mul_of_nonneg_right hC_log6 (by positivity)
        _ = (Real.log x) ^ (8 * A + 60) := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have hdiv : (16 * C_T2 * D_q ^ 6 * (Real.log x) ^ (2 * A + 30)) / (F₀ : ℝ) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hF0_pos (by norm_num)]; linarith only [hnum_le, hF0_ge]
    calc (M * N) ^ 2 * _ ≤ (4 * x) ^ 2 * (1 / 16) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hMN 2) hdiv (by positivity) (by positivity)
      _ = x ^ 2 := by ring
  -- 7. `C_T2 * D * M * (M * D_q^6 * N * J_R) = C_T2 * D_q^6 * J_R * (M * N)^2 * (D / N)`:
  have hB7 : C_T2 * (D : ℝ) * M * (M * D_q ^ 6 * N * J_R) ≤ U / 16 := by
    rw [hU_eq, div_div, le_div_iff₀ (by positivity)]
    have hrew : C_T2 * (D : ℝ) * M * (M * D_q ^ 6 * N * J_R) * ((Real.log x) ^ (2 * A + 30) * 16) =
        (16 * C_T2 * D_q ^ 6 * J_R * (Real.log x) ^ (2 * A + 30)) * ((M * N) ^ 2 * ((D : ℝ) / N)) := by
      field_simp [hNpos.ne']
    rw [hrew]
    have hlog_bd : 16 * C_T2 * D_q ^ 6 * J_R * (Real.log x) ^ (2 * A + 30) ≤ x ^ (δ / 100) := by
      have h1 : D_q ^ 6 * J_R * (Real.log x) ^ (2 * A + 30) ≤ 2 * (Real.log x) ^ (8 * A + 55) := by
        have hDq6 : D_q ^ 6 = (Real.log x) ^ (6 * A + 24) := by
          rw [hDq_eq]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
        rw [hDq6]
        calc (Real.log x) ^ (6 * A + 24) * J_R * (Real.log x) ^ (2 * A + 30)
            ≤ (Real.log x) ^ (6 * A + 24) * (2 * Real.log x) * (Real.log x) ^ (2 * A + 30) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJR_le (by positivity)) (by positivity)
          _ = 2 * ((Real.log x) ^ (6 * A + 24) * (Real.log x) ^ (1 : ℝ) * (Real.log x) ^ (2 * A + 30)) := by
              rw [Real.rpow_one]; ring
          _ = 2 * (Real.log x) ^ (8 * A + 55) := by
              rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 2; ring
      calc _ = 16 * C_T2 * (D_q ^ 6 * J_R * (Real.log x) ^ (2 * A + 30)) := by ring
        _ ≤ 32 * C_T2 * (Real.log x) ^ (8 * A + 55) := by nlinarith only [h1, hC_T2]
        _ ≤ x ^ (δ / 100) := (mul_le_mul_of_nonneg_right (by nlinarith only [hCT2_le_pow, hCV_ge1, hC_T2]) (by positivity)).trans
            (hcrush_x 32 (by norm_num) (by norm_num) (8 * A + 55) (by linarith))
    have hDN : (D : ℝ) / N ≤ x ^ (-589 / 100 * δ) := by
      rw [div_le_iff₀ hNpos]
      calc (D : ℝ) ≤ x ^ ((3 : ℝ) / 7 + δ / 100) := hD_rpow_hi
        _ = x ^ (-589 / 100 * δ) * x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ (-589 / 100 * δ) * N := mul_le_mul_of_nonneg_left hNlo (by positivity)
    calc _ ≤ x ^ (δ / 100) * ((4 * x) ^ 2 * x ^ (-589 / 100 * δ)) :=
          mul_le_mul hlog_bd (mul_le_mul (pow_le_pow_left₀ (by positivity) hMN 2) hDN (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = 16 * x ^ (δ / 100) * x ^ (-589 / 100 * δ) * x ^ 2 := by ring
      _ ≤ x ^ (δ / 100) * x ^ (δ / 100) * x ^ (-589 / 100 * δ) * x ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hxδ_big]) (by positivity)) (by positivity)) (by positivity)
      _ = x ^ (-587 / 100 * δ) * x ^ 2 := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
      _ ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_zero x)) (sq_nonneg x)
      _ = x ^ 2 := one_mul _
  -- 8 & 9: Tail terms with `T_trunc⁻¹ ^ (K_dec - 1) ≤ x ^ (-10)`:
  have hB89 : C_T2 * (D : ℝ) * M * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) +
      C_T2 * (D : ℝ) * M * (J_R * (M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1))) ≤ U / 8 := by
    rw [hU_eq, div_div, le_div_iff₀ (by positivity)]
    have hD_x : (D : ℝ) ≤ x := hD_rpow_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x))
    have hR_x : (R : ℝ) ≤ x := hR_le.trans (by
      calc 2 * x ^ ((1 : ℝ) / 10 - 4 * δ) ≤ x ^ (δ / 100) * x ^ ((1 : ℝ) / 10 - 4 * δ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hxδ_big]) (by positivity)
        _ = x ^ ((1 : ℝ) / 10 - 399 / 100 * δ) := by rw [← Real.rpow_add hxpos]; exact congrArg (x ^ ·) (by ring)
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x)
    have hM_x : M ≤ 4 * x := by
      have : M * 1 ≤ M * N := mul_le_mul_of_nonneg_left hN1 hMpos.le
      linarith only [this, hMN]
    have hN_x : N ≤ x := hNhi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x))
    have hlog_bd : 16 * C_T2 * (J_R + 1) * (Real.log x) ^ (2 * A + 30) ≤ x := by
      have h1 : (J_R + 1) * (Real.log x) ^ (2 * A + 30) ≤ 3 * (Real.log x) ^ (2 * A + 31) := by
        have hJ : J_R + 1 ≤ 3 * Real.log x := by linarith only [hJR_le, hlogx]
        calc _ ≤ (3 * Real.log x) * (Real.log x) ^ (2 * A + 30) := mul_le_mul_of_nonneg_right hJ (by positivity)
          _ = 3 * ((Real.log x) ^ (1 : ℝ) * (Real.log x) ^ (2 * A + 30)) := by rw [Real.rpow_one]; ring
          _ = 3 * (Real.log x) ^ (2 * A + 31) := by rw [← Real.rpow_add (by linarith)]; congr 2; ring
      have h2 : 48 * C_T2 * (Real.log x) ^ (2 * A + 31) ≤ x ^ (δ / 100) :=
        (mul_le_mul_of_nonneg_right (by nlinarith only [hCT2_le_pow, hCV_ge1, hC_T2]) (by positivity)).trans
          (hcrush_x 48 (by norm_num) (by norm_num) (2 * A + 31) (by linarith))
      have h1' : 16 * C_T2 * (J_R + 1) * (Real.log x) ^ (2 * A + 30) ≤ 48 * C_T2 * (Real.log x) ^ (2 * A + 31) := by
        nlinarith only [h1, hC_T2]
      exact h1'.trans (h2.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : δ / 100 ≤ 1)).trans_eq (Real.rpow_one x)))
    have hsum_le : (C_T2 * (D : ℝ) * M * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) +
        C_T2 * (D : ℝ) * M * (J_R * (M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)))) *
        ((Real.log x) ^ (2 * A + 30) * 8) ≤
        (16 * C_T2 * (J_R + 1) * (Real.log x) ^ (2 * A + 30)) * (32 * x ^ (7 : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) := by
      have hterm1 : (D : ℝ) * M * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2) ≤ 4 * x ^ (7 : ℝ) := by
        rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h1 : (D : ℝ) * M * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2) ≤ x * (4 * x) * (x * x ^ 2 * x ^ 2) :=
          mul_le_mul (mul_le_mul hD_x hM_x hMpos.le hxpos.le)
            (mul_le_mul (mul_le_mul hD_x (pow_le_pow_left₀ hRpos.le hR_x 2) (by positivity) hxpos.le)
              (pow_le_pow_left₀ hNpos.le hN_x 2) (by positivity) (by positivity)) (by positivity) (by positivity)
        exact h1.trans_eq (by ring)
      have hterm2 : (D : ℝ) * M * (M * (R : ℝ) * N ^ 2) ≤ 16 * x ^ (7 : ℝ) := by
        rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h1 : (D : ℝ) * M * (M * (R : ℝ) * N ^ 2) ≤ x * (4 * x) * ((4 * x) * x * x ^ 2) :=
          mul_le_mul (mul_le_mul hD_x hM_x hMpos.le hxpos.le)
            (mul_le_mul (mul_le_mul hM_x hR_x hRpos.le (by positivity))
              (pow_le_pow_left₀ hNpos.le hN_x 2) (by positivity) (by positivity)) (by positivity) (by positivity)
        have h67 : x ^ 6 ≤ x ^ 7 := pow_le_pow_right₀ hx1 (by norm_num)
        exact (h1.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left h67 (by norm_num))
      have hpart1 : (D : ℝ) * M * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2) + J_R * ((D : ℝ) * M * (M * (R : ℝ) * N ^ 2)) ≤
          64 * (J_R + 1) * x ^ (7 : ℝ) := by
        have hJ_nn : 0 ≤ J_R := by positivity
        have hx7_nn : 0 ≤ x ^ (7 : ℝ) := by positivity
        have h2' := mul_le_mul_of_nonneg_left hterm2 hJ_nn
        nlinarith only [hterm1, h2', hJ_nn, hx7_nn]
      have hscale := mul_le_mul_of_nonneg_left hpart1
        (by positivity : 0 ≤ C_T2 * (Real.log x) ^ (2 * A + 30) * 8 * T_trunc⁻¹ ^ (K_dec - 1))
      calc (C_T2 * (D : ℝ) * M * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) +
              C_T2 * (D : ℝ) * M * (J_R * (M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)))) *
              ((Real.log x) ^ (2 * A + 30) * 8)
          = (C_T2 * (Real.log x) ^ (2 * A + 30) * 8 * T_trunc⁻¹ ^ (K_dec - 1)) *
              ((D : ℝ) * M * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2) + J_R * ((D : ℝ) * M * (M * (R : ℝ) * N ^ 2))) := by ring
        _ ≤ (C_T2 * (Real.log x) ^ (2 * A + 30) * 8 * T_trunc⁻¹ ^ (K_dec - 1)) * (64 * (J_R + 1) * x ^ (7 : ℝ)) := hscale
        _ = (16 * C_T2 * (J_R + 1) * (Real.log x) ^ (2 * A + 30)) * (32 * x ^ (7 : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) := by ring
    refine hsum_le.trans ?_
    calc _ ≤ x * (32 * x ^ (7 : ℝ)) * x ^ (-10 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hlog_bd (by positivity)) hT_dec (by positivity) (by positivity)
      _ = 32 * (x ^ (1 : ℝ) * x ^ (7 : ℝ) * x ^ (-10 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 32 * x ^ (-2 : ℝ) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; exact congrArg (32 * ·) (congrArg (x ^ ·) (by norm_num))
      _ ≤ 32 * 1 := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_zero x)) (by norm_num)
      _ ≤ x ^ 2 := by nlinarith only [hx1, (by linarith only [Real.add_one_le_exp (10000 : ℝ), hxe] : (10000 : ℝ) ≤ x)]
  exact ⟨hB5, hB6, hB7, hB89⟩


private lemma type2_box_S2_10abc {δ A C_T2 C_V x M N T_trunc H_0 J_R pref U : ℝ} {D R K_dec : ℕ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) (hA : 0 < A) (hC_T2 : 0 < C_T2)
    (hxpos : 0 < x) (hx1 : 1 ≤ x) (hlog1 : 1 ≤ Real.log x)
    (hDpos : (0 : ℝ) < (D : ℝ)) (hRpos : (0 : ℝ) < (R : ℝ)) (hMpos : 0 < M) (hNpos : 0 < N) (hTpos : 0 < T_trunc)
    (hDRhi : (D : ℝ) * (R : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ))
    (hR_le : (R : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 10 - 4 * δ))
    (hNhi : N ≤ x ^ ((1 : ℝ) / 2 - 49 / 10 * δ))
    (hMN : M * N ≤ 4 * x)
    (hxδ_big : (10 ^ 25 : ℝ) ≤ x ^ (δ / 100))
    (hJR_nn : 0 ≤ J_R) (hJR_le : J_R ≤ 2 * Real.log x)
    (hT_eq : T_trunc = x ^ (δ / 100))
    (hT_dec : T_trunc⁻¹ ^ (K_dec - 1) ≤ x ^ (-10 : ℝ))
    (hH0_eq : H_0 = 16 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc)
    (hpref_eq : pref = M ^ 2 * N / ((D : ℝ) * (R : ℝ)))
    (hU_eq : U = x ^ 2 / (Real.log x) ^ (2 * A + 30))
    (hCV_ge1 : (1 : ℝ) ≤ (C_V + 1) ^ 4)
    (hcrush_x : ∀ (c1 : ℝ), 0 ≤ c1 → c1 ≤ 10 ^ 25 → ∀ (e1 : ℝ), e1 ≤ 200 * A + 1000 →
      c1 * (C_T2 + 1) ^ 4 * (C_V + 1) ^ 4 * (Real.log x) ^ e1 ≤ x ^ (δ / 100)) :
    (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * (N ^ 2 * H_0 ^ 2)) ≤ U ^ 2 / 64 ∧
    (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * (H_0 * N ^ 3 / (D : ℝ))) ≤ U ^ 2 / 64 ∧
    (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1))) ≤ U ^ 2 / 64 := by
  have hCJR2_U2 : (C_T2 * J_R) ^ 2 * ((Real.log x) ^ (2 * A + 30)) ^ 2 * 64 ≤ x ^ (δ / 100) := by
    have h1 : (Real.log x) ^ (2 * A + 30) * (Real.log x) ^ (2 * A + 30) = (Real.log x) ^ (4 * A + 60) := by
      rw [← Real.rpow_add (by linarith)]; exact congrArg (Real.log x ^ ·) (by ring)
    calc (C_T2 * J_R) ^ 2 * ((Real.log x) ^ (2 * A + 30)) ^ 2 * 64
        ≤ (C_T2 * (2 * Real.log x)) ^ 2 * (Real.log x) ^ (4 * A + 60) * 64 := by
          rw [sq ((Real.log x) ^ (2 * A + 30)), h1]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hJR_le hC_T2.le) 2) (by positivity)) (by norm_num)
      _ = 256 * C_T2 ^ 2 * ((Real.log x) ^ (2 : ℝ) * (Real.log x) ^ (4 * A + 60)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = 256 * C_T2 ^ 2 * (Real.log x) ^ (4 * A + 62) := by rw [← Real.rpow_add (by linarith)]; congr 2; ring
      _ ≤ x ^ (δ / 100) := by
          have hC2 : C_T2 ^ 2 ≤ (C_T2 + 1) ^ 4 := by
            have h1' : C_T2 ^ 2 ≤ (C_T2 + 1) ^ 2 := pow_le_pow_left₀ hC_T2.le (by linarith) 2
            exact h1'.trans (pow_le_pow_right₀ (by linarith only [hC_T2]) (by norm_num))
          exact (mul_le_mul_of_nonneg_right (by nlinarith only [hC2, hCV_ge1, sq_nonneg C_T2]) (by positivity)).trans
            (hcrush_x 256 (by norm_num) (by norm_num) (4 * A + 62) (by linarith))
  -- Term 10a: `N^2 * H_0^2`: `((D M)^2 * pref) * N^2 * H_0^2 = 256 * (D R)^3 * (M N)^2 * N * T^2`!
  have h10a : (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * (N ^ 2 * H_0 ^ 2)) ≤ U ^ 2 / 64 := by
    rw [hU_eq, div_pow, div_div, le_div_iff₀ (by positivity)]
    have hrew : (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * (N ^ 2 * H_0 ^ 2)) * (((Real.log x) ^ (2 * A + 30)) ^ 2 * 64) =
        ((C_T2 * J_R) ^ 2 * ((Real.log x) ^ (2 * A + 30)) ^ 2 * 64) *
          (256 * ((D : ℝ) * (R : ℝ)) ^ 3 * (M * N) ^ 2 * N * T_trunc ^ 2) := by
      rw [hpref_eq, hH0_eq]; field_simp [hDpos.ne', hRpos.ne', hMpos.ne']; ring
    rw [hrew]
    have hmon : 256 * ((D : ℝ) * (R : ℝ)) ^ 3 * (M * N) ^ 2 * N * T_trunc ^ 2 ≤
        4096 * x ^ ((4 : ℝ) - 188 / 100 * δ) := by
      have hDR3 : ((D : ℝ) * (R : ℝ)) ^ 3 ≤ x ^ ((3 : ℝ) / 2 + 3 * δ) := by
        refine (pow_le_pow_left₀ (by positivity) hDRhi 3).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
      have hT2' : T_trunc ^ 2 = x ^ (2 / 100 * δ) := by
        rw [hT_eq]; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
      calc _ ≤ 256 * x ^ ((3 : ℝ) / 2 + 3 * δ) * (4 * x) ^ 2 * x ^ ((1 : ℝ) / 2 - 49 / 10 * δ) * x ^ (2 / 100 * δ) := by
            rw [hT2']
            exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hDR3 (by norm_num))
              (pow_le_pow_left₀ (by positivity) hMN 2) (by positivity) (by positivity)) hNhi hNpos.le (by positivity)) (by positivity)
        _ = 4096 * (x ^ ((3 : ℝ) / 2 + 3 * δ) * x ^ (2 : ℝ) * x ^ ((1 : ℝ) / 2 - 49 / 10 * δ) * x ^ (2 / 100 * δ)) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ = 4096 * x ^ ((4 : ℝ) - 188 / 100 * δ) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
    calc _ ≤ x ^ (δ / 100) * (4096 * x ^ ((4 : ℝ) - 188 / 100 * δ)) :=
          mul_le_mul hCJR2_U2 hmon (by positivity) (by positivity)
      _ ≤ x ^ (δ / 100) * (x ^ (δ / 100) * x ^ ((4 : ℝ) - 188 / 100 * δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hxδ_big]) (by positivity)) (by positivity)
      _ = x ^ ((4 : ℝ) - 186 / 100 * δ) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = (x ^ 2) ^ 2 := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  -- Term 10b: `H_0 * N^3 / D`: `((D M)^2 * pref) * (H_0 * N^3 / D) = 16 * (D R) * (M N)^3 * N * T`!
  have h10b : (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * (H_0 * N ^ 3 / (D : ℝ))) ≤ U ^ 2 / 64 := by
    rw [hU_eq, div_pow, div_div, le_div_iff₀ (by positivity)]
    have hrew : (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * (H_0 * N ^ 3 / (D : ℝ))) * (((Real.log x) ^ (2 * A + 30)) ^ 2 * 64) =
        ((C_T2 * J_R) ^ 2 * ((Real.log x) ^ (2 * A + 30)) ^ 2 * 64) *
          (16 * ((D : ℝ) * (R : ℝ)) * (M * N) ^ 3 * N * T_trunc) := by
      rw [hpref_eq, hH0_eq]; field_simp [hDpos.ne', hRpos.ne', hMpos.ne']
    rw [hrew]
    have hmon : 16 * ((D : ℝ) * (R : ℝ)) * (M * N) ^ 3 * N * T_trunc ≤ 1024 * x ^ ((4 : ℝ) - 389 / 100 * δ) := by
      calc _ ≤ 16 * x ^ ((1 : ℝ) / 2 + δ) * (4 * x) ^ 3 * x ^ ((1 : ℝ) / 2 - 49 / 10 * δ) * T_trunc :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hDRhi (by norm_num))
              (pow_le_pow_left₀ (by positivity) hMN 3) (by positivity) (by positivity)) hNhi hNpos.le (by positivity)) (by positivity)
        _ = 1024 * (x ^ ((1 : ℝ) / 2 + δ) * x ^ (3 : ℝ) * x ^ ((1 : ℝ) / 2 - 49 / 10 * δ) * T_trunc) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ = 1024 * x ^ ((4 : ℝ) - 389 / 100 * δ) := by
            rw [hT_eq, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; exact congrArg (1024 * ·) (congrArg (x ^ ·) (by ring))
    calc _ ≤ x ^ (δ / 100) * (1024 * x ^ ((4 : ℝ) - 389 / 100 * δ)) :=
          mul_le_mul hCJR2_U2 hmon (by positivity) (by positivity)
      _ ≤ x ^ (δ / 100) * (x ^ (δ / 100) * x ^ ((4 : ℝ) - 389 / 100 * δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hxδ_big]) (by positivity)) (by positivity)
      _ = x ^ ((4 : ℝ) - 387 / 100 * δ) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = (x ^ 2) ^ 2 := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  -- Term 10c: Stage-2 tail `D R^2 N^2 H_0^2 T^{-(K-1)}`: crushed by `T^{-(K-1)} ≤ x^{-10}`!
  have h10c : (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1))) ≤ U ^ 2 / 64 := by
    rw [hU_eq, div_pow, div_div, le_div_iff₀ (by positivity)]
    have hrew : (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1))) *
          (((Real.log x) ^ (2 * A + 30)) ^ 2 * 64) =
        ((C_T2 * J_R) ^ 2 * ((Real.log x) ^ (2 * A + 30)) ^ 2 * 64) *
          (256 * ((D : ℝ) * (R : ℝ)) ^ 4 * (R : ℝ) * (M * N) ^ 2 * N * T_trunc ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by
      rw [hpref_eq, hH0_eq]; field_simp [hDpos.ne', hRpos.ne', hMpos.ne']; ring
    rw [hrew]
    have hDR_x : (D : ℝ) * (R : ℝ) ≤ x := hDRhi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x))
    have hR_x : (R : ℝ) ≤ x := hR_le.trans (by
      calc 2 * x ^ ((1 : ℝ) / 10 - 4 * δ) ≤ x ^ (δ / 100) * x ^ ((1 : ℝ) / 10 - 4 * δ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hxδ_big]) (by positivity)
        _ = x ^ ((1 : ℝ) / 10 - 399 / 100 * δ) := by rw [← Real.rpow_add hxpos]; exact congrArg (x ^ ·) (by ring)
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x)
    have hN_x : N ≤ x := hNhi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x))
    have hT_x : T_trunc ≤ x := hT_eq ▸ (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : δ / 100 ≤ 1)).trans_eq (Real.rpow_one x)
    have hmon : 256 * ((D : ℝ) * (R : ℝ)) ^ 4 * (R : ℝ) * (M * N) ^ 2 * N * T_trunc ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) ≤
        4096 * x ^ (0 : ℝ) := by
      have h1 : ((D : ℝ) * (R : ℝ)) ^ 4 * (R : ℝ) * (M * N) ^ 2 * N * T_trunc ^ 2 ≤ 16 * x ^ (10 : ℝ) := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h2 := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hDR_x 4) hR_x hRpos.le (by positivity))
          (pow_le_pow_left₀ (by positivity) hMN 2) (by positivity) (by positivity)) hN_x hNpos.le (by positivity))
          (pow_le_pow_left₀ hTpos.le hT_x 2) (by positivity) (by positivity)
        linarith only [h2]
      calc _ ≤ 256 * (16 * x ^ (10 : ℝ)) * x ^ (-10 : ℝ) :=
            mul_le_mul (by linarith only [h1]) hT_dec (by positivity) (by positivity)
        _ = 4096 * (x ^ (10 : ℝ) * x ^ (-10 : ℝ)) := by ring
        _ = 4096 * x ^ (0 : ℝ) := by rw [← Real.rpow_add hxpos]; exact congrArg (4096 * ·) (congrArg (x ^ ·) (by norm_num))
    calc _ ≤ x ^ (δ / 100) * (4096 * x ^ (0 : ℝ)) := mul_le_mul hCJR2_U2 hmon (by positivity) (by positivity)
      _ ≤ x ^ (δ / 100) * (x ^ (δ / 100) * x ^ (0 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hxδ_big]) (by positivity)) (by positivity)
      _ = x ^ (2 / 100 * δ) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = (x ^ 2) ^ 2 := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  exact ⟨h10a, h10b, h10c⟩


private lemma type2_box_S3_monomials {δ x M N T_trunc H_0 L_0 : ℝ} {D R K_dec : ℕ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) (hxpos : 0 < x) (hx1 : 1 ≤ x)
    (hD : 1 ≤ D) (hDpos : (0 : ℝ) < (D : ℝ)) (hRpos : (0 : ℝ) < (R : ℝ))
    (hMpos : 0 < M) (hNpos : 0 < N) (hN1 : 1 ≤ N)
    (hDlo : x ^ ((2 : ℝ) / 5 + 5 * δ) / 2 ≤ (D : ℝ))
    (hD_rpow_hi : (D : ℝ) ≤ x ^ ((3 : ℝ) / 7 + δ / 100))
    (hDRhi : (D : ℝ) * (R : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ))
    (hR_le : (R : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 10 - 4 * δ))
    (hNlo : x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) ≤ N)
    (hNhi : N ≤ x ^ ((1 : ℝ) / 2 - 49 / 10 * δ))
    (hMN : M * N ≤ 4 * x)
    (hDR_M : 32 * (D : ℝ) * (R : ℝ) / M * T_trunc ≤ 1)
    (hxδ_big : (10 ^ 25 : ℝ) ≤ x ^ (δ / 100))
    (hT_eq : T_trunc = x ^ (δ / 100))
    (hT_dec30 : T_trunc⁻¹ ^ (K_dec - 1) ≤ x ^ (-30 : ℝ))
    (hH0_eq : H_0 = 16 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc)
    (hL0_eq : L_0 = 8 * (D : ℝ) * (R : ℝ) / N * T_trunc)
    (hL0D_le1 : L_0 / (D : ℝ) ≤ 1) :
    (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * ((1 / Real.sqrt (D : ℝ)) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
      (6 * H_0 ^ 2 * L_0 ^ 2 * (R : ℝ))) * x ^ (6 / 1000 * δ) ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 2 * δ) ∧
    (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * ((1 / Real.sqrt (D : ℝ)) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
      (3 * H_0 ^ 2)) * x ^ (6 / 1000 * δ) ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 2 * δ) ∧
    (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * ((1 / Real.sqrt (D : ℝ)) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
      (12 * (R : ℝ) ^ 2)) * x ^ (6 / 1000 * δ) ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 2 * δ) ∧
    (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * (2 * L_0 * H_0 ^ 2 * (4 * L_0 ^ 2 * (R : ℝ))) *
      x ^ (3 / 1000 * δ) ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ) ∧
    (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * (2 * L_0 * H_0 ^ 2 * (8 * (R : ℝ) ^ 2)) *
      x ^ (3 / 1000 * δ) ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ) ∧
    (3 * (M * N) ^ 6 * M ^ 2 / (R : ℝ) ^ 4) *
      ((D : ℝ) ^ 2 * (R : ℝ) ^ 5 * H_0 ^ 4 * L_0 ^ 2 * (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) *
        T_trunc⁻¹ ^ (K_dec - 1)) ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ) := by
  have hTpos : 0 < T_trunc := by rw [hT_eq]; positivity
  have hH0_nn : 0 ≤ H_0 := by rw [hH0_eq]; positivity
  have hL0_nn : 0 ≤ L_0 := by rw [hL0_eq]; positivity
  -- Common lower/upper bounds on `D^{-1/2}`, `D^{-3/2}`, `D^{-5/2}`, `N^{-1}`, `T_trunc`, `D_V`:
  have hinvD : 1 / (D : ℝ) ≤ 2 * x ^ (-(2 : ℝ) / 5 - 5 * δ) := by
    rw [div_le_iff₀ hDpos]
    calc (1 : ℝ) = x ^ (-(2 : ℝ) / 5 - 5 * δ) * x ^ ((2 : ℝ) / 5 + 5 * δ) := by
          rw [← Real.rpow_add hxpos]; ring_nf; exact (Real.rpow_zero x).symm
      _ = 2 * x ^ (-(2 : ℝ) / 5 - 5 * δ) * (x ^ ((2 : ℝ) / 5 + 5 * δ) / 2) := by ring
      _ ≤ 2 * x ^ (-(2 : ℝ) / 5 - 5 * δ) * (D : ℝ) := mul_le_mul_of_nonneg_left hDlo (by positivity)
  have hinvSqD : 1 / Real.sqrt (D : ℝ) ≤ 2 * x ^ (-(1 : ℝ) / 5 - 5 / 2 * δ) := by
    have hsqD : x ^ ((1 : ℝ) / 5 + 5 / 2 * δ) / 2 ≤ Real.sqrt (D : ℝ) := by
      rw [Real.le_sqrt (by positivity) hDpos.le, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      have h1 : ((1 : ℝ) / 5 + 5 / 2 * δ) * ((2 : ℕ) : ℝ) = (2 : ℝ) / 5 + 5 * δ := by push_cast; ring
      rw [h1]; linarith only [hDlo, Real.rpow_pos_of_pos hxpos ((2 : ℝ) / 5 + 5 * δ)]
    calc 1 / Real.sqrt (D : ℝ) ≤ 1 / (x ^ ((1 : ℝ) / 5 + 5 / 2 * δ) / 2) :=
          one_div_le_one_div_of_le (by positivity) hsqD
      _ = 2 * x ^ (-(1 : ℝ) / 5 - 5 / 2 * δ) := by
          rw [div_div_eq_mul_div, one_mul, div_eq_mul_inv, ← Real.rpow_neg hxpos.le]; congr 2; ring
  have hinvN : 1 / N ≤ x ^ (-(3 : ℝ) / 7 - 59 / 10 * δ) := by
    rw [div_le_iff₀ hNpos]
    calc (1 : ℝ) = x ^ (-(3 : ℝ) / 7 - 59 / 10 * δ) * x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) := by
          rw [← Real.rpow_add hxpos]; ring_nf; exact (Real.rpow_zero x).symm
      _ ≤ x ^ (-(3 : ℝ) / 7 - 59 / 10 * δ) * N := mul_le_mul_of_nonneg_left hNlo (by positivity)
  -- Bound the 5 `Vne0`/`V0` pure-monomial ratios (times `3 * (M N)^8 / R^4` and `x^{6δ/1000}` from `D_V^2`) by `10^15 * x^{8 - δ}`!
  have hM1 : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * ((1 / Real.sqrt (D : ℝ)) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
      (6 * H_0 ^ 2 * L_0 ^ 2 * (R : ℝ))) * x ^ (6 / 1000 * δ) ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 2 * δ) := by
    have hid : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * ((1 / Real.sqrt (D : ℝ)) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
        (6 * H_0 ^ 2 * L_0 ^ 2 * (R : ℝ))) =
        (18 * 128 ^ 4) * (M * N) ^ 4 * ((D : ℝ) * (R : ℝ)) ^ 10 * (1 / (D : ℝ)) ^ 2 * (1 / Real.sqrt (D : ℝ)) * T_trunc ^ 8 := by
      rw [hH0_eq, hL0_eq]; field_simp [hDpos.ne', hRpos.ne', hMpos.ne', hNpos.ne', (Real.sqrt_pos.mpr hDpos).ne']; ring
    rw [hid]
    have hT8 : T_trunc ^ 8 = x ^ (8 / 100 * δ) := by
      rw [hT_eq]; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
    have hDR10 : ((D : ℝ) * (R : ℝ)) ^ 10 ≤ x ^ ((5 : ℝ) + 10 * δ) := by
      refine (pow_le_pow_left₀ (by positivity) hDRhi 10).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
    have hinvD2 : (1 / (D : ℝ)) ^ 2 ≤ 4 * x ^ (-(4 : ℝ) / 5 - 10 * δ) := by
      refine (pow_le_pow_left₀ (by positivity) hinvD 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxpos.le]; push_cast; ring_nf
    calc _ ≤ (18 * 128 ^ 4) * (4 * x) ^ 4 * x ^ ((5 : ℝ) + 10 * δ) * (4 * x ^ (-(4 : ℝ) / 5 - 10 * δ)) *
          (2 * x ^ (-(1 : ℝ) / 5 - 5 / 2 * δ)) * x ^ (8 / 100 * δ) * x ^ (6 / 1000 * δ) := by
          rw [hT8]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMN 4) (by positivity))
              hDR10 (by positivity) (by positivity)) hinvD2 (by positivity) (by positivity)) hinvSqD (by positivity) (by positivity))
            (by positivity)) (by positivity)
      _ = (18 * 128 ^ 4 * 256 * 8) * (x ^ (4 : ℝ) * x ^ ((5 : ℝ) + 10 * δ) * x ^ (-(4 : ℝ) / 5 - 10 * δ) *
          x ^ (-(1 : ℝ) / 5 - 5 / 2 * δ) * x ^ (8 / 100 * δ) * x ^ (6 / 1000 * δ)) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = (18 * 128 ^ 4 * 256 * 8) * x ^ ((8 : ℝ) - 2414 / 1000 * δ) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          congr 2; ring
      _ ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 2 * δ) :=
          mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by positivity) (by norm_num)
  have hM2 : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * ((1 / Real.sqrt (D : ℝ)) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
      (3 * H_0 ^ 2)) * x ^ (6 / 1000 * δ) ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 2 * δ) := by
    have hid : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * ((1 / Real.sqrt (D : ℝ)) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
        (3 * H_0 ^ 2)) =
        (9 * 64 * 16 ^ 4) * (M * N) ^ 4 * ((D : ℝ) * (R : ℝ)) ^ 7 * (1 / (D : ℝ)) * (1 / Real.sqrt (D : ℝ)) * N ^ 2 * T_trunc ^ 6 := by
      rw [hH0_eq, hL0_eq]; field_simp [hDpos.ne', hRpos.ne', hMpos.ne', hNpos.ne', (Real.sqrt_pos.mpr hDpos).ne']; ring
    rw [hid]
    have hT6 : T_trunc ^ 6 = x ^ (6 / 100 * δ) := by
      rw [hT_eq]; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
    have hDR7 : ((D : ℝ) * (R : ℝ)) ^ 7 ≤ x ^ ((7 : ℝ) / 2 + 7 * δ) := by
      refine (pow_le_pow_left₀ (by positivity) hDRhi 7).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
    have hN2 : N ^ 2 ≤ x ^ ((1 : ℝ) - 98 / 10 * δ) := by
      refine (pow_le_pow_left₀ hNpos.le hNhi 2).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
    calc _ ≤ (9 * 64 * 16 ^ 4) * (4 * x) ^ 4 * x ^ ((7 : ℝ) / 2 + 7 * δ) * (2 * x ^ (-(2 : ℝ) / 5 - 5 * δ)) *
          (2 * x ^ (-(1 : ℝ) / 5 - 5 / 2 * δ)) * x ^ ((1 : ℝ) - 98 / 10 * δ) * x ^ (6 / 100 * δ) * x ^ (6 / 1000 * δ) := by
          rw [hT6]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMN 4) (by positivity))
              hDR7 (by positivity) (by positivity)) hinvD (by positivity) (by positivity)) hinvSqD (by positivity) (by positivity))
            hN2 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (9 * 64 * 16 ^ 4 * 256 * 4) * (x ^ (4 : ℝ) * x ^ ((7 : ℝ) / 2 + 7 * δ) * x ^ (-(2 : ℝ) / 5 - 5 * δ) *
          x ^ (-(1 : ℝ) / 5 - 5 / 2 * δ) * x ^ ((1 : ℝ) - 98 / 10 * δ) * x ^ (6 / 100 * δ) * x ^ (6 / 1000 * δ)) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = (9 * 64 * 16 ^ 4 * 256 * 4) * x ^ ((79 : ℝ) / 10 - 10234 / 1000 * δ) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos,
            ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
      _ ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 2 * δ) :=
          mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by positivity) (by norm_num)
  have hM3 : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * ((1 / Real.sqrt (D : ℝ)) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
      (12 * (R : ℝ) ^ 2)) * x ^ (6 / 1000 * δ) ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 2 * δ) := by
    have hid : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * ((1 / Real.sqrt (D : ℝ)) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
        (12 * (R : ℝ) ^ 2)) =
        (36 * 128 ^ 2) * (M * N) ^ 6 * ((D : ℝ) * (R : ℝ)) ^ 5 * (1 / (D : ℝ)) * (1 / Real.sqrt (D : ℝ)) * T_trunc ^ 4 := by
      rw [hH0_eq, hL0_eq]; field_simp [hDpos.ne', hRpos.ne', hMpos.ne', hNpos.ne', (Real.sqrt_pos.mpr hDpos).ne']; ring
    rw [hid]
    have hT4 : T_trunc ^ 4 = x ^ (4 / 100 * δ) := by
      rw [hT_eq]; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
    have hDR5 : ((D : ℝ) * (R : ℝ)) ^ 5 ≤ x ^ ((5 : ℝ) / 2 + 5 * δ) := by
      refine (pow_le_pow_left₀ (by positivity) hDRhi 5).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
    calc _ ≤ (36 * 128 ^ 2) * (4 * x) ^ 6 * x ^ ((5 : ℝ) / 2 + 5 * δ) * (2 * x ^ (-(2 : ℝ) / 5 - 5 * δ)) *
          (2 * x ^ (-(1 : ℝ) / 5 - 5 / 2 * δ)) * x ^ (4 / 100 * δ) * x ^ (6 / 1000 * δ) := by
          rw [hT4]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMN 6) (by positivity))
              hDR5 (by positivity) (by positivity)) hinvD (by positivity) (by positivity)) hinvSqD (by positivity) (by positivity))
            (by positivity)) (by positivity)
      _ = (36 * 128 ^ 2 * 4096 * 4) * (x ^ (6 : ℝ) * x ^ ((5 : ℝ) / 2 + 5 * δ) * x ^ (-(2 : ℝ) / 5 - 5 * δ) *
          x ^ (-(1 : ℝ) / 5 - 5 / 2 * δ) * x ^ (4 / 100 * δ) * x ^ (6 / 1000 * δ)) := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = (36 * 128 ^ 2 * 4096 * 4) * x ^ ((79 : ℝ) / 10 - 2454 / 1000 * δ) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          congr 2; ring
      _ ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 2 * δ) :=
          mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by positivity) (by norm_num)
  have hM4 : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * (2 * L_0 * H_0 ^ 2 * (4 * L_0 ^ 2 * (R : ℝ))) *
      x ^ (3 / 1000 * δ) ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ) := by
    have hid : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * (2 * L_0 * H_0 ^ 2 * (4 * L_0 ^ 2 * (R : ℝ))) =
        (24 * 8 ^ 3 * 16 ^ 2) * (M * N) ^ 6 * ((D : ℝ) * (R : ℝ)) ^ 4 * (D : ℝ) * (1 / N) * T_trunc ^ 5 := by
      rw [hH0_eq, hL0_eq]; field_simp [hDpos.ne', hRpos.ne', hMpos.ne', hNpos.ne']; ring
    rw [hid]
    have hT5 : T_trunc ^ 5 = x ^ (5 / 100 * δ) := by
      rw [hT_eq]; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
    have hDR4 : ((D : ℝ) * (R : ℝ)) ^ 4 ≤ x ^ ((2 : ℝ) + 4 * δ) := by
      refine (pow_le_pow_left₀ (by positivity) hDRhi 4).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
    calc _ ≤ (24 * 8 ^ 3 * 16 ^ 2) * (4 * x) ^ 6 * x ^ ((2 : ℝ) + 4 * δ) * x ^ ((3 : ℝ) / 7 + δ / 100) *
          x ^ (-(3 : ℝ) / 7 - 59 / 10 * δ) * x ^ (5 / 100 * δ) * x ^ (3 / 1000 * δ) := by
          rw [hT5]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMN 6) (by positivity))
              hDR4 (by positivity) (by positivity)) hD_rpow_hi hDpos.le (by positivity)) hinvN (by positivity) (by positivity))
            (by positivity)) (by positivity)
      _ = (24 * 8 ^ 3 * 16 ^ 2 * 4096) * (x ^ (6 : ℝ) * x ^ ((2 : ℝ) + 4 * δ) * x ^ ((3 : ℝ) / 7 + δ / 100) *
          x ^ (-(3 : ℝ) / 7 - 59 / 10 * δ) * x ^ (5 / 100 * δ) * x ^ (3 / 1000 * δ)) := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = (24 * 8 ^ 3 * 16 ^ 2 * 4096) * x ^ ((8 : ℝ) - 1837 / 1000 * δ) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          congr 2; ring
      _ ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ) :=
          mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by positivity) (by norm_num)
  have hM5 : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * (2 * L_0 * H_0 ^ 2 * (8 * (R : ℝ) ^ 2)) *
      x ^ (3 / 1000 * δ) ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ) := by
    have hid : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * (2 * L_0 * H_0 ^ 2 * (8 * (R : ℝ) ^ 2)) =
        (48 * 8 * 16 ^ 2) * (M * N) ^ 6 * ((D : ℝ) * (R : ℝ)) ^ 3 * N * T_trunc ^ 3 := by
      rw [hH0_eq, hL0_eq]; field_simp [hDpos.ne', hRpos.ne', hMpos.ne', hNpos.ne']; ring
    rw [hid]
    have hT3 : T_trunc ^ 3 = x ^ (3 / 100 * δ) := by
      rw [hT_eq]; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
    have hDR3 : ((D : ℝ) * (R : ℝ)) ^ 3 ≤ x ^ ((3 : ℝ) / 2 + 3 * δ) := by
      refine (pow_le_pow_left₀ (by positivity) hDRhi 3).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
    calc _ ≤ (48 * 8 * 16 ^ 2) * (4 * x) ^ 6 * x ^ ((3 : ℝ) / 2 + 3 * δ) * x ^ ((1 : ℝ) / 2 - 49 / 10 * δ) *
          x ^ (3 / 100 * δ) * x ^ (3 / 1000 * δ) := by
          rw [hT3]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMN 6) (by positivity))
              hDR3 (by positivity) (by positivity)) hNhi hNpos.le (by positivity)) (by positivity)) (by positivity)
      _ = (48 * 8 * 16 ^ 2 * 4096) * (x ^ (6 : ℝ) * x ^ ((3 : ℝ) / 2 + 3 * δ) * x ^ ((1 : ℝ) / 2 - 49 / 10 * δ) *
          x ^ (3 / 100 * δ) * x ^ (3 / 1000 * δ)) := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = (48 * 8 * 16 ^ 2 * 4096) * x ^ ((8 : ℝ) - 1867 / 1000 * δ) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          congr 2; ring
      _ ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ) :=
          mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by positivity) (by norm_num)
  -- Stage-3 tail term (crushed by `T^{-(K-1)} ≤ x^{-30}`!):
  have hM6 : (3 * (M * N) ^ 6 * M ^ 2 / (R : ℝ) ^ 4) *
      ((D : ℝ) ^ 2 * (R : ℝ) ^ 5 * H_0 ^ 4 * L_0 ^ 2 * (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) *
        T_trunc⁻¹ ^ (K_dec - 1)) ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ) := by
    have hD_x : (D : ℝ) ≤ x := hD_rpow_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x))
    have hR_x : (R : ℝ) ≤ x := hR_le.trans (by
      calc 2 * x ^ ((1 : ℝ) / 10 - 4 * δ) ≤ x ^ (δ / 100) * x ^ ((1 : ℝ) / 10 - 4 * δ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hxδ_big]) (by positivity)
        _ = x ^ ((1 : ℝ) / 10 - 399 / 100 * δ) := by rw [← Real.rpow_add hxpos]; exact congrArg (x ^ ·) (by ring)
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x)
    have hM_x : M ≤ 4 * x := by
      have : M * 1 ≤ M * N := mul_le_mul_of_nonneg_left hN1 hMpos.le; linarith only [this, hMN]
    have hN_x : N ≤ x := hNhi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x))
    have hH0_x : H_0 ≤ 16 * x := by
      rw [hH0_eq]
      have heq : 16 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc = 16 * ((D : ℝ) * (R : ℝ) / M * T_trunc) * (R : ℝ) := by ring
      have h2 : (D : ℝ) * (R : ℝ) / M * T_trunc ≤ 1 := by
        have h32 : 32 * ((D : ℝ) * (R : ℝ) / M * T_trunc) ≤ 1 := by
          have : 32 * ((D : ℝ) * (R : ℝ) / M * T_trunc) = 32 * (D : ℝ) * (R : ℝ) / M * T_trunc := by ring
          linarith only [this, hDR_M]
        linarith only [h32, (by positivity : 0 ≤ (D : ℝ) * (R : ℝ) / M * T_trunc)]
      rw [heq]
      calc 16 * ((D : ℝ) * (R : ℝ) / M * T_trunc) * (R : ℝ)
          ≤ 16 * 1 * x := mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hR_x hRpos.le (by norm_num)
        _ = 16 * x := by ring
    have hL0_x : L_0 ≤ x := ((div_le_one hDpos).mp hL0D_le1).trans hD_x
    have hND_sum : N / (D : ℝ) + L_0 * N / (D : ℝ) + 1 ≤ 3 * x := by
      have h1 : N / (D : ℝ) ≤ x := (div_le_self hNpos.le (by exact_mod_cast hD)).trans hN_x
      have h2 : L_0 * N / (D : ℝ) ≤ x := by
        rw [mul_div_right_comm]
        calc (L_0 / (D : ℝ)) * N ≤ 1 * x := mul_le_mul hL0D_le1 hN_x hNpos.le zero_le_one
          _ = x := one_mul x
      linarith only [h1, h2, hx1]
    have hid : (3 * (M * N) ^ 6 * M ^ 2 / (R : ℝ) ^ 4) *
        ((D : ℝ) ^ 2 * (R : ℝ) ^ 5 * H_0 ^ 4 * L_0 ^ 2 * (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) *
          T_trunc⁻¹ ^ (K_dec - 1)) =
        3 * (M * N) ^ 6 * M ^ 2 * (D : ℝ) ^ 2 * (R : ℝ) * H_0 ^ 4 * L_0 ^ 2 *
          (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) * T_trunc⁻¹ ^ (K_dec - 1) := by
      field_simp [hRpos.ne']
    rw [hid]
    have hpoly_part : 3 * (M * N) ^ 6 * M ^ 2 * (D : ℝ) ^ 2 * (R : ℝ) * H_0 ^ 4 * L_0 ^ 2 *
        (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) ≤ (3 * 4 ^ 8 * 16 ^ 4 * 3) * x ^ (18 : ℝ) := by
      rw [show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h1 := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMN 6) (by norm_num : (0 : ℝ) ≤ 3))
        (pow_le_pow_left₀ hMpos.le hM_x 2) (by positivity) (by positivity))
        (pow_le_pow_left₀ hDpos.le hD_x 2) (by positivity) (by positivity))
        hR_x hRpos.le (by positivity))
        (pow_le_pow_left₀ (by positivity) hH0_x 4) (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) hL0_x 2) (by positivity) (by positivity))
        hND_sum (by positivity) (by positivity)
      exact h1.trans_eq (by ring)
    calc _ ≤ ((3 * 4 ^ 8 * 16 ^ 4 * 3) * x ^ (18 : ℝ)) * x ^ (-30 : ℝ) :=
          mul_le_mul hpoly_part hT_dec30 (by positivity) (by positivity)
      _ = (3 * 4 ^ 8 * 16 ^ 4 * 3) * x ^ (-12 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hxpos]; congr 2; norm_num
      _ ≤ 10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ) :=
          mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by positivity) (by norm_num)
  exact ⟨hM1, hM2, hM3, hM4, hM5, hM6⟩


set_option maxHeartbeats 400000 in
private lemma type2_box_S3_10d {δ A C_T2 C_V x M N T_trunc D_q D_V H_0 L_0 J_R pref S3_core U : ℝ} {D R K_dec : ℕ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) (hA : 0 < A) (hC_T2 : 0 < C_T2) (hC_V : 0 < C_V)
    (hxpos : 0 < x) (hx1 : 1 ≤ x) (hlog1 : 1 ≤ Real.log x)
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hDpos : (0 : ℝ) < (D : ℝ)) (hRpos : (0 : ℝ) < (R : ℝ))
    (hMpos : 0 < M) (hNpos : 0 < N) (hN1 : 1 ≤ N) (hDq1 : 1 ≤ D_q)
    (hDlo : x ^ ((2 : ℝ) / 5 + 5 * δ) / 2 ≤ (D : ℝ))
    (hD_rpow_hi : (D : ℝ) ≤ x ^ ((3 : ℝ) / 7 + δ / 100))
    (hDRhi : (D : ℝ) * (R : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ))
    (hR_le : (R : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 10 - 4 * δ))
    (hNlo : x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) ≤ N)
    (hNhi : N ≤ x ^ ((1 : ℝ) / 2 - 49 / 10 * δ))
    (hMN : M * N ≤ 4 * x)
    (hDR_M : 32 * (D : ℝ) * (R : ℝ) / M * T_trunc ≤ 1)
    (hxδ_big : (10 ^ 25 : ℝ) ≤ x ^ (δ / 100))
    (hJR_nn : 0 ≤ J_R) (hJR_le : J_R ≤ 2 * Real.log x)
    (hlog2R_le : Real.log (2 * (R : ℝ)) + 1 ≤ 2 * Real.log x)
    (hT_eq : T_trunc = x ^ (δ / 100))
    (hT_dec30 : T_trunc⁻¹ ^ (K_dec - 1) ≤ x ^ (-30 : ℝ))
    (hDq_eq : D_q = (Real.log x) ^ (A + 4))
    (hDV_nn : 0 ≤ D_V) (hDV_le : D_V ≤ (C_V + 1) * x ^ (3 / 1000 * δ))
    (hH0_eq : H_0 = 16 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc)
    (hL0_eq : L_0 = 8 * (D : ℝ) * (R : ℝ) / N * T_trunc)
    (hpref_eq : pref = M ^ 2 * N / ((D : ℝ) * (R : ℝ)))
    (hS3_eq : S3_core =
      (N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (2 * N / (D : ℝ) + 1) *
        (N ^ 2 *
          (D_q ^ 10 * D_V ^ 2 / Real.sqrt (D : ℝ) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
            (H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ)) ^ 2 +
           D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ)) + 1) * (L_0 / (D : ℝ) + 1) *
            L_0 * H_0 ^ 2 * (L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ)) ^ 2) +
         (D : ℝ) ^ 2 * (R : ℝ) ^ 5 * H_0 ^ 4 * L_0 ^ 2 *
           (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) * T_trunc⁻¹ ^ (K_dec - 1)))
    (hU_eq : U = x ^ 2 / (Real.log x) ^ (2 * A + 30)) (hU_pos : 0 < U)
    (hCV2_le_pow : (C_V + 1) ^ 2 ≤ (C_V + 1) ^ 4)
    (hcrush_x : ∀ (c1 : ℝ), 0 ≤ c1 → c1 ≤ 10 ^ 25 → ∀ (e1 : ℝ), e1 ≤ 200 * A + 1000 →
      c1 * (C_T2 + 1) ^ 4 * (C_V + 1) ^ 4 * (Real.log x) ^ e1 ≤ x ^ (δ / 100)) :
    (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * Real.sqrt S3_core) ≤ U ^ 2 / 64 := by
  have hDq_pos : 0 < D_q := by linarith only [hDq1]
  have hTpos : 0 < T_trunc := by rw [hT_eq]; positivity
  have hH0_nn : 0 ≤ H_0 := by rw [hH0_eq]; positivity
  have hL0_nn : 0 ≤ L_0 := by rw [hL0_eq]; positivity
  have hpref_nn : 0 ≤ pref := by rw [hpref_eq]; positivity
  have hlog2R_nn : 0 ≤ Real.log (2 * (R : ℝ)) + 1 := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have : (1 : ℝ) ≤ 2 * (R : ℝ) := by linarith only [hR1]
    linarith only [Real.log_nonneg this]
  have hS3_nn : 0 ≤ S3_core := by rw [hS3_eq]; positivity
  have hS3_sq : ((C_T2 * (D : ℝ) * M * J_R) ^ 2 * pref) ^ 2 * S3_core ≤ (U ^ 2 / 64) ^ 2 := by
    have hU4 : (U ^ 2 / 64) ^ 2 = x ^ (8 : ℝ) / (((Real.log x) ^ (2 * A + 30)) ^ 2 * 64) ^ 2 := by
      rw [hU_eq, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hLpos : (0 : ℝ) < (Real.log x) ^ (2 * A + 30) := by positivity
      field_simp [hLpos.ne']
    rw [hU4, le_div_iff₀ (by positivity)]
    -- Note: `2 * N / D + 1 ≤ 3 * N / D` since `D ≤ x^{3/7 + δ/100} ≤ x^{3/7 + 5.9δ} ≤ N`,
    -- AND `L_0 / D + 1 ≤ 2` since `L_0 / D = 8 * R * T / N ≤ 1`!
    have hND_ge1 : 1 ≤ N / (D : ℝ) := (one_le_div hDpos).mpr (hD_rpow_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hNlo))
    have h2ND : 2 * N / (D : ℝ) + 1 ≤ 3 * (N / (D : ℝ)) := by rw [mul_div_assoc]; linarith only [hND_ge1]
    have hL0D_le1 : L_0 / (D : ℝ) ≤ 1 := by
      rw [hL0_eq]
      rw [div_le_one hDpos, div_mul_eq_mul_div, div_le_iff₀ hNpos]
      have h1 : 8 * (D : ℝ) * (R : ℝ) * T_trunc ≤ (D : ℝ) * N := by
        have hRT : 8 * (R : ℝ) * T_trunc ≤ N := by
          calc 8 * (R : ℝ) * T_trunc ≤ 8 * (2 * x ^ ((1 : ℝ) / 10 - 4 * δ)) * T_trunc :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le (by norm_num)) (by positivity)
            _ = 16 * (x ^ ((1 : ℝ) / 10 - 4 * δ) * x ^ (δ / 100)) := by rw [hT_eq]; ring
            _ = 16 * x ^ ((1 : ℝ) / 10 - 399 / 100 * δ) := by rw [← Real.rpow_add hxpos]; exact congrArg (16 * ·) (congrArg (x ^ ·) (by ring))
            _ ≤ x ^ (δ / 100) * x ^ ((1 : ℝ) / 10 - 399 / 100 * δ) :=
                mul_le_mul_of_nonneg_right (by linarith only [hxδ_big]) (by positivity)
            _ = x ^ ((1 : ℝ) / 10 - 398 / 100 * δ) := by rw [← Real.rpow_add hxpos]; exact congrArg (x ^ ·) (by ring)
            _ ≤ x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
            _ ≤ N := hNlo
        nlinarith only [hRT, hDpos]
      linarith only [h1]
    have hS3_pref : ((D : ℝ) * M) ^ 4 * pref ^ 2 * ((N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (3 * (N / (D : ℝ)))) =
        3 * (M * N) ^ 6 * M ^ 2 / (R : ℝ) ^ 4 := by
      rw [hpref_eq]; field_simp [hDpos.ne', hRpos.ne']
    -- Also `((D M)^2 * pref)^2 * (N^3 / (D R^2)) * (3 N / D) * N^2 = 3 * (M N)^8 / R^4`!
    have hS3_pref2 : ((D : ℝ) * M) ^ 4 * pref ^ 2 * ((N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (3 * (N / (D : ℝ))) * N ^ 2) =
        3 * (M * N) ^ 8 / (R : ℝ) ^ 4 := by
      rw [hpref_eq]; field_simp [hDpos.ne', hRpos.ne']
    have hCJR4 : (C_T2 * J_R) ^ 4 * ((Real.log x) ^ (2 * A + 30)) ^ 4 * 64 ^ 2 *
        (D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2) * (10 ^ 16) ≤ x ^ (δ / 100) := by
      have hDq12 : D_q ^ 12 = (Real.log x) ^ (12 * A + 48) := by
        rw [hDq_eq]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
      have hL4 : ((Real.log x) ^ (2 * A + 30)) ^ 4 = (Real.log x) ^ (8 * A + 120) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
      have hJR4 : J_R ^ 4 ≤ 16 * (Real.log x) ^ (4 : ℝ) := by
        calc J_R ^ 4 ≤ (2 * Real.log x) ^ 4 := pow_le_pow_left₀ (by positivity) hJR_le 4
          _ = 16 * (Real.log x) ^ (4 : ℝ) := by rw [mul_pow, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have hC4 : C_T2 ^ 4 ≤ (C_T2 + 1) ^ 4 := pow_le_pow_left₀ hC_T2.le (by linarith) 4
      calc _ = 64 ^ 2 * (10 ^ 16) * C_T2 ^ 4 * J_R ^ 4 * ((Real.log x) ^ (2 * A + 30)) ^ 4 *
            D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2 := by ring
        _ ≤ 64 ^ 2 * (10 ^ 16) * (C_T2 + 1) ^ 4 * (16 * (Real.log x) ^ (4 : ℝ)) * (Real.log x) ^ (8 * A + 120) *
            (Real.log x) ^ (12 * A + 48) * (2 * Real.log x) * (C_V + 1) ^ 4 := by
            rw [hL4, hDq12]
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hC4 (by positivity)) hJR4 (by positivity) (by positivity))
              (by positivity)) (by positivity)) hlog2R_le (by positivity) (by positivity)) hCV2_le_pow (by positivity) (by positivity)
        _ = (64 ^ 2 * 32 * 10 ^ 16) * (C_T2 + 1) ^ 4 * (C_V + 1) ^ 4 *
            ((Real.log x) ^ (4 : ℝ) * (Real.log x) ^ (8 * A + 120) * (Real.log x) ^ (12 * A + 48) * (Real.log x) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = (64 ^ 2 * 32 * 10 ^ 16) * (C_T2 + 1) ^ 4 * (C_V + 1) ^ 4 * (Real.log x) ^ (20 * A + 173) := by
            rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 2; ring
        _ ≤ x ^ (δ / 100) := hcrush_x (64 ^ 2 * 32 * 10 ^ 16) (by norm_num) (by norm_num) (20 * A + 173) (by linarith)
    -- Expand `(a + b + c)^2 ≤ 3 * (a^2 + b^2 + c^2)` and `(a + b)^2 ≤ 2 * (a^2 + b^2)`, then bound all 6 monomials!
    have hsq3 : (H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ)) ^ 2 ≤
        3 * (2 * H_0 ^ 2 * L_0 ^ 2 * (R : ℝ) + H_0 ^ 2 + 4 * (R : ℝ) ^ 2) := by
      have h1 : (H_0 * L_0 * Real.sqrt (2 * (R : ℝ))) ^ 2 = 2 * H_0 ^ 2 * L_0 ^ 2 * (R : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      have h2 : ∀ u v w : ℝ, (u + v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := fun u v w => by
        nlinarith only [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
      have h3 := h2 (H_0 * L_0 * Real.sqrt (2 * (R : ℝ))) H_0 (2 * (R : ℝ))
      rw [h1] at h3; linarith only [h3]
    have hsq2 : (L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ)) ^ 2 ≤
        2 * (2 * L_0 ^ 2 * (R : ℝ) + 4 * (R : ℝ) ^ 2) := by
      have h1 : (L_0 * Real.sqrt (2 * (R : ℝ))) ^ 2 = 2 * L_0 ^ 2 * (R : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have h2 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := fun u v => by nlinarith only [sq_nonneg (u - v)]
      have h3 := h2 (L_0 * Real.sqrt (2 * (R : ℝ))) (2 * (R : ℝ))
      rw [h1] at h3; linarith only [h3]
    obtain ⟨hM1, hM2, hM3, hM4, hM5, hM6⟩ := type2_box_S3_monomials
      hδ0 hδ hxpos hx1 hD hDpos hRpos hMpos hNpos hN1 hDlo hD_rpow_hi hDRhi hR_le hNlo hNhi hMN
      hDR_M hxδ_big hT_eq hT_dec30 hH0_eq hL0_eq hL0D_le1
    -- Assemble `hM1..hM6` with `hCJR4`:
    set P_poly : ℝ := (C_T2 * J_R) ^ 4 * ((Real.log x) ^ (2 * A + 30)) ^ 4 * 64 ^ 2 *
      (D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2)
    have hP_poly_nn : 0 ≤ P_poly := by dsimp only [P_poly]; positivity
    have hlog2R_ge1 : 1 ≤ Real.log (2 * (R : ℝ)) + 1 := by
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have : (1 : ℝ) ≤ 2 * (R : ℝ) := by linarith only [hR1]
      linarith only [Real.log_nonneg this]
    have hDq10_le : D_q ^ 10 ≤ D_q ^ 12 := pow_le_pow_right₀ hDq1 (by norm_num)
    have hDq12_ge1 : 1 ≤ D_q ^ 12 := one_le_pow₀ hDq1
    have hCV_sq_ge1 : 1 ≤ (C_V + 1) ^ 2 := one_le_pow₀ (by linarith only [hC_V])
    have hDV2_le : D_V ^ 2 ≤ (C_V + 1) ^ 2 * x ^ (6 / 1000 * δ) := by
      refine (pow_le_pow_left₀ (by positivity) hDV_le 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxpos.le]
      exact congrArg ((C_V + 1) ^ 2 * ·) (congrArg (x ^ ·) (by push_cast; ring))
    -- Bound `((C_T2 * D * M * J_R)^2 * pref)^2 * S3_core * (((Real.log x)^(2 A + 30))^2 * 64)^2`
    -- via `2 * N / D + 1 ≤ 3 * (N / D)` and term-by-term comparison with `hM1..hM6`:
    have hLHS_fac : ((C_T2 * (D : ℝ) * M * J_R) ^ 2 * pref) ^ 2 * S3_core * (((Real.log x) ^ (2 * A + 30)) ^ 2 * 64) ^ 2 ≤
        ((C_T2 * J_R) ^ 4 * ((Real.log x) ^ (2 * A + 30)) ^ 4 * 64 ^ 2) *
          ((3 * (M * N) ^ 8 / (R : ℝ) ^ 4) *
            (D_q ^ 10 * D_V ^ 2 / Real.sqrt (D : ℝ) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
              (H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ)) ^ 2 +
             D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ)) + 1) * (L_0 / (D : ℝ) + 1) *
              L_0 * H_0 ^ 2 * (L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ)) ^ 2) +
           (3 * (M * N) ^ 6 * M ^ 2 / (R : ℝ) ^ 4) *
            ((D : ℝ) ^ 2 * (R : ℝ) ^ 5 * H_0 ^ 4 * L_0 ^ 2 *
              (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) * T_trunc⁻¹ ^ (K_dec - 1))) := by
      rw [hS3_eq]
      have hstep1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2ND (by positivity : 0 ≤ N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)))
        (by positivity : 0 ≤ N ^ 2 *
          (D_q ^ 10 * D_V ^ 2 / Real.sqrt (D : ℝ) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
            (H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ)) ^ 2 +
           D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ)) + 1) * (L_0 / (D : ℝ) + 1) *
            L_0 * H_0 ^ 2 * (L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ)) ^ 2) +
          (D : ℝ) ^ 2 * (R : ℝ) ^ 5 * H_0 ^ 4 * L_0 ^ 2 *
            (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) * T_trunc⁻¹ ^ (K_dec - 1))
      have hstep2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ ((C_T2 * (D : ℝ) * M * J_R) ^ 2 * pref) ^ 2))
        (by positivity : 0 ≤ (((Real.log x) ^ (2 * A + 30)) ^ 2 * 64) ^ 2)
      refine hstep2.trans_eq ?_
      rw [← hS3_pref, ← hS3_pref2]
      set E1 : ℝ :=
        D_q ^ 10 * D_V ^ 2 / Real.sqrt (D : ℝ) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
          (H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ)) ^ 2 +
        D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ)) + 1) * (L_0 / (D : ℝ) + 1) *
          L_0 * H_0 ^ 2 * (L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ)) ^ 2
      set E2 : ℝ :=
        (D : ℝ) ^ 2 * (R : ℝ) ^ 5 * H_0 ^ 4 * L_0 ^ 2 *
          (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) * T_trunc⁻¹ ^ (K_dec - 1)
      ring
    -- Bound each of the 3 blocks inside `hLHS_fac` by `D_q^12 * (log(2R)+1) * (C_V+1)^2 * (const * 10^15 * x^{8 - 1.8δ})`:
    have hpoly_scale : (1 : ℝ) ≤ D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2 :=
      (le_of_eq (by norm_num)).trans (mul_le_mul (mul_le_mul hDq12_ge1 hlog2R_ge1 zero_le_one (by positivity)) hCV_sq_ge1 zero_le_one (by positivity))
    have hblk1 : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) *
        (D_q ^ 10 * D_V ^ 2 / Real.sqrt (D : ℝ) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
          (H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ)) ^ 2) ≤
        (D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2) * (3 * 10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ)) := by
      have hcoeff : D_q ^ 10 * (C_V + 1) ^ 2 ≤ D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2 := by
        calc D_q ^ 10 * (C_V + 1) ^ 2 = D_q ^ 10 * 1 * (C_V + 1) ^ 2 := by ring
          _ ≤ D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul hDq10_le hlog2R_ge1 zero_le_one (by positivity)) (by positivity)
      have hx_cmp : x ^ ((8 : ℝ) - 2 * δ) ≤ x ^ ((8 : ℝ) - 18 / 10 * δ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have h123 : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) *
          ((1 / Real.sqrt (D : ℝ)) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
            (3 * (2 * H_0 ^ 2 * L_0 ^ 2 * (R : ℝ) + H_0 ^ 2 + 4 * (R : ℝ) ^ 2))) * x ^ (6 / 1000 * δ) ≤
          3 * 10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ) := by
        have hdist : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) *
            ((1 / Real.sqrt (D : ℝ)) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
              (3 * (2 * H_0 ^ 2 * L_0 ^ 2 * (R : ℝ) + H_0 ^ 2 + 4 * (R : ℝ) ^ 2))) * x ^ (6 / 1000 * δ) =
            (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * ((1 / Real.sqrt (D : ℝ)) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 * (6 * H_0 ^ 2 * L_0 ^ 2 * (R : ℝ))) * x ^ (6 / 1000 * δ) +
            (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * ((1 / Real.sqrt (D : ℝ)) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 * (3 * H_0 ^ 2)) * x ^ (6 / 1000 * δ) +
            (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * ((1 / Real.sqrt (D : ℝ)) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 * (12 * (R : ℝ) ^ 2)) * x ^ (6 / 1000 * δ) := by ring
        linarith only [hdist, hM1, hM2, hM3, hx_cmp]
      have hstep := mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDV2_le (by positivity : 0 ≤ D_q ^ 10)) (Real.sqrt_nonneg (D : ℝ)))
          hRpos.le) (sq_nonneg L_0)) (sq_nonneg H_0)) hsq3 (sq_nonneg _) (by positivity))
        (by positivity : 0 ≤ 3 * (M * N) ^ 8 / (R : ℝ) ^ 4)
      refine hstep.trans ?_
      have hrew : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) *
          (D_q ^ 10 * ((C_V + 1) ^ 2 * x ^ (6 / 1000 * δ)) / Real.sqrt (D : ℝ) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
            (3 * (2 * H_0 ^ 2 * L_0 ^ 2 * (R : ℝ) + H_0 ^ 2 + 4 * (R : ℝ) ^ 2))) =
          (D_q ^ 10 * (C_V + 1) ^ 2) *
            ((3 * (M * N) ^ 8 / (R : ℝ) ^ 4) *
              ((1 / Real.sqrt (D : ℝ)) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
                (3 * (2 * H_0 ^ 2 * L_0 ^ 2 * (R : ℝ) + H_0 ^ 2 + 4 * (R : ℝ) ^ 2))) * x ^ (6 / 1000 * δ)) := by ring
      rw [hrew]
      exact mul_le_mul hcoeff h123 (by positivity) (by positivity)
    have hblk2 : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) *
        (D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ)) + 1) * (L_0 / (D : ℝ) + 1) *
          L_0 * H_0 ^ 2 * (L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ)) ^ 2) ≤
        (D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2) * (2 * 10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ)) := by
      have hCV_le : C_V + 1 ≤ (C_V + 1) ^ 2 := by nlinarith only [hC_V]
      have h45 : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) *
          (2 * L_0 * H_0 ^ 2 * (2 * (2 * L_0 ^ 2 * (R : ℝ) + 4 * (R : ℝ) ^ 2))) * x ^ (3 / 1000 * δ) ≤
          2 * 10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ) := by
        have hdist : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) *
            (2 * L_0 * H_0 ^ 2 * (2 * (2 * L_0 ^ 2 * (R : ℝ) + 4 * (R : ℝ) ^ 2))) * x ^ (3 / 1000 * δ) =
            (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * (2 * L_0 * H_0 ^ 2 * (4 * L_0 ^ 2 * (R : ℝ))) * x ^ (3 / 1000 * δ) +
            (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) * (2 * L_0 * H_0 ^ 2 * (8 * (R : ℝ) ^ 2)) * x ^ (3 / 1000 * δ) := by ring
        linarith only [hdist, hM4, hM5]
      have hL0D2 : L_0 / (D : ℝ) + 1 ≤ 2 := by linarith only [hL0D_le1]
      have hstep := mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDV_le (by positivity : 0 ≤ D_q ^ 12))
            hlog2R_nn) hL0D2 (by positivity) (by positivity))
          hL0_nn) (sq_nonneg H_0)) hsq2 (sq_nonneg _) (by positivity))
        (by positivity : 0 ≤ 3 * (M * N) ^ 8 / (R : ℝ) ^ 4)
      refine hstep.trans ?_
      have hrew : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) *
          (D_q ^ 12 * ((C_V + 1) * x ^ (3 / 1000 * δ)) * (Real.log (2 * (R : ℝ)) + 1) * 2 *
            L_0 * H_0 ^ 2 * (2 * (2 * L_0 ^ 2 * (R : ℝ) + 4 * (R : ℝ) ^ 2))) =
          (D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1)) *
            ((3 * (M * N) ^ 8 / (R : ℝ) ^ 4) *
              (2 * L_0 * H_0 ^ 2 * (2 * (2 * L_0 ^ 2 * (R : ℝ) + 4 * (R : ℝ) ^ 2))) * x ^ (3 / 1000 * δ)) := by ring
      rw [hrew]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hCV_le (by positivity)) h45 (by positivity) (by positivity)
    have hblk3 : (3 * (M * N) ^ 6 * M ^ 2 / (R : ℝ) ^ 4) *
        ((D : ℝ) ^ 2 * (R : ℝ) ^ 5 * H_0 ^ 4 * L_0 ^ 2 *
          (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) * T_trunc⁻¹ ^ (K_dec - 1)) ≤
        (D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2) * (10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ)) := by
      calc _ ≤ 1 * (10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ)) := by rw [one_mul]; exact hM6
        _ ≤ (D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2) * (10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ)) :=
            mul_le_mul_of_nonneg_right hpoly_scale (by positivity)
    have hsum_blk : ((3 * (M * N) ^ 8 / (R : ℝ) ^ 4) *
          (D_q ^ 10 * D_V ^ 2 / Real.sqrt (D : ℝ) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
            (H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ)) ^ 2 +
           D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ)) + 1) * (L_0 / (D : ℝ) + 1) *
            L_0 * H_0 ^ 2 * (L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ)) ^ 2) +
         (3 * (M * N) ^ 6 * M ^ 2 / (R : ℝ) ^ 4) *
          ((D : ℝ) ^ 2 * (R : ℝ) ^ 5 * H_0 ^ 4 * L_0 ^ 2 *
            (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) * T_trunc⁻¹ ^ (K_dec - 1))) ≤
        (D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2) * (10 ^ 16 * x ^ ((8 : ℝ) - 18 / 10 * δ)) := by
      have hsum3 : (D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2) * (3 * 10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ)) +
          (D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2) * (2 * 10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ)) +
          (D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2) * (10 ^ 15 * x ^ ((8 : ℝ) - 18 / 10 * δ)) ≤
          (D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2) * (10 ^ 16 * x ^ ((8 : ℝ) - 18 / 10 * δ)) := by
        have hnn : 0 ≤ (D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2) * x ^ ((8 : ℝ) - 18 / 10 * δ) := by positivity
        nlinarith only [hnn]
      have hdist : (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) *
            (D_q ^ 10 * D_V ^ 2 / Real.sqrt (D : ℝ) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
              (H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ)) ^ 2 +
             D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ)) + 1) * (L_0 / (D : ℝ) + 1) *
              L_0 * H_0 ^ 2 * (L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ)) ^ 2) =
          (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) *
            (D_q ^ 10 * D_V ^ 2 / Real.sqrt (D : ℝ) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
              (H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ)) ^ 2) +
          (3 * (M * N) ^ 8 / (R : ℝ) ^ 4) *
            (D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ)) + 1) * (L_0 / (D : ℝ) + 1) *
              L_0 * H_0 ^ 2 * (L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ)) ^ 2) := by ring
      linarith only [hdist, hblk1, hblk2, hblk3, hsum3]
    calc ((C_T2 * (D : ℝ) * M * J_R) ^ 2 * pref) ^ 2 * S3_core * (((Real.log x) ^ (2 * A + 30)) ^ 2 * 64) ^ 2
        ≤ ((C_T2 * J_R) ^ 4 * ((Real.log x) ^ (2 * A + 30)) ^ 4 * 64 ^ 2) *
            ((D_q ^ 12 * (Real.log (2 * (R : ℝ)) + 1) * (C_V + 1) ^ 2) * (10 ^ 16 * x ^ ((8 : ℝ) - 18 / 10 * δ))) :=
          hLHS_fac.trans (mul_le_mul_of_nonneg_left hsum_blk (by positivity))
      _ = (P_poly * 10 ^ 16) * x ^ ((8 : ℝ) - 18 / 10 * δ) := by dsimp only [P_poly]; ring
      _ ≤ x ^ (δ / 100) * x ^ ((8 : ℝ) - 18 / 10 * δ) := mul_le_mul_of_nonneg_right hCJR4 (by positivity)
      _ = x ^ ((8 : ℝ) - 179 / 100 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hnn : 0 ≤ (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * Real.sqrt S3_core) := by positivity
  have hrew_sq : ((C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * Real.sqrt S3_core)) ^ 2 =
      ((C_T2 * (D : ℝ) * M * J_R) ^ 2 * pref) ^ 2 * S3_core := by
    rw [← mul_assoc, mul_pow, Real.sq_sqrt hS3_nn]
  rw [← hrew_sq] at hS3_sq
  exact le_of_sq_le_sq_nonneg hnn (by positivity) hS3_sq

/-- Asymptotic wrapper around `part1_type2_uniform_bound`: for any `0 < δ ≤ 1e-8`, `A > 0`,
and `C_g > 0`, every clean dyadic `(D, R)` and Type II box `(M, N)` in the Harman range
satisfies `‖∑ d ∈ D_set, ∑ r ∈ R_set d, c d r * bilApDiscType2 M_set N_set 1 1 (d * r) (a d r)‖ ≤ x / (log x)^{A + 15}`! -/
theorem part1_type2_box_L1_bound (δ A C_g : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) (hA : 0 < A) (hCg : 0 < C_g) :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      let z₀ := harmanZ0 x
      ∀ (D R : ℕ) (M N : ℝ) (D_set M_set N_set : Finset ℕ) (R_set : ℕ → Finset ℕ)
        (a : ℕ → ℕ → ℤ) (c : ℕ → ℕ → ℂ),
        1 ≤ D → 1 ≤ R →
        x ^ ((2 : ℝ) / 5 + 5 * δ) / 2 ≤ (D : ℝ) →
        (D : ℝ) ≤ x ^ ((3 : ℝ) / 7) * (Real.log x) ^ (6 * A + 24) →
        x ^ ((1 : ℝ) / 2 - 2 * δ) / 4 ≤ (D : ℝ) * (R : ℝ) →
        (D : ℝ) * (R : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ) →
        x ^ ((1 : ℝ) / 2 + 49 / 10 * δ) ≤ M →
        x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) ≤ N →
        N ≤ x ^ ((1 : ℝ) / 2 - 49 / 10 * δ) →
        M * N ≤ 4 * x →
        D_set ⊆ Finset.Icc D (2 * D) →
        (∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r => Squarefree r ∧ d.Coprime r)) →
        (∀ d ∈ D_set, (d.divisors.card : ℝ) ≤ (Real.log x) ^ (A + 4)) →
        (∀ d ∈ D_set, ∀ r ∈ R_set d, (r.divisors.card : ℝ) ≤ (Real.log x) ^ (A + 4)) →
        (∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r) ∧ ‖c d r‖ ≤ 1) →
        (∀ m ∈ M_set, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
        (∀ n ∈ N_set, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) →
        (∀ n ∈ N_set, ∀ p ∈ n.primeFactors, z₀ ≤ p) →
        (∀ f ∈ Finset.Icc 2 ⌊(Real.log x) ^ (8 * A + 60)⌋₊, ∀ ψ : DirichletCharacter ℂ f, ψ.IsPrimitive →
          ‖∑ n ∈ N_set, ψ (n : ZMod f)‖ ≤
            (C_g * (f : ℝ) * (Real.log (2 * (f : ℝ) * (2 * N))) ^ 2 + 1) *
              (2 * N / Real.sqrt (z₀ : ℝ))) →
        ‖∑ d ∈ D_set, ∑ r ∈ R_set d,
            c d r * bilApDiscType2 M_set N_set (fun _ => 1) (fun _ => 1) (d * r) (a d r)‖ ≤
          x / (Real.log x) ^ (A + 15) := by
  set K_dec : ℕ := ⌈3000 / δ⌉₊ + 10
  obtain ⟨C_T2, hC_T2, hT2⟩ := part1_type2_uniform_bound K_dec (by dsimp only [K_dec]; omega)
  obtain ⟨C_V, hC_V, hDV_rpow⟩ := card_divisors_le_rpow (δ / 1000) (by positivity)
  -- Collect all asymptotic dominance thresholds into one `∀ᶠ x in atTop`:
  have hlog_poly_power := eventually_const_log_rpow_le_rpow
    (max (10 ^ 25 * (C_T2 + 1) ^ 4 * (C_V + 1) ^ 4) (10 ^ 25)) (200 * A + 1000) (δ / 100) (by positivity)
  have hz0_big := eventually_const_log_rpow_le_sqrt_harmanZ0
    (max (10 ^ 10 * (C_T2 + 1) * (C_g + 1) ^ 2) (10 ^ 10)) (50 * A + 500)
  have hall : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp (512 * C_T2 + 10000) ≤ x ∧
      max (10 ^ 25 * (C_T2 + 1) ^ 4 * (C_V + 1) ^ 4) (10 ^ 25) * (Real.log x) ^ (200 * A + 1000) ≤ x ^ (δ / 100) ∧
      max (10 ^ 10 * (C_T2 + 1) * (C_g + 1) ^ 2) (10 ^ 10) * (Real.log x) ^ (50 * A + 500) ≤ Real.sqrt (harmanZ0 x : ℝ) :=
    (Filter.eventually_ge_atTop (Real.exp (512 * C_T2 + 10000))).and (hlog_poly_power.and hz0_big)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max X₀ 10000, le_max_right _ _, ?_⟩
  intro x hx
  dsimp only
  obtain ⟨hxe_big, hpoly, hz0_dom⟩ := hX₀ x (le_trans (le_max_left _ _) hx)
  have hxe : Real.exp 10000 ≤ x :=
    (Real.exp_le_exp.mpr (by linarith only [hC_T2])).trans hxe_big
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : 1 ≤ x := by linarith only [Real.add_one_le_exp (10000 : ℝ), hxe]
  have hlogx_big : 512 * C_T2 + 10000 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe_big
  have hlogx : 10000 ≤ Real.log x := by linarith only [hlogx_big, hC_T2]
  have hlog1 : 1 ≤ Real.log x := by linarith
  intro D R M N D_set M_set N_set R_set a c hD hR hDlo hDhi hDRlo hDRhi hMlo hNlo hNhi hMN
    hDsub hRsub hτD hτR hac hMset hNset hNrough hgrh
  set z₀ := harmanZ0 x
  set F₀ : ℕ := ⌊(Real.log x) ^ (8 * A + 60)⌋₊
  set T_trunc : ℝ := x ^ (δ / 100)
  set D_q : ℝ := (Real.log x) ^ (A + 4)
  set D_V : ℝ := C_V * (x ^ (3 : ℝ)) ^ (δ / 1000)
  set E_grh : ℝ := (C_g * (F₀ : ℝ) * (Real.log (2 * (F₀ : ℝ) * (2 * N))) ^ 2 + 1) * (2 * N / Real.sqrt (z₀ : ℝ))
  -- Basic parameter inequalities for `part1_type2_uniform_bound`:
  have hR_le : (R : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 10 - 4 * δ) := by
    have h1 : (x ^ ((2 : ℝ) / 5 + 5 * δ) / 2) * (R : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ) :=
      (mul_le_mul_of_nonneg_right hDlo (Nat.cast_nonneg _)).trans hDRhi
    have hsplit : x ^ ((1 : ℝ) / 2 + δ) = x ^ ((2 : ℝ) / 5 + 5 * δ) * x ^ ((1 : ℝ) / 10 - 4 * δ) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    have hpos := Real.rpow_pos_of_pos hxpos ((2 : ℝ) / 5 + 5 * δ)
    nlinarith only [h1, hsplit, hpos]
  have hxδ_big : (10 ^ 25 : ℝ) ≤ x ^ (δ / 100) := by
    have h1 : (10 ^ 25 : ℝ) ≤ max (10 ^ 25 * (C_T2 + 1) ^ 4 * (C_V + 1) ^ 4) (10 ^ 25) := le_max_right _ _
    have h2 : (1 : ℝ) ≤ (Real.log x) ^ (200 * A + 1000) := Real.one_le_rpow hlog1 (by positivity)
    have h3 := mul_le_mul h1 h2 zero_le_one (by positivity)
    linarith only [h3, hpoly]
  have hD_rpow_hi : (D : ℝ) ≤ x ^ ((3 : ℝ) / 7 + δ / 100) := by
    refine hDhi.trans ?_
    have h1 : (Real.log x) ^ (6 * A + 24) ≤ x ^ (δ / 100) := by
      have hpow : (Real.log x) ^ (6 * A + 24) ≤ (Real.log x) ^ (200 * A + 1000) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
      have hm : (1 : ℝ) ≤ max (10 ^ 25 * (C_T2 + 1) ^ 4 * (C_V + 1) ^ 4) (10 ^ 25) :=
        (by norm_num : (1 : ℝ) ≤ 10 ^ 25).trans (le_max_right _ _)
      have := mul_le_mul hm hpow (by positivity) (by positivity)
      linarith only [this, hpoly]
    calc x ^ ((3 : ℝ) / 7) * (Real.log x) ^ (6 * A + 24)
        ≤ x ^ ((3 : ℝ) / 7) * x ^ (δ / 100) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = x ^ ((3 : ℝ) / 7 + δ / 100) := (Real.rpow_add hxpos _ _).symm
  have hM1 : 1 ≤ M := (Real.one_le_rpow hx1 (by positivity)).trans hMlo
  have hN1 : 1 ≤ N := (Real.one_le_rpow hx1 (by positivity)).trans hNlo
  have hT1 : 1 ≤ T_trunc := Real.one_le_rpow hx1 (by positivity)
  have hDq1 : 1 ≤ D_q := Real.one_le_rpow hlog1 (by positivity)
  have hDV1 : 1 ≤ D_V := by
    have h1 := hDV_rpow 1 le_rfl; simp at h1
    calc (1 : ℝ) ≤ C_V := h1
      _ = C_V * 1 := (mul_one _).symm
      _ ≤ C_V * (x ^ (3 : ℝ)) ^ (δ / 1000) :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow (Real.one_le_rpow hx1 (by norm_num)) (by positivity)) hC_V.le
  have hz0_ge2 : 2 ≤ z₀ := by
    have hsq : (10 ^ 10 : ℝ) ≤ Real.sqrt (z₀ : ℝ) := by
      have h1 : (10 ^ 10 : ℝ) ≤ max (10 ^ 10 * (C_T2 + 1) * (C_g + 1) ^ 2) (10 ^ 10) := le_max_right _ _
      have h2 : (1 : ℝ) ≤ (Real.log x) ^ (50 * A + 500) := Real.one_le_rpow hlog1 (by positivity)
      have := mul_le_mul h1 h2 zero_le_one (by positivity)
      linarith only [this, hz0_dom]
    have hge4 : (4 : ℝ) ≤ (z₀ : ℝ) := by
      have := Real.sq_sqrt (Nat.cast_nonneg z₀)
      nlinarith only [hsq, this]
    exact_mod_cast (by linarith only [hge4] : (2 : ℝ) ≤ (z₀ : ℝ))
  have hF0_ge1 : 1 ≤ F₀ := Nat.le_floor (Real.one_le_rpow hlog1 (by positivity))
  have hDR_M : 32 * (D : ℝ) * (R : ℝ) / M * T_trunc ≤ 1 := by
    have h1 : (D : ℝ) * (R : ℝ) / M ≤ x ^ (-39 / 10 * δ) := by
      rw [div_le_iff₀ (by linarith only [hM1])]
      calc (D : ℝ) * (R : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ) := hDRhi
        _ = x ^ (-39 / 10 * δ) * x ^ ((1 : ℝ) / 2 + 49 / 10 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ (-39 / 10 * δ) * M := mul_le_mul_of_nonneg_left hMlo (by positivity)
    calc 32 * (D : ℝ) * (R : ℝ) / M * T_trunc
        = 32 * ((D : ℝ) * (R : ℝ) / M) * T_trunc := by ring
      _ ≤ 32 * x ^ (-39 / 10 * δ) * x ^ (δ / 100) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
      _ = 32 * x ^ (-389 / 100 * δ) := by rw [mul_assoc, ← Real.rpow_add hxpos]; congr 2; ring
      _ ≤ x ^ (δ / 100) * x ^ (-389 / 100 * δ) := mul_le_mul_of_nonneg_right (by linarith only [hxδ_big]) (by positivity)
      _ = x ^ (-388 / 100 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = 1 := Real.rpow_zero x
  have hN_lt_DR : N < (D : ℝ) * (R : ℝ) := by
    have hgap : x ^ ((1 : ℝ) / 2 - 49 / 10 * δ) < x ^ ((1 : ℝ) / 2 - 2 * δ) / 4 := by
      rw [lt_div_iff₀ (by norm_num)]
      calc x ^ ((1 : ℝ) / 2 - 49 / 10 * δ) * 4
          < x ^ ((1 : ℝ) / 2 - 49 / 10 * δ) * x ^ (δ / 100) := mul_lt_mul_of_pos_left (by linarith only [hxδ_big]) (by positivity)
        _ = x ^ ((1 : ℝ) / 2 - 489 / 100 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ ((1 : ℝ) / 2 - 2 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    exact lt_of_le_of_lt hNhi (hgap.trans_le hDRlo)
  have hτ_V : ∀ m : ℕ, 1 ≤ m → m ≤ 64 * R ^ 2 * (⌈8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc⌉₊ + 1) →
      (m.divisors.card : ℝ) ≤ D_V := by
    intro m hm1 hm_le
    refine (hDV_rpow m hm1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg m) ?_ (by positivity)) hC_V.le)
    have hR2_le : (R : ℝ) ^ 2 ≤ x := by
      calc (R : ℝ) ^ 2 ≤ (2 * x ^ ((1 : ℝ) / 10 - 4 * δ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2
        _ = 4 * x ^ ((1 : ℝ) / 5 - 8 * δ) := by rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxpos.le]; push_cast; ring_nf
        _ ≤ x ^ (δ / 100) * x ^ ((1 : ℝ) / 5 - 8 * δ) := mul_le_mul_of_nonneg_right (by linarith only [hxδ_big]) (by positivity)
        _ = x ^ ((1 : ℝ) / 5 - 799 / 100 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x
    have hceil_le : ((⌈8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc⌉₊ + 1 : ℕ) : ℝ) ≤ x := by
      have harg : 8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc ≤ (R : ℝ) := by
        have h1 : 32 * (D : ℝ) * (R : ℝ) / M * T_trunc * (R : ℝ) ≤ 1 * (R : ℝ) :=
          mul_le_mul_of_nonneg_right hDR_M (Nat.cast_nonneg _)
        have hnn : 0 ≤ 8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc := by positivity
        linarith only [h1, hnn, (show 32 * (D : ℝ) * (R : ℝ) / M * T_trunc * (R : ℝ) =
          4 * (8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc) by ring)]
      have hR_half : (R : ℝ) + 2 ≤ x := by
        have hR1 : (R : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 10) :=
          hR_le.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by norm_num))
        have h10 : 4 * x ^ ((1 : ℝ) / 10) ≤ x := by
          calc 4 * x ^ ((1 : ℝ) / 10) ≤ x ^ (δ / 100) * x ^ ((1 : ℝ) / 10) :=
                mul_le_mul_of_nonneg_right (by linarith only [hxδ_big]) (by positivity)
            _ = x ^ ((1 : ℝ) / 10 + δ / 100) := by rw [← Real.rpow_add hxpos]; exact congrArg (x ^ ·) (by ring)
            _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
            _ = x := Real.rpow_one x
        have hx10_ge1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 10) := Real.one_le_rpow hx1 (by norm_num)
        linarith only [hR1, h10, hx10_ge1]
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc), harg, hR_half]
    have hmR : (m : ℝ) ≤ 64 * (R : ℝ) ^ 2 * ((⌈8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc⌉₊ + 1 : ℕ) : ℝ) := by
      have hcast : (m : ℝ) ≤ ((64 * R ^ 2 * (⌈8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc⌉₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hm_le
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    calc (m : ℝ) ≤ 64 * x * x :=
          hmR.trans (mul_le_mul (mul_le_mul_of_nonneg_left hR2_le (by norm_num)) hceil_le (by positivity) (by positivity))
      _ ≤ x * x * x := by
          have : (64 : ℝ) ≤ x := by linarith only [hxδ_big, (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : δ / 100 ≤ 1)).trans_eq (Real.rpow_one x)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hxpos.le) hxpos.le
      _ = x ^ (3 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  -- Bound the RHS of `part1_type2_uniform_bound` by `(x / (Real.log x) ^ (A + 15)) ^ 2`!
  set U : ℝ := (x / (Real.log x) ^ (A + 15)) ^ 2
  have hU_eq : U = x ^ 2 / (Real.log x) ^ (2 * A + 30) := by
    dsimp only [U]; rw [div_pow, ← Real.rpow_natCast ((Real.log x) ^ _), ← Real.rpow_mul (by linarith : 0 ≤ Real.log x)]
    exact congrArg (x ^ 2 / ·) (congrArg (Real.log x ^ ·) (by push_cast; ring))
  have hU_pos : 0 < U := by dsimp only [U]; positivity
  -- Convenient shorthand bounds from `hpoly` and `hz0_dom`:
  have hpoly_use : ∀ (c0 e0 : ℝ), 0 ≤ c0 → c0 ≤ max (10 ^ 25 * (C_T2 + 1) ^ 4 * (C_V + 1) ^ 4) (10 ^ 25) →
      e0 ≤ 200 * A + 1000 → c0 * (Real.log x) ^ e0 ≤ x ^ (δ / 100) := fun c0 e0 hc0 hc0le he0 => by
    calc c0 * (Real.log x) ^ e0
        ≤ max (10 ^ 25 * (C_T2 + 1) ^ 4 * (C_V + 1) ^ 4) (10 ^ 25) * (Real.log x) ^ (200 * A + 1000) :=
          mul_le_mul hc0le (Real.rpow_le_rpow_of_exponent_le hlog1 he0) (by positivity) (by positivity)
      _ ≤ x ^ (δ / 100) := hpoly
  have hz0_use : ∀ (c0 e0 : ℝ), 0 ≤ c0 → c0 ≤ max (10 ^ 10 * (C_T2 + 1) * (C_g + 1) ^ 2) (10 ^ 10) →
      e0 ≤ 50 * A + 500 → c0 * (Real.log x) ^ e0 ≤ Real.sqrt (z₀ : ℝ) := fun c0 e0 hc0 hc0le he0 => by
    calc c0 * (Real.log x) ^ e0
        ≤ max (10 ^ 10 * (C_T2 + 1) * (C_g + 1) ^ 2) (10 ^ 10) * (Real.log x) ^ (50 * A + 500) :=
          mul_le_mul hc0le (Real.rpow_le_rpow_of_exponent_le hlog1 he0) (by positivity) (by positivity)
      _ ≤ Real.sqrt (z₀ : ℝ) := hz0_dom
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hMpos : (0 : ℝ) < M := by linarith only [hM1]
  have hNpos : (0 : ℝ) < N := by linarith only [hN1]
  have hTpos : (0 : ℝ) < T_trunc := by positivity
  set H_0 : ℝ := 16 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc
  set L_0 : ℝ := 8 * (D : ℝ) * (R : ℝ) / N * T_trunc
  set J_R : ℝ := ((Nat.log 2 (2 * R) + 1 : ℕ) : ℝ)
  have hJR_le : J_R ≤ 2 * Real.log x := by
    have h2R_le : (2 * R : ℝ) ≤ x := by
      have h1 : 2 * (R : ℝ) ≤ 4 * x ^ ((1 : ℝ) / 10 - 4 * δ) := by linarith only [hR_le]
      refine h1.trans ?_
      calc 4 * x ^ ((1 : ℝ) / 10 - 4 * δ) ≤ x ^ (δ / 100) * x ^ ((1 : ℝ) / 10 - 4 * δ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hxδ_big]) (by positivity)
        _ = x ^ ((1 : ℝ) / 10 - 399 / 100 * δ) := by rw [← Real.rpow_add hxpos]; exact congrArg (x ^ ·) (by ring)
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x
    have hlog2 : (Nat.log 2 (2 * R) : ℝ) * Real.log 2 ≤ Real.log x := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 (2 * R)) ≤ (2 * R : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * R ≠ 0)
      calc (Nat.log 2 (2 * R) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (Nat.log 2 (2 * R))) := (Real.log_pow 2 _).symm
        _ ≤ Real.log x := Real.log_le_log (by positivity) (hpow.trans h2R_le)
    have hlog2_ge : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    dsimp only [J_R]; push_cast
    nlinarith only [hlog2, hlog2_ge, hlogx]
  have hlog2R_le : Real.log (2 * (R : ℝ)) + 1 ≤ 2 * Real.log x := by
    have h2R_le : 2 * (R : ℝ) ≤ x := by
      have h1 : 2 * (R : ℝ) ≤ 4 * x ^ ((1 : ℝ) / 10 - 4 * δ) := by linarith only [hR_le]
      refine h1.trans ?_
      calc 4 * x ^ ((1 : ℝ) / 10 - 4 * δ) ≤ x ^ (δ / 100) * x ^ ((1 : ℝ) / 10 - 4 * δ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hxδ_big]) (by positivity)
        _ = x ^ ((1 : ℝ) / 10 - 399 / 100 * δ) := by rw [← Real.rpow_add hxpos]; exact congrArg (x ^ ·) (by ring)
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x
    linarith only [Real.log_le_log (by positivity : 0 < 2 * (R : ℝ)) h2R_le, hlogx]
  have hT_dec30 : T_trunc⁻¹ ^ (K_dec - 1) ≤ x ^ (-30 : ℝ) := by
    have hge : (3000 / δ : ℝ) ≤ ((K_dec - 1 : ℕ) : ℝ) := by
      have h1 : ⌈3000 / δ⌉₊ ≤ K_dec - 1 := by dsimp only [K_dec]; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    dsimp only [T_trunc]
    rw [← Real.rpow_neg hxpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    have h1 : -(δ / 100) * ((K_dec - 1 : ℕ) : ℝ) ≤ -(δ / 100) * (3000 / δ) := by
      nlinarith only [hge, hδ0]
    have h2 : -(δ / 100) * (3000 / δ) = -30 := by field_simp [hδ0.ne']; ring
    linarith only [h1, h2]
  have hT_dec : T_trunc⁻¹ ^ (K_dec - 1) ≤ x ^ (-10 : ℝ) :=
    hT_dec30.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hDV_le : D_V ≤ (C_V + 1) * x ^ (3 / 1000 * δ) := by
    dsimp only [D_V]
    rw [← Real.rpow_mul hxpos.le, show (3 : ℝ) * (δ / 1000) = 3 / 1000 * δ by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC_V]) (by positivity)
  have hCT2_ge1 : (1 : ℝ) ≤ (C_T2 + 1) ^ 4 := one_le_pow₀ (by linarith only [hC_T2])
  have hCV_ge1 : (1 : ℝ) ≤ (C_V + 1) ^ 4 := one_le_pow₀ (by linarith only [hC_V])
  -- Helper: crush any polylog factor `(Real.log x)^e` times `(C_T2+1)^p * (C_V+1)^q` (`p, q ≤ 4`, `e ≤ 200 A + 1000`) by `x^{δ/100}`!
  have hcrush_x : ∀ (c1 : ℝ), 0 ≤ c1 → c1 ≤ 10 ^ 25 → ∀ (e1 : ℝ), e1 ≤ 200 * A + 1000 →
      c1 * (C_T2 + 1) ^ 4 * (C_V + 1) ^ 4 * (Real.log x) ^ e1 ≤ x ^ (δ / 100) := fun c1 hc1 hc1le e1 he1 =>
    hpoly_use (c1 * (C_T2 + 1) ^ 4 * (C_V + 1) ^ 4) e1 (by positivity)
      (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1le (by positivity)) (by positivity)) (le_max_left _ _)) he1
  have hCT2_le_pow : C_T2 ≤ (C_T2 + 1) ^ 4 := (by linarith : C_T2 ≤ C_T2 + 1).trans (le_self_pow₀ (by linarith only [hC_T2]) (by norm_num))
  have hCV2_le_pow : (C_V + 1) ^ 2 ≤ (C_V + 1) ^ 4 := pow_le_pow_right₀ (by linarith only [hC_V]) (by norm_num)
  -- Bound each of the 10 summands of `C_T2 * D * M * (...)` by `U / 16`!
  obtain ⟨hB1, hB2, hB3, hB4⟩ := type2_box_B1_B4 hδ0 hδ hA hC_T2 hCg hxpos hx1 hlog1
    hDpos hMpos hNpos hz0_ge2 hD_rpow_hi hDRhi hMlo hNlo hMN hxδ_big rfl hU_eq hCT2_le_pow hCV_ge1 hcrush_x hz0_use
  obtain ⟨hB5, hB6, hB7, hB89⟩ := type2_box_B5_B89 hδ0 hδ hA hC_T2 hCg hxe hxpos hx1 hlogx_big hlogx hlog1
    hDpos hRpos hMpos hNpos hN1 hz0_ge2 hF0_ge1 (Nat.floor_le (by positivity))
    (Nat.lt_floor_add_one ((Real.log x) ^ (8 * A + 60))) hD_rpow_hi hR_le hNlo hNhi hMN hxδ_big
    (by positivity) hJR_le hTpos.le hT_dec rfl rfl hU_eq hCT2_ge1 hCV_ge1 hCT2_le_pow hcrush_x hz0_use

  set pref : ℝ := M ^ 2 * N / ((D : ℝ) * (R : ℝ))
  set S3_core : ℝ :=
    (N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (2 * N / (D : ℝ) + 1) *
      (N ^ 2 *
        (D_q ^ 10 * D_V ^ 2 / Real.sqrt (D : ℝ) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
          (H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ)) ^ 2 +
         D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ)) + 1) * (L_0 / (D : ℝ) + 1) *
          L_0 * H_0 ^ 2 * (L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ)) ^ 2) +
       (D : ℝ) ^ 2 * (R : ℝ) ^ 5 * H_0 ^ 4 * L_0 ^ 2 *
         (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) * T_trunc⁻¹ ^ (K_dec - 1))
  -- Show `(C_T2 * D * M * J_R)^2 * pref * (N^2 H_0^2 + H_0 N^3 / D + D R^2 N^2 H_0^2 T^{-(K-1)} + √S3_core) ≤ (U / 4)^2`!
  have hS23 : C_T2 * (D : ℝ) * M * (J_R * Real.sqrt (pref * (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
      (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) + Real.sqrt S3_core))) ≤ U / 4 := by
    have hsq_goal : (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
        (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) + Real.sqrt S3_core)) ≤ (U / 4) ^ 2 := by
      obtain ⟨h10a, h10b, h10c⟩ := type2_box_S2_10abc hδ0 hδ hA hC_T2 hxpos hx1 hlog1
        hDpos hRpos hMpos hNpos hTpos hDRhi hR_le hNhi hMN hxδ_big (by positivity) hJR_le rfl hT_dec rfl rfl hU_eq hCV_ge1 hcrush_x
      have h10d := type2_box_S3_10d hδ0 hδ hA hC_T2 hC_V hxpos hx1 hlog1 hD hR hDpos hRpos hMpos hNpos hN1 hDq1
        hDlo hD_rpow_hi hDRhi hR_le hNlo hNhi hMN hDR_M hxδ_big (by positivity) hJR_le hlog2R_le rfl hT_dec30 rfl
        (by positivity) hDV_le rfl rfl rfl rfl hU_eq hU_pos hCV2_le_pow hcrush_x
      have hdist : (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
          (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) + Real.sqrt S3_core)) =
          (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * (N ^ 2 * H_0 ^ 2)) +
          (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * (H_0 * N ^ 3 / (D : ℝ))) +
          (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1))) +
          (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * Real.sqrt S3_core) := by ring
      linarith only [hdist, h10a, h10b, h10c, h10d]
    have hnn : 0 ≤ C_T2 * (D : ℝ) * M * (J_R * Real.sqrt (pref * (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
        (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) + Real.sqrt S3_core))) := by positivity
    have hrew : (C_T2 * (D : ℝ) * M * (J_R * Real.sqrt (pref * (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
        (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) + Real.sqrt S3_core)))) ^ 2 =
        (C_T2 * (D : ℝ) * M * J_R) ^ 2 * (pref * (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
        (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) + Real.sqrt S3_core)) := by
      have hmul : C_T2 * (D : ℝ) * M * (J_R * Real.sqrt (pref * (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
          (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) + Real.sqrt S3_core))) =
          (C_T2 * (D : ℝ) * M * J_R) * Real.sqrt (pref * (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
          (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) + Real.sqrt S3_core)) := by ring
      rw [hmul, mul_pow, Real.sq_sqrt (by dsimp only [pref, S3_core]; positivity)]
    rw [← hrew] at hsq_goal
    exact le_of_sq_le_sq_nonneg hnn (by positivity) hsq_goal
  -- Combine `hB1..hB89` + `hS23` to get `‖...‖ ^ 2 ≤ U = (x / (log x)^{A + 15}) ^ 2`, then take square root!
  have htot_sq : ‖∑ d ∈ D_set, ∑ r ∈ R_set d,
      c d r * bilApDiscType2 M_set N_set (fun _ => 1) (fun _ => 1) (d * r) (a d r)‖ ^ 2 ≤ U := by
    have hmain := hT2 (α := fun _ => 1) (β := fun _ => 1) (E_grh := E_grh)
      hD hR hz0_ge2 hF0_ge1 hM1 hN1 hT1 hDq1 hDV1 (by positivity) hDR_M hN_lt_DR
      hDsub hRsub hτD hτR hac
      (fun m hm => ⟨(hMset m hm).1, (hMset m hm).2, by simp⟩)
      (fun n hn => ⟨(hNset n hn).1, (hNset n hn).2, by simp⟩)
      hNrough
      (fun f hf ψ hprim => by
        have h1 := hgrh f hf ψ hprim
        have hf2 : (2 : ℝ) ≤ (f : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hf).1
        have hlog_mono : (C_g * (f : ℝ) * (Real.log (2 * (f : ℝ) * (2 * N))) ^ 2 + 1) * (2 * N / Real.sqrt (z₀ : ℝ)) ≤ E_grh := by
          dsimp only [E_grh]
          have hf_le : (f : ℝ) ≤ (F₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hf).2
          have hlog_le : Real.log (2 * (f : ℝ) * (2 * N)) ≤ Real.log (2 * (F₀ : ℝ) * (2 * N)) :=
            Real.log_le_log (by positivity) (by nlinarith only [hf_le, hN1])
          have hlog_nn : 0 ≤ Real.log (2 * (f : ℝ) * (2 * N)) :=
            Real.log_nonneg (by nlinarith only [hf2, hN1])
          have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hf_le hCg.le) hsq (sq_nonneg _) (by positivity)
          linarith only [hmul]
        simpa using h1.trans hlog_mono)
      hτ_V
    refine hmain.trans ?_
    have hdist : C_T2 * (D : ℝ) * M *
          (N ^ 2 * D_q ^ 7 / (D : ℝ) + (R : ℝ) * N ^ 2 * D_q ^ 3 +
           M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (z₀ : ℝ)) + M * N * D_q ^ 2 / (z₀ : ℝ) +
           M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (z₀ : ℝ) ^ 2) +
           M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ)) + M * D_q ^ 6 * N * J_R +
           (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
           J_R * (M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
             Real.sqrt (pref * (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
               (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) + Real.sqrt S3_core)))) =
        C_T2 * (D : ℝ) * M * (N ^ 2 * D_q ^ 7 / (D : ℝ)) +
        C_T2 * (D : ℝ) * M * ((R : ℝ) * N ^ 2 * D_q ^ 3) +
        C_T2 * (D : ℝ) * M * (M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (z₀ : ℝ))) +
        C_T2 * (D : ℝ) * M * (M * N * D_q ^ 2 / (z₀ : ℝ)) +
        C_T2 * (D : ℝ) * M * (M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (z₀ : ℝ) ^ 2)) +
        C_T2 * (D : ℝ) * M * (M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ))) +
        C_T2 * (D : ℝ) * M * (M * D_q ^ 6 * N * J_R) +
        (C_T2 * (D : ℝ) * M * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) +
          C_T2 * (D : ℝ) * M * (J_R * (M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)))) +
        C_T2 * (D : ℝ) * M * (J_R * Real.sqrt (pref * (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
          (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) + Real.sqrt S3_core))) := by ring
    dsimp only [H_0, L_0, J_R, pref, S3_core] at hdist hB1 hB2 hB3 hB4 hB5 hB6 hB7 hB89 hS23 ⊢
    linarith only [hdist, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB89, hS23, hU_pos]
  exact le_of_sq_le_sq_nonneg (norm_nonneg _) (by positivity) htot_sq

end
end MaynardPascadi.Part1MinorantAp
