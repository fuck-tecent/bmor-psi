import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispS2Prep

/-!
Layer 2C (Part 4C — `BfiDispS2`):
Complete pure elementary Weil-bound proof of `stage1S2Bfi_sub_M3_bound`
(`‖stage1S2Bfi - stage1M3Bfi‖ ≤ (1 / 16) * (M₁ K₁² / D₁) * X^(-ε/40)`) for 2-fold BFI `4/7 - ε`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical

noncomputable section

set_option maxHeartbeats 1600000 in
theorem stage1S2Bfi_sub_M3_bound {a : ℤ} {ε : ℝ} (ha : a ≠ 0) (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ X₀ : ℝ, Real.exp 2000 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
        ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
          (K₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₂ * K₂ ≤ X →
          1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
          1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
          (R₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) →
          ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
          ∀ (β : ℕ → ℂ) (γr : ℕ → ℝ),
            (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ 1) →
            (∀ r, |γr r| ≤ 1) →
            let Dset := (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)
            let Rset := (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs)
            ‖stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β‖ ≤
              (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40)) := by
  let η : ℝ := ε / 2000
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨Cdiv, hCdiv_pos, hDiv⟩ := exists_divisors_card_le_rpow (η := η) hη
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := schwartz_fourier_decay dispPhiS 2
  obtain ⟨C_sep, hCsep_pos, hCsep⟩ := exists_mellinSepS_fourier_bound_bfi
  let N_dec : ℕ := ⌈400 / ε⌉₊ + 2
  have hN_dec2 : 2 ≤ N_dec := by dsimp only [N_dec]; omega
  obtain ⟨C_dec, hCdec_pos, hDec⟩ := schwartz_fourier_decay dispPhiS N_dec
  obtain ⟨C_tr, hCtr_pos, hTrunc⟩ := fourier_tsum_trunc_bound dispPhiS hN_dec2
  -- Master constant absorbing all O(1) factors (independent of X):
  let C_A : ℝ := 8 * Cdiv * (4 : ℝ) ^ η
  let C_tail : ℝ := 128 * (C_dec + C_tr) * C_A
  let C_d1 : ℝ := 16 * Real.pi * C_sep * C_A *
      Real.sqrt (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 16) * 16
  let C_d2 : ℝ := 16 * Real.pi * C_sep * C_A *
      Real.sqrt (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 64) * 256
  let C_off : ℝ := 16 * Real.pi * C_sep * C_A *
      Real.sqrt (128 * C₂ * Cdiv ^ 2 * (8 : ℝ) ^ (2 * η) * 64) * 32
  let C_tot : ℝ := 16 * (2 * (C_tail + C_d1 + C_d2 + C_off) + 1)
  have hCtot_pos : 0 < C_tot := by positivity
  obtain ⟨X_log, hXlog⟩ := Filter.eventually_atTop.mp
    (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < ε / 500 by positivity) |>.bound
      (show (0 : ℝ) < 1 / (8 * C_tot) by positivity))
  let X₀ : ℝ := max (Real.exp 2000) (max X_log ((8 * C_tot) ^ (⌈500 / ε⌉₊ + 1)))
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro X hX M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
    hM₁ hM hM₂ hK₁ hK hK₂ hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_hi
    β γr hβ1 hγr Dset Rset
  have hX_exp : Real.exp 2000 ≤ (X : ℝ) := (le_max_left _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hX_log : X_log ≤ (X : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX_C : (8 * C_tot) ^ (⌈500 / ε⌉₊ + 1) ≤ (X : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by positivity
  have hRsub : Rset ⊆ Finset.Icc R₁ R₂ := Finset.filter_subset _ _
  have hD_le_K : D₂ ≤ K₁ := by
    exact_mod_cast hD_hi.trans (div_le_self hK₁_pos.le (Real.one_le_rpow hX1 (by positivity)))
  have hR₂_le_2X : (R₂ : ℝ) ≤ 2 * (X : ℝ) := by
    have h1 : ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) :=
      hDR_hi.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num))
    have hD2_1 : (1 : ℝ) ≤ (D₂ : ℝ) := by exact_mod_cast (hD₁.trans hD)
    push_cast at h1; nlinarith only [h1, hD2_1, Nat.cast_nonneg (α := ℝ) R₂]
  have hDR2_le_8X2 : ((D₂ * R₂ ^ 2 : ℕ) : ℝ) ≤ 8 * (X : ℝ) ^ (2 : ℕ) := by
    have h1 : ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) :=
      hDR_hi.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num))
    calc ((D₂ * R₂ ^ 2 : ℕ) : ℝ) = ((D₂ * R₂ : ℕ) : ℝ) * (R₂ : ℝ) := by push_cast; ring
      _ ≤ (2 * (X : ℝ)) * (2 * (X : ℝ)) := mul_le_mul h1 hR₂_le_2X (Nat.cast_nonneg _) (by positivity)
      _ ≤ 8 * (X : ℝ) ^ (2 : ℕ) := by nlinarith only [sq_nonneg (X : ℝ)]
  -- Key ratios `D₁ / M₁ ≤ 256 X^(-3ε/40)` and `D₁^(5/4) R₁^(3/2) / (M₁ K₁^(1/2)) ≤ 16 X^(-1/56 - ε)`!
  have hK1_hi : (K₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) := (by exact_mod_cast hK : (K₁ : ℝ) ≤ (K₂ : ℝ)).trans hK_hi
  have hM1_lo : (X : ℝ) ^ (1 - ε / 40) / (K₁ : ℝ) ≤ (M₁ : ℝ) := by
    rw [div_le_iff₀ hK₁_pos]; exact_mod_cast hMK_lo
  have hDM_ratio : (D₁ : ℝ) / (M₁ : ℝ) ≤ 256 * (X : ℝ) ^ (-(3 * ε / 40)) := by
    have hD1_hi : (D₁ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) := (by exact_mod_cast hD : (D₁ : ℝ) ≤ (D₂ : ℝ)).trans hD_hi
    calc (D₁ : ℝ) / (M₁ : ℝ)
        ≤ ((K₁ : ℝ) / (X : ℝ) ^ (ε / 10)) / ((X : ℝ) ^ (1 - ε / 40) / (K₁ : ℝ)) :=
          div_le_div₀ (by positivity) hD1_hi (by positivity) hM1_lo
      _ = (K₁ : ℝ) ^ 2 / ((X : ℝ) ^ (ε / 10) * (X : ℝ) ^ (1 - ε / 40)) := by
          field_simp [hK₁_pos.ne', (Real.rpow_pos_of_pos hXpos _).ne']
      _ ≤ (16 * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 / ((X : ℝ) ^ (1 + 3 * ε / 40)) := by
          rw [← Real.rpow_add hXpos, show ε / 10 + (1 - ε / 40) = 1 + 3 * ε / 40 by ring]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hK₁_pos.le hK1_hi 2) (by positivity)
      _ = 256 * (X : ℝ) / ((X : ℝ) ^ (1 + 3 * ε / 40)) := by
          rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hXpos.le]; norm_num
      _ = 256 * (X : ℝ) ^ (-(3 * ε / 40)) := by
          rw [mul_div_assoc, show -(3 * ε / 40) = 1 - (1 + 3 * ε / 40) by ring, Real.rpow_sub hXpos, Real.rpow_one]
  have hOff_ratio : ((D₁ : ℝ) * (R₁ : ℝ)) ^ ((5 : ℝ) / 4) * (R₁ : ℝ) ^ ((1 : ℝ) / 4) /
      ((M₁ : ℝ) * (K₁ : ℝ) ^ ((1 : ℝ) / 2)) ≤ 32 * (X : ℝ) ^ (-(1 : ℝ) / 56) := by
    have hDR1 : (D₁ : ℝ) * (R₁ : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) := by
      have h1 : D₁ * R₁ ≤ D₂ * R₂ := Nat.mul_le_mul hD hR
      exact (by exact_mod_cast h1 : (D₁ : ℝ) * (R₁ : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ)).trans hDR_hi
    have hR1_hi : (R₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) :=
      (by exact_mod_cast hR : (R₁ : ℝ) ≤ (R₂ : ℝ)).trans hR_hi
    have h2_54 : (2 : ℝ) ^ ((5 : ℝ) / 4) ≤ 4 := by
      calc (2 : ℝ) ^ ((5 : ℝ) / 4) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have h16_14 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hDR_pow : ((D₁ : ℝ) * (R₁ : ℝ)) ^ ((5 : ℝ) / 4) ≤ 4 * (X : ℝ) ^ ((5 : ℝ) / 7 - (5 : ℝ) / 4 * ε) := by
      calc ((D₁ : ℝ) * (R₁ : ℝ)) ^ ((5 : ℝ) / 4) ≤ (2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε)) ^ ((5 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) hDR1 (by norm_num)
        _ = (2 : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ (((4 : ℝ) / 7 - ε) * ((5 : ℝ) / 4)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hXpos.le]
        _ ≤ 4 * (X : ℝ) ^ ((5 : ℝ) / 7 - (5 : ℝ) / 4 * ε) := by
            rw [show ((4 : ℝ) / 7 - ε) * ((5 : ℝ) / 4) = (5 : ℝ) / 7 - (5 : ℝ) / 4 * ε by ring]
            exact mul_le_mul_of_nonneg_right h2_54 (by positivity)
    have hRK_pow : (R₁ : ℝ) ^ ((1 : ℝ) / 4) * (K₁ : ℝ) ^ ((1 : ℝ) / 2) ≤
        4 * (X : ℝ) ^ ((1 : ℝ) / 7 - (9 : ℝ) / 40 * ε + (1 : ℝ) / 8) := by
      have h1 : (R₁ : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 7 - (9 : ℝ) / 40 * ε) / (K₁ : ℝ) ^ ((1 : ℝ) / 4) := by
        calc (R₁ : ℝ) ^ ((1 : ℝ) / 4) ≤ (16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ)) ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow (by positivity) hR1_hi (by norm_num)
          _ = (16 : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ (((4 : ℝ) / 7 - ε + ε / 10) * ((1 : ℝ) / 4)) / (K₁ : ℝ) ^ ((1 : ℝ) / 4) := by
              rw [Real.div_rpow (by positivity) hK₁_pos.le, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hXpos.le]
          _ = 2 * (X : ℝ) ^ ((1 : ℝ) / 7 - (9 : ℝ) / 40 * ε) / (K₁ : ℝ) ^ ((1 : ℝ) / 4) := by
              rw [h16_14]; congr 2; ring
      have hK_14 : (K₁ : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 8) := by
        calc (K₁ : ℝ) ^ ((1 : ℝ) / 4) ≤ (16 * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow (by positivity) hK1_hi (by norm_num)
          _ = (16 : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ (((1 : ℝ) / 2) * ((1 : ℝ) / 4)) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hXpos.le]
          _ = 2 * (X : ℝ) ^ ((1 : ℝ) / 8) := by rw [h16_14]; norm_num
      have hK_split : (K₁ : ℝ) ^ ((1 : ℝ) / 2) / (K₁ : ℝ) ^ ((1 : ℝ) / 4) = (K₁ : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_sub hK₁_pos]; norm_num
      calc (R₁ : ℝ) ^ ((1 : ℝ) / 4) * (K₁ : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 7 - (9 : ℝ) / 40 * ε) / (K₁ : ℝ) ^ ((1 : ℝ) / 4)) * (K₁ : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * (X : ℝ) ^ ((1 : ℝ) / 7 - (9 : ℝ) / 40 * ε) * ((K₁ : ℝ) ^ ((1 : ℝ) / 2) / (K₁ : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = 2 * (X : ℝ) ^ ((1 : ℝ) / 7 - (9 : ℝ) / 40 * ε) * (K₁ : ℝ) ^ ((1 : ℝ) / 4) := by rw [hK_split]
        _ ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 7 - (9 : ℝ) / 40 * ε) * (2 * (X : ℝ) ^ ((1 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left hK_14 (by positivity)
        _ = 4 * (X : ℝ) ^ ((1 : ℝ) / 7 - (9 : ℝ) / 40 * ε + (1 : ℝ) / 8) := by
            rw [mul_assoc, mul_left_comm _ 2, ← mul_assoc 2 2, ← Real.rpow_add hXpos]; norm_num
    have hMK_eq : (M₁ : ℝ) * (K₁ : ℝ) ^ ((1 : ℝ) / 2) = ((M₁ : ℝ) * (K₁ : ℝ)) / (K₁ : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (K₁ : ℝ) ^ ((1 : ℝ) / 2) * (K₁ : ℝ) ^ ((1 : ℝ) / 2) = (K₁ : ℝ) := by
        rw [← Real.rpow_add hK₁_pos]; norm_num
      field_simp [(Real.rpow_pos_of_pos hK₁_pos _).ne']; nlinarith only [hsq]
    rw [hMK_eq, div_div_eq_mul_div]
    calc ((D₁ : ℝ) * (R₁ : ℝ)) ^ ((5 : ℝ) / 4) * (R₁ : ℝ) ^ ((1 : ℝ) / 4) * (K₁ : ℝ) ^ ((1 : ℝ) / 2) /
            ((M₁ : ℝ) * (K₁ : ℝ))
        ≤ (4 * (X : ℝ) ^ ((5 : ℝ) / 7 - (5 : ℝ) / 4 * ε)) *
            (4 * (X : ℝ) ^ ((1 : ℝ) / 7 - (9 : ℝ) / 40 * ε + (1 : ℝ) / 8)) / (X : ℝ) ^ (1 - ε / 40) := by
          rw [mul_assoc (((D₁ : ℝ) * (R₁ : ℝ)) ^ ((5 : ℝ) / 4))]
          exact div_le_div₀ (by positivity) (mul_le_mul hDR_pow hRK_pow (by positivity) (by positivity))
            (Real.rpow_pos_of_pos hXpos _) (by exact_mod_cast hMK_lo)
      _ = 16 * (X : ℝ) ^ (((5 : ℝ) / 7 - (5 : ℝ) / 4 * ε) + ((1 : ℝ) / 7 - (9 : ℝ) / 40 * ε + (1 : ℝ) / 8) - (1 - ε / 40)) := by
          rw [show (4 * (X : ℝ) ^ ((5 : ℝ) / 7 - (5 : ℝ) / 4 * ε)) *
              (4 * (X : ℝ) ^ ((1 : ℝ) / 7 - (9 : ℝ) / 40 * ε + (1 : ℝ) / 8)) =
              16 * ((X : ℝ) ^ ((5 : ℝ) / 7 - (5 : ℝ) / 4 * ε) *
                (X : ℝ) ^ ((1 : ℝ) / 7 - (9 : ℝ) / 40 * ε + (1 : ℝ) / 8)) by ring,
            ← Real.rpow_add hXpos, mul_div_assoc, ← Real.rpow_sub hXpos]
      _ ≤ 32 * (X : ℝ) ^ (-(1 : ℝ) / 56) := by
          have hexp : ((5 : ℝ) / 7 - (5 : ℝ) / 4 * ε) + ((1 : ℝ) / 7 - (9 : ℝ) / 40 * ε + (1 : ℝ) / 8) - (1 - ε / 40) ≤ -(1 : ℝ) / 56 := by
            linarith only [hε]
          have h1 := Real.rpow_le_rpow_of_exponent_le hX1 hexp
          have hnn : 0 ≤ (X : ℝ) ^ (-(1 : ℝ) / 56) := by positivity
          linarith only [h1, hnn, mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 16)]
  -- Bound `s2CoeffA` for every `d ∈ Dset, e ∈ (Icc 1 R₂).filter (Coprime · d), k₁ ∈ Icc K₁ K₂`:
  have hs2A_bd : ∀ d ∈ Dset, ∀ e ∈ (Finset.Icc 1 R₂).filter (fun e => e.Coprime d), ∀ k₁ ∈ Finset.Icc K₁ K₂,
      ‖β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁‖ ≤ C_A * (X : ℝ) ^ η * (K₁ : ℝ) / ((D₁ : ℝ) * (e : ℝ)) := by
    intro d hd e he k₁ hk₁
    have hd_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := hD₁.trans hd_icc.1
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
    have hcard_r2 : ((Rset.filter (fun r => e ∣ r)).card : ℝ) ≤ 2 * (R₁ : ℝ) / (e : ℝ) := by
      have hsub : Rset.filter (fun r => e ∣ r) ⊆ (Finset.Icc 1 (R₂ / e)).image (fun s => e * s) := by
        intro r hr; obtain ⟨hrR, ⟨s, rfl⟩⟩ := Finset.mem_filter.mp hr
        have hrI := Finset.mem_Icc.mp (hRsub hrR)
        refine Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Nat.pos_of_ne_zero fun hs0 => by rw [hs0, mul_zero] at hrI; omega
        · exact (Nat.le_div_iff_mul_le (by omega : 0 < e)).mpr (by rw [mul_comm]; exact hrI.2)
      have hc : (Rset.filter (fun r => e ∣ r)).card ≤ R₂ / e :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
      exact (by exact_mod_cast hc : _ ≤ ((R₂ / e : ℕ) : ℝ)).trans
        ((Nat.cast_div_le : _ ≤ (R₂ : ℝ) / (e : ℝ)).trans (div_le_div_of_nonneg_right (by exact_mod_cast hR₂) (by positivity)))
    have hcard_k2 : (((Finset.Icc K₁ K₂).filter (fun k => k₁ % d = k % d)).card : ℝ) ≤ 4 * (K₁ : ℝ) / (D₁ : ℝ) := by
      have hsub : (Finset.Icc K₁ K₂).filter (fun k => k₁ % d = k % d) ⊆
          (Finset.Icc 1 (2 * K₁)).filter (fun k : ℕ => (d : ℤ) ∣ (((k * 1 : ℕ) : ℤ) - (k₁ : ℤ))) := by
        intro k hk; obtain ⟨hkI, hkm⟩ := Finset.mem_filter.mp hk
        have hkI' := Finset.mem_Icc.mp hkI
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [mul_one, dvd_sub_iff_modEqZ, Int.natCast_modEq_iff]; exact hkm.symm
      have hc := (Finset.card_le_card hsub).trans
        (card_Icc_mul_dvd_sub_le (a := (k₁ : ℤ)) (k := 1) (R := 2 * K₁) hd1 (Nat.coprime_one_left d))
      have hd_le_K : d ≤ K₁ := hd_icc.2.trans hD_le_K
      have hdiv : ((2 * K₁ / d : ℕ) : ℝ) ≤ 2 * (K₁ : ℝ) / (d : ℝ) := by
        have := Nat.cast_div_le (α := ℝ) (m := 2 * K₁) (n := d); push_cast at this; exact this
      have h1d : (1 : ℝ) ≤ (K₁ : ℝ) / (d : ℝ) := (one_le_div (by positivity)).mpr (by exact_mod_cast hd_le_K)
      have hcast : (((Finset.Icc K₁ K₂).filter (fun k => k₁ % d = k % d)).card : ℝ) ≤ ((2 * K₁ / d : ℕ) : ℝ) + 1 := by
        exact_mod_cast hc
      have hnn : (0 : ℝ) ≤ (K₁ : ℝ) / (d : ℝ) := by positivity
      have h4d : (((Finset.Icc K₁ K₂).filter (fun k => k₁ % d = k % d)).card : ℝ) ≤ 4 * (K₁ : ℝ) / (d : ℝ) := by
        linarith only [hcast, hdiv, h1d, hnn,
          show 2 * (K₁ : ℝ) / (d : ℝ) + (K₁ : ℝ) / (d : ℝ) = 3 * ((K₁ : ℝ) / (d : ℝ)) by ring,
          show 4 * (K₁ : ℝ) / (d : ℝ) = 4 * ((K₁ : ℝ) / (d : ℝ)) by ring]
      exact h4d.trans (div_le_div_of_nonneg_left (by positivity) hD₁_pos (by exact_mod_cast hd_icc.1))
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hβ1 k₁ hk₁)).trans ?_
    unfold s2CoeffA
    calc ‖∑ r₂ ∈ Rset.filter (fun r => e ∣ r), _‖
        ≤ ∑ r₂ ∈ Rset.filter (fun r => e ∣ r), ((Cdiv * (4 * (X : ℝ)) ^ η / (R₁ : ℝ)) * (4 * (K₁ : ℝ) / (D₁ : ℝ))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
          have hr₂_I := Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₂).1)
          have hr₂_pos : 1 ≤ r₂ := hR₁.trans hr₂_I.1
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_natCast, Complex.norm_natCast]
          have hφ : (Nat.totient d : ℝ) / (Nat.totient (d * r₂) : ℝ) ≤ Cdiv * (4 * (X : ℝ)) ^ η / (R₁ : ℝ) := by
            have hτ : (r₂.divisors.card : ℝ) ≤ Cdiv * (4 * (X : ℝ)) ^ η :=
              (hDiv r₂ hr₂_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
                ((by exact_mod_cast hr₂_I.2 : (r₂ : ℝ) ≤ (R₂ : ℝ)).trans (by linarith only [hR₂_le_2X, hXpos])) hη.le) hCdiv_pos.le)
            exact (totient_ratio_le_divisors_div_bfi hd1 hr₂_pos).trans
              (div_le_div₀ (by positivity) hτ hR₁_pos (by exact_mod_cast hr₂_I.1))
          have hk2_sum : ‖∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => k.Coprime (d * r₂) ∧ k₁ % d = k % d),
              starRingEnd ℂ (β k₂)‖ ≤ 4 * (K₁ : ℝ) / (D₁ : ℝ) := by
            have hsub : (Finset.Icc K₁ K₂).filter (fun k => k.Coprime (d * r₂) ∧ k₁ % d = k % d) ⊆
                (Finset.Icc K₁ K₂).filter (fun k => k₁ % d = k % d) := fun k hk =>
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.2⟩
            calc _ ≤ ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => k.Coprime (d * r₂) ∧ k₁ % d = k % d), (1 : ℝ) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => by
                    rw [RCLike.norm_conj]; exact hβ1 k₂ (Finset.mem_filter.mp hk₂).1)
              _ = (((Finset.Icc K₁ K₂).filter (fun k => k.Coprime (d * r₂) ∧ k₁ % d = k % d)).card : ℝ) := by simp
              _ ≤ 4 * (K₁ : ℝ) / (D₁ : ℝ) := (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans hcard_k2
          exact mul_le_mul ((mul_le_of_le_one_left (by positivity) (hγr r₂)).trans hφ) hk2_sum (norm_nonneg _) (by positivity)
      _ = ((Rset.filter (fun r => e ∣ r)).card : ℝ) * ((Cdiv * (4 * (X : ℝ)) ^ η / (R₁ : ℝ)) * (4 * (K₁ : ℝ) / (D₁ : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (R₁ : ℝ) / (e : ℝ)) * ((Cdiv * (4 * (X : ℝ)) ^ η / (R₁ : ℝ)) * (4 * (K₁ : ℝ) / (D₁ : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_r2 (by positivity)
      _ = C_A * (X : ℝ) ^ η * (K₁ : ℝ) / ((D₁ : ℝ) * (e : ℝ)) := by
          dsimp only [C_A]; rw [Real.mul_rpow (by norm_num) hXpos.le]
          field_simp [hR₁_pos.ne', hD₁_pos.ne', (show (e : ℝ) ≠ 0 by positivity)]; ring
  have hlog2X_ge1 : (1 : ℝ) ≤ 1 + Real.log (2 * (X : ℝ)) := by
    have := Real.log_nonneg (by linarith only [hX1] : (1 : ℝ) ≤ 2 * (X : ℝ)); linarith only [this]
  have hlog2X_pos : (0 : ℝ) < 1 + Real.log (2 * (X : ℝ)) := by linarith only [hlog2X_ge1]
  -- Bound each fixed `(d, e)` term!
  have hde_bd : ∀ d ∈ Dset, ∀ e ∈ (Finset.Icc 1 R₂).filter (fun e => e.Coprime d),
      ‖∑ k₁ ∈ Finset.Icc K₁ K₂, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
        ∑ r₁ ∈ Rset.filter (fun r => r.Coprime e),
          ((γr r₁ : ℂ) * ((((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) : ℝ) : ℂ)) *
            ∑' h : ℤ, if h ≠ 0 then
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
              s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)
            else 0‖ ≤
      (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
        (C_tail + C_d1 + C_d2 + C_off) * (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (-(3 * ε / 100)) := by
    intro d hd e he
    have hd_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := hD₁.trans hd_icc.1
    have he_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
    have he1 : 1 ≤ e := he_icc.1
    have he_d : e.Coprime d := (Finset.mem_filter.mp he).2
    have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
    let B_A : ℝ := C_A * (X : ℝ) ^ η * (K₁ : ℝ) / ((D₁ : ℝ) * (e : ℝ))
    let H_real : ℝ := ((D₂ * R₂ * e : ℕ) : ℝ) / (M₁ : ℝ)
    have hHreal_pos : 0 < H_real := by
      dsimp only [H_real]
      exact div_pos (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (hD₁.trans hD) (hR₁.trans hR)) he1) hM₁_pos
    have hXeps100_pos : 0 < (X : ℝ) ^ (ε / 100) := Real.rpow_pos_of_pos hXpos _
    have hR_card : ((Rset.filter (fun r => r.Coprime e)).card : ℝ) ≤ 2 * (R₁ : ℝ) := by
      have : (Rset.filter (fun r => r.Coprime e)).card ≤ 2 * R₁ :=
        (Finset.card_le_card ((Finset.filter_subset _ _).trans hRsub)).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast this
    have hK_card : ((Finset.Icc K₁ K₂).card : ℝ) ≤ 2 * (K₁ : ℝ) := by
      have : (Finset.Icc K₁ K₂).card ≤ 2 * K₁ := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    by_cases hH_small : H_real ≤ (X : ℝ) ^ (-(ε / 100))
    · -- Subcase 1: `d * r₁ * e ≤ D₂ * R₂ * e ≤ M₁ * X^(-ε/100)` ⇒ every `h ≠ 0` term decays like `X^(-4)`!
      have htsum_each : ∀ r₁ ∈ Rset.filter (fun r => r.Coprime e), ∀ k₁ ∈ Finset.Icc K₁ K₂,
          ‖∑' h : ℤ, if h ≠ 0 then
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
            s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0‖ ≤ 2 * C_dec * (X : ℝ) ^ (-4 : ℝ) := by
        intro r₁ hr₁ k₁ _
        have hr₁_I := Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁).1)
        have hdre_pos : (0 : ℝ) < ((d * r₁ * e : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (Nat.mul_pos hd1 (hR₁.trans hr₁_I.1)) he1
        have hM_div_ge : (X : ℝ) ^ (ε / 100) ≤ (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ) := by
          have h1 : ((d * r₁ * e : ℕ) : ℝ) ≤ ((D₂ * R₂ * e : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_right e (Nat.mul_le_mul hd_icc.2 hr₁_I.2)
          have h2 : ((D₂ * R₂ * e : ℕ) : ℝ) / (M₁ : ℝ) ≤ ((X : ℝ) ^ (ε / 100))⁻¹ := by
            rw [← Real.rpow_neg hXpos.le]; exact hH_small
          have h3 : ((d * r₁ * e : ℕ) : ℝ) / (M₁ : ℝ) ≤ ((X : ℝ) ^ (ε / 100))⁻¹ :=
            (div_le_div_of_nonneg_right h1 hM₁_pos.le).trans h2
          rw [← inv_div] at h3
          exact (inv_le_inv₀ (div_pos hM₁_pos hdre_pos) hXeps100_pos).mp h3
        obtain ⟨hs1, hle1⟩ := sum_int_one_div_one_add_mul_sq_le (A := (1 : ℝ)) zero_lt_one
        have hpt : ∀ h : ℤ,
            ‖if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
                s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0‖ ≤
            (C_dec * (X : ℝ) ^ (-4 : ℝ)) * (if h ≠ 0 then ((1 + |(h : ℝ)| * 1) ^ 2)⁻¹ else 0) := by
          intro h; by_cases hh : h = 0
          · subst hh; simp
          · rw [ite_eq_left hh, ite_eq_left hh, norm_mul]
            refine (mul_le_of_le_one_right (norm_nonneg _) (norm_s2InvPhaseBfi_le_one _ _ _)).trans ?_
            have hdec := hDec ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ))
            have habs_ge : |(h : ℝ)| * (X : ℝ) ^ (ε / 100) ≤ |(h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)| := by
              rw [abs_div, abs_mul, abs_of_pos hM₁_pos, abs_of_pos hdre_pos, mul_div_assoc]
              exact mul_le_mul_of_nonneg_left hM_div_ge (abs_nonneg _)
            have h1_le_X : (1 : ℝ) ≤ (X : ℝ) ^ (ε / 100) := Real.one_le_rpow hX1 (by positivity)
            have hN_split : N_dec = (N_dec - 2) + 2 := by omega
            have hpow_ge : (X : ℝ) ^ (4 : ℝ) * (1 + |(h : ℝ)| * 1) ^ 2 ≤
                (1 + |(h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)|) ^ N_dec := by
              rw [hN_split, pow_add]
              have hA : (X : ℝ) ^ (4 : ℝ) ≤ (1 + |(h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)|) ^ (N_dec - 2) := by
                have ha1 : (1 : ℝ) ≤ |(h : ℝ)| := by
                  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast Int.natAbs_pos.mpr hh
                have hbase : (X : ℝ) ^ (ε / 100) ≤ 1 + |(h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)| := by
                  calc (X : ℝ) ^ (ε / 100) = 1 * (X : ℝ) ^ (ε / 100) := (one_mul _).symm
                    _ ≤ |(h : ℝ)| * (X : ℝ) ^ (ε / 100) := mul_le_mul_of_nonneg_right ha1 hXeps100_pos.le
                    _ ≤ |(h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)| := habs_ge
                    _ ≤ 1 + _ := by linarith
                have hexp : (4 : ℝ) ≤ (ε / 100) * ((N_dec - 2 : ℕ) : ℝ) := by
                  have h1 : 400 / ε ≤ ((N_dec - 2 : ℕ) : ℝ) := by
                    dsimp only [N_dec]; simp only [Nat.add_sub_cancel]; exact Nat.le_ceil _
                  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ε / 100)
                  have h3 : (ε / 100) * (400 / ε) = 4 := by field_simp [hε.ne']; norm_num
                  linarith only [h2, h3]
                calc (X : ℝ) ^ (4 : ℝ) ≤ (X : ℝ) ^ ((ε / 100) * ((N_dec - 2 : ℕ) : ℝ)) :=
                      Real.rpow_le_rpow_of_exponent_le hX1 hexp
                  _ = ((X : ℝ) ^ (ε / 100)) ^ (N_dec - 2) := by rw [Real.rpow_mul hXpos.le, Real.rpow_natCast]
                  _ ≤ _ := pow_le_pow_left₀ hXeps100_pos.le hbase (N_dec - 2)
              have hB : (1 + |(h : ℝ)| * 1) ^ 2 ≤ (1 + |(h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)|) ^ 2 := by
                refine pow_le_pow_left₀ (by positivity) ?_ 2
                have h1 : |(h : ℝ)| * 1 ≤ |(h : ℝ)| * (X : ℝ) ^ (ε / 100) :=
                  mul_le_mul_of_nonneg_left h1_le_X (abs_nonneg _)
                linarith only [h1, habs_ge]
              exact mul_le_mul hA hB (by positivity) (by positivity)
            calc ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ))‖
                ≤ C_dec / (1 + |(h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)|) ^ N_dec := hdec
              _ ≤ C_dec / ((X : ℝ) ^ (4 : ℝ) * (1 + |(h : ℝ)| * 1) ^ 2) :=
                  div_le_div_of_nonneg_left hCdec_pos.le (by positivity) hpow_ge
              _ = (C_dec * (X : ℝ) ^ (-4 : ℝ)) * ((1 + |(h : ℝ)| * 1) ^ 2)⁻¹ := by
                  rw [Real.rpow_neg hXpos.le, div_eq_mul_inv, mul_inv]; ring
        have hsnorm : Summable (fun h : ℤ => ‖if h ≠ 0 then
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
            s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0‖) :=
          (hs1.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hpt
        calc _ ≤ ∑' h : ℤ, ‖if h ≠ 0 then _ else 0‖ := norm_tsum_le_tsum_norm hsnorm
          _ ≤ ∑' h : ℤ, (C_dec * (X : ℝ) ^ (-4 : ℝ)) * (if h ≠ 0 then ((1 + |(h : ℝ)| * 1) ^ 2)⁻¹ else 0) :=
              Summable.tsum_le_tsum hpt hsnorm (hs1.mul_left _)
          _ = (C_dec * (X : ℝ) ^ (-4 : ℝ)) * ∑' h : ℤ, if h ≠ 0 then ((1 + |(h : ℝ)| * 1) ^ 2)⁻¹ else 0 := tsum_mul_left
          _ ≤ (C_dec * (X : ℝ) ^ (-4 : ℝ)) * (2 / 1) := mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = 2 * C_dec * (X : ℝ) ^ (-4 : ℝ) := by ring
      calc ‖∑ k₁ ∈ Finset.Icc K₁ K₂, _‖
          ≤ ∑ k₁ ∈ Finset.Icc K₁ K₂, B_A * (∑ _r₁ ∈ Rset.filter (fun r => r.Coprime e),
              (((M₁ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ))) * (2 * C_dec * (X : ℝ) ^ (-4 : ℝ)))) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
            rw [norm_mul]
            refine mul_le_mul (hs2A_bd d hd e he k₁ hk₁) ?_ (norm_nonneg _) (by positivity)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
            have hr₁_ge : (R₁ : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁).1)).1
            have hdre_pos : (0 : ℝ) < ((d * r₁ * e : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_pos (Nat.mul_pos hd1 (hR₁.trans (Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁).1)).1)) he1
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (div_pos hM₁_pos hdre_pos)]
            have hdiv : (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ) ≤ (M₁ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ)) := by
              push_cast; exact div_le_div_of_nonneg_left hM₁_pos.le (by positivity)
                (mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hd_icc.1) hr₁_ge hR₁_pos.le (by positivity)) he_pos.le)
            exact mul_le_mul ((mul_le_of_le_one_left (div_pos hM₁_pos hdre_pos).le (hγr r₁)).trans hdiv)
              (htsum_each r₁ hr₁ k₁ hk₁) (norm_nonneg _) (by positivity)
        _ = ((Finset.Icc K₁ K₂).card : ℝ) * B_A * ((Rset.filter (fun r => r.Coprime e)).card : ℝ) *
              (((M₁ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ))) * (2 * C_dec * (X : ℝ) ^ (-4 : ℝ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (2 * (K₁ : ℝ)) * B_A * (2 * (R₁ : ℝ)) *
              (((M₁ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ))) * (2 * C_dec * (X : ℝ) ^ (-4 : ℝ))) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hK_card (by positivity)) hR_card (by positivity) (by positivity))
              le_rfl (by positivity) (by positivity)
        _ = (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
              ((8 * C_dec * C_A) * (1 / (e : ℝ)) * (X : ℝ) ^ (η - 4)) := by
            dsimp only [B_A]
            have hpow : (X : ℝ) ^ η * (X : ℝ) ^ (-4 : ℝ) = (X : ℝ) ^ (η - 4) := by rw [← Real.rpow_add hXpos]; ring_nf
            rw [← hpow]; field_simp [hD₁_pos.ne', hR₁_pos.ne', he_pos.ne']; ring
        _ ≤ (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
              (C_tail + C_d1 + C_d2 + C_off) * (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (-(3 * ε / 100)) := by
            have h1e : (1 : ℝ) / (e : ℝ) ≤ 1 := (div_le_one he_pos).mpr (by exact_mod_cast he1)
            have hexp : (X : ℝ) ^ (η - 4) ≤ (X : ℝ) ^ (-(3 * ε / 100)) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [η]; linarith only [hε, hε_le])
            have hc_le : 8 * C_dec * C_A ≤ C_tail + C_d1 + C_d2 + C_off := by
              have h1 : 8 * C_dec * C_A ≤ C_tail := by dsimp only [C_tail]; nlinarith only [hCdec_pos, hCtr_pos, hCdiv_pos, show (0 : ℝ) < C_A by positivity]
              linarith only [h1, show 0 ≤ C_d1 by positivity, show 0 ≤ C_d2 by positivity, show 0 ≤ C_off by positivity]
            calc _ ≤ (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
                  ((C_tail + C_d1 + C_d2 + C_off) * 1 * (X : ℝ) ^ (-(3 * ε / 100))) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hc_le h1e (by positivity) (by positivity))
                    hexp (by positivity) (by positivity)) (by positivity)
              _ ≤ _ := by
                  rw [mul_one, ← mul_assoc]
                  have h1 := le_mul_of_one_le_right (by positivity : 0 ≤ (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (C_tail + C_d1 + C_d2 + C_off)) hlog2X_ge1
                  exact mul_le_mul_of_nonneg_right h1 (by positivity)
    · -- Subcase 2: `H_real > X^(-ε/100)` ⇒ truncate `h` at `H = ⌈H_real * X^(ε/100)⌉₊` and apply `s2_de_bulk_bound`!
      push Not at hH_small
      let H : ℕ := ⌈H_real * (X : ℝ) ^ (ε / 100)⌉₊
      have hH_gt1 : (1 : ℝ) < H_real * (X : ℝ) ^ (ε / 100) := by
        have h1 := mul_lt_mul_of_pos_right hH_small hXeps100_pos
        rw [Real.rpow_neg hXpos.le, inv_mul_cancel₀ hXeps100_pos.ne'] at h1; exact h1
      have hH_pos : 1 ≤ H := Nat.le_ceil _ |>.trans' (by linarith only [hH_gt1]) |> Nat.cast_le.mp
      have hH_hi : (H : ℝ) ≤ 8 * ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 100) := by
        have h1 : (H : ℝ) < H_real * (X : ℝ) ^ (ε / 100) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : H_real ≤ 4 * ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ) / (M₁ : ℝ)) := by
          dsimp only [H_real]; push_cast
          have hDR : (D₂ : ℝ) * (R₂ : ℝ) ≤ 4 * ((D₁ : ℝ) * (R₁ : ℝ)) := by
            have hD' : (D₂ : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast hD₂
            have hR' : (R₂ : ℝ) ≤ 2 * (R₁ : ℝ) := by exact_mod_cast hR₂
            nlinarith only [hD', hR', hD₁_pos, hR₁_pos]
          calc (D₂ : ℝ) * (R₂ : ℝ) * (e : ℝ) / (M₁ : ℝ) ≤ 4 * ((D₁ : ℝ) * (R₁ : ℝ)) * (e : ℝ) / (M₁ : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDR he_pos.le) hM₁_pos.le
            _ = _ := by ring
        linarith only [h1, hH_gt1, mul_le_mul_of_nonneg_right h2 hXeps100_pos.le]
      let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
      -- Split `∑' h ≠ 0 = ∑ h ∈ Hset + tail`!
      have hsplit_all :
          (∑ k₁ ∈ Finset.Icc K₁ K₂, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
            ∑ r₁ ∈ Rset.filter (fun r => r.Coprime e),
              ((γr r₁ : ℂ) * ((((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) : ℝ) : ℂ)) *
                ∑' h : ℤ, if h ≠ 0 then
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
                  s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0) =
          (∑ k₁ ∈ Finset.Icc K₁ K₂, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
            ∑ r₁ ∈ Rset.filter (fun r => r.Coprime e),
              ((γr r₁ : ℂ) * ((((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) : ℝ) : ℂ)) *
                ∑ h ∈ Hset,
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
                  s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)) +
          (∑ k₁ ∈ Finset.Icc K₁ K₂, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
            ∑ r₁ ∈ Rset.filter (fun r => r.Coprime e),
              ((γr r₁ : ℂ) * ((((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) : ℝ) : ℂ)) *
                ((∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ))) *
                    (if h ≠ 0 then s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0)) -
                 (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ))) *
                    (if h ≠ 0 then s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [← mul_add]; congr 1
        have h1 : (∑' h : ℤ, if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
            s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0) =
            ∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ))) *
              (if h ≠ 0 then s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0) :=
          tsum_congr fun h => by rw [mul_div_assoc]; split_ifs <;> ring
        have h2 : (∑ h ∈ Hset, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
            s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)) =
            ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ))) *
              (if h ≠ 0 then s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0) := by
          dsimp only [Hset]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun h _ => by rw [mul_div_assoc]; split_ifs <;> ring
        rw [h1, h2]; ring
      rw [hsplit_all]
      -- Bound Tail via `hTrunc`:
      have hTail_bd :
          ‖∑ k₁ ∈ Finset.Icc K₁ K₂, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
            ∑ r₁ ∈ Rset.filter (fun r => r.Coprime e),
              ((γr r₁ : ℂ) * ((((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) : ℝ) : ℂ)) *
                ((∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ))) *
                    (if h ≠ 0 then s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0)) -
                 (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ))) *
                    (if h ≠ 0 then s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0)))‖ ≤
          (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
            C_tail * (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (-(3 * ε / 100)) := by
        have hper_r : ∀ k₁ ∈ Finset.Icc K₁ K₂, ∀ r₁ ∈ Rset.filter (fun r => r.Coprime e),
            ‖((((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) : ℝ) : ℂ) *
              ((∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ))) *
                  (if h ≠ 0 then s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0)) -
               (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ))) *
                  (if h ≠ 0 then s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0)))‖ ≤
            C_tr * (X : ℝ) ^ (-4 : ℝ) := by
          intro k₁ _ r₁ hr₁
          have hr₁_I := Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁).1)
          have hdre_pos : (0 : ℝ) < ((d * r₁ * e : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_pos (Nat.mul_pos hd1 (hR₁.trans hr₁_I.1)) he1
          set α := (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)
          have hα_pos : 0 < α := div_pos hM₁_pos hdre_pos
          have htr := hTrunc hα_pos zero_le_one hH_pos
            (fun h => if h ≠ 0 then s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0)
            (fun h => by split_ifs; exact norm_s2InvPhaseBfi_le_one _ _ _; simp)
          have hαH : (X : ℝ) ^ (ε / 100) ≤ α * (H : ℝ) := by
            have h1 : ((d * r₁ * e : ℕ) : ℝ) ≤ ((D₂ * R₂ * e : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_le_mul_right e (Nat.mul_le_mul hd_icc.2 hr₁_I.2)
            have h2 : H_real⁻¹ ≤ α := by
              dsimp only [α, H_real]; rw [inv_div]; exact div_le_div_of_nonneg_left hM₁_pos.le hdre_pos h1
            have h3 : H_real * (X : ℝ) ^ (ε / 100) ≤ (H : ℝ) := Nat.le_ceil _
            calc (X : ℝ) ^ (ε / 100) = H_real⁻¹ * (H_real * (X : ℝ) ^ (ε / 100)) := by field_simp [hHreal_pos.ne']
              _ ≤ α * (H : ℝ) := mul_le_mul h2 h3 (by positivity) hα_pos.le
          have hinv_pow : (α * (H : ℝ))⁻¹ ^ (N_dec - 1) ≤ (X : ℝ) ^ (-4 : ℝ) := by
            have h1 : (α * (H : ℝ))⁻¹ ≤ ((X : ℝ) ^ (ε / 100))⁻¹ := inv_anti₀ hXeps100_pos hαH
            have hexp : (4 : ℝ) ≤ (ε / 100) * ((N_dec - 1 : ℕ) : ℝ) := by
              have hle : 400 / ε ≤ ((N_dec - 1 : ℕ) : ℝ) := by
                have : ⌈400 / ε⌉₊ ≤ N_dec - 1 := by dsimp only [N_dec]; omega
                exact (Nat.le_ceil _).trans (by exact_mod_cast this)
              have h2 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ ε / 100)
              have h3 : (ε / 100) * (400 / ε) = 4 := by field_simp [hε.ne']; norm_num
              linarith only [h2, h3]
            calc (α * (H : ℝ))⁻¹ ^ (N_dec - 1) ≤ ((X : ℝ) ^ (ε / 100))⁻¹ ^ (N_dec - 1) :=
                  pow_le_pow_left₀ (by positivity) h1 _
              _ = (((X : ℝ) ^ (ε / 100)) ^ (N_dec - 1))⁻¹ := inv_pow _ _
              _ = ((X : ℝ) ^ ((ε / 100) * ((N_dec - 1 : ℕ) : ℝ)))⁻¹ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
              _ ≤ ((X : ℝ) ^ (4 : ℝ))⁻¹ := inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
              _ = (X : ℝ) ^ (-4 : ℝ) := (Real.rpow_neg hXpos.le 4).symm
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
          calc α * _ ≤ α * (C_tr * 1 * (α * (H : ℝ))⁻¹ ^ (N_dec - 1) * (1 / α)) := mul_le_mul_of_nonneg_left htr hα_pos.le
            _ = C_tr * (α * (H : ℝ))⁻¹ ^ (N_dec - 1) := by field_simp [hα_pos.ne']
            _ ≤ C_tr * (X : ℝ) ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left hinv_pow hCtr_pos.le
        have hR1_le_2X : (R₁ : ℝ) ≤ 2 * (X : ℝ) := (by exact_mod_cast hR : (R₁ : ℝ) ≤ (R₂ : ℝ)).trans hR₂_le_2X
        have hM1_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
        calc ‖∑ k₁ ∈ Finset.Icc K₁ K₂, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
                ∑ r₁ ∈ Rset.filter (fun r => r.Coprime e),
                  ((γr r₁ : ℂ) * ((((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) : ℝ) : ℂ)) *
                    ((∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ))) *
                        (if h ≠ 0 then s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0)) -
                     (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
                        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ))) *
                        (if h ≠ 0 then s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0)))‖
            ≤ ∑ _k₁ ∈ Finset.Icc K₁ K₂, B_A * (∑ _r₁ ∈ Rset.filter (fun r => r.Coprime e), (C_tr * (X : ℝ) ^ (-4 : ℝ))) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
              rw [norm_mul]
              refine mul_le_mul (hs2A_bd d hd e he k₁ hk₁) ?_ (norm_nonneg _) (by positivity)
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
              rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact (mul_le_of_le_one_left (norm_nonneg _) (hγr r₁)).trans (hper_r k₁ hk₁ r₁ hr₁)
          _ = ((Finset.Icc K₁ K₂).card : ℝ) * B_A * ((Rset.filter (fun r => r.Coprime e)).card : ℝ) *
                (C_tr * (X : ℝ) ^ (-4 : ℝ)) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (2 * (K₁ : ℝ)) * B_A * (2 * (R₁ : ℝ)) * (C_tr * (X : ℝ) ^ (-4 : ℝ)) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hK_card (by positivity)) hR_card (by positivity) (by positivity))
                le_rfl (by positivity) (by positivity)
          _ ≤ (2 * (K₁ : ℝ)) * B_A * (2 * (2 * (X : ℝ) * (M₁ : ℝ))) * (C_tr * (X : ℝ) ^ (-4 : ℝ)) := by
              have h1 : (R₁ : ℝ) ≤ 2 * (X : ℝ) * (M₁ : ℝ) := hR1_le_2X.trans (le_mul_of_one_le_right (by positivity) hM1_ge1)
              gcongr
          _ = (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
                ((8 * C_tr * C_A) * (D₁ : ℝ) * (X : ℝ) ^ (η - 3)) := by
              dsimp only [B_A]
              have hpow : (X : ℝ) ^ η * (X : ℝ) * (X : ℝ) ^ (-4 : ℝ) = (X : ℝ) ^ (η - 3) := by
                rw [← Real.rpow_add_one hXpos.ne', ← Real.rpow_add hXpos]; ring_nf
              rw [← hpow]; field_simp [hD₁_pos.ne', he_pos.ne']; ring
          _ ≤ (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
                C_tail * (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (-(3 * ε / 100)) := by
              have hD1_le_X : (D₁ : ℝ) ≤ 2 * (X : ℝ) := by
                have h1 : ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) :=
                  hDR_hi.trans (mul_le_mul_of_nonneg_left
                    ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num))
                have hR2_1 : (1 : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast (hR₁.trans hR)
                push_cast at h1; nlinarith only [h1, hR2_1, (by exact_mod_cast hD : (D₁ : ℝ) ≤ (D₂ : ℝ)), hD₁_pos]
              have hpow2 : (D₁ : ℝ) * (X : ℝ) ^ (η - 3) ≤ 2 * (X : ℝ) ^ (-(3 * ε / 100)) := by
                calc (D₁ : ℝ) * (X : ℝ) ^ (η - 3) ≤ (2 * (X : ℝ)) * (X : ℝ) ^ (η - 3) :=
                      mul_le_mul_of_nonneg_right hD1_le_X (by positivity)
                  _ = 2 * (X : ℝ) ^ (η - 2) := by
                      rw [mul_assoc, mul_comm (X : ℝ) _, ← Real.rpow_add_one hXpos.ne']; ring_nf
                  _ ≤ 2 * (X : ℝ) ^ (-(3 * ε / 100)) :=
                      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [η]; linarith only [hε, hε_le])) (by norm_num)
              have hc : 16 * C_tr * C_A ≤ C_tail := by dsimp only [C_tail]; nlinarith only [hCdec_pos, hCtr_pos, show (0 : ℝ) < C_A by positivity]
              calc _ ≤ (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
                    ((16 * C_tr * C_A) * (X : ℝ) ^ (-(3 * ε / 100))) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    rw [mul_assoc (8 * C_tr * C_A)]
                    exact (mul_le_mul_of_nonneg_left hpow2 (by positivity)).trans_eq (by ring)
                _ ≤ _ := by
                    have h1 : 16 * C_tr * C_A ≤ C_tail * (1 + Real.log (2 * (X : ℝ))) :=
                      hc.trans (le_mul_of_one_le_right (by positivity) hlog2X_ge1)
                    calc _ ≤ (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
                          ((C_tail * (1 + Real.log (2 * (X : ℝ)))) * (X : ℝ) ^ (-(3 * ε / 100))) :=
                          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
                      _ = _ := by ring
      -- Bound Bulk via `s2_de_bulk_bound` + splitting `√(T₁ + T₂ + T₃) ≤ √T₁ + √T₂ + √T₃`!
      have hBulk_raw := s2_de_bulk_bound (Dset := Dset) ha hX1 hη hCdiv_pos hDiv hC₂_pos hC₂ hCsep_pos hCsep
        hM₁ hK₁ hK hK₂ hD₁ hd_icc.1 hd_icc.2 hD₂ hR₁ hR hR₂ hR₂_le_2X hDR2_le_8X2 he1 he_d hH_pos
        hRsub (B_A := B_A) (by positivity) (fun k₁ hk₁ => hs2A_bd d hd e he k₁ hk₁) hγr
      have hBulk_bd :
          ‖∑ k₁ ∈ Finset.Icc K₁ K₂, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
            ∑ r₁ ∈ Rset.filter (fun r => r.Coprime e),
              ((γr r₁ : ℂ) * ((((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) : ℝ) : ℂ)) *
                ∑ h ∈ Hset,
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
                  s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)‖ ≤
          (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
            (C_d1 + C_d2 + C_off) * (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (-(3 * ε / 100)) := by
        -- Split `√(T_d2 + T_d1 + T_off) ≤ √T_d2 + √T_d1 + √T_off`:
        set A_j0 := ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η *
          (16 * (1 + Real.log (2 * (X : ℝ)))) * (K₁ : ℝ)
        set T_d2 := A_j0 * ((H : ℝ) ^ 2 / (D₁ : ℝ))
        set T_d1 := A_j0 * ((R₂ : ℝ) * (H : ℝ))
        set T_off := 128 * C₂ * Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η) *
          (R₁ : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)
        have hsq_split : Real.sqrt (A_j0 * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)) + T_off) ≤
            Real.sqrt T_d1 + Real.sqrt T_d2 + Real.sqrt T_off := by
          have hrew : A_j0 * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)) + T_off = T_d1 + T_d2 + T_off := by
            dsimp only [T_d1, T_d2]; ring
          rw [hrew]
          have hsq_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
            intro a b ha hb
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith only [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
          linarith only [hsq_add (T_d1 + T_d2) T_off (by positivity) (by positivity),
            hsq_add T_d1 T_d2 (by positivity) (by positivity)]
        have hpref_eq : Real.pi * C_sep * ((M₁ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ))) *
            (Real.sqrt (2 * (K₁ : ℝ)) * B_A) ≤
            (16 * Real.pi * C_sep * C_A) * (X : ℝ) ^ η *
              ((M₁ : ℝ) * (K₁ : ℝ) ^ ((3 : ℝ) / 2) / ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) * (e : ℝ) ^ 2)) := by
          have hsq2 : Real.sqrt (2 * (K₁ : ℝ)) ≤ 2 * (K₁ : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (K₁ : ℝ)]
            have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            exact mul_le_mul_of_nonneg_right h2 (by positivity)
          have hK32 : (K₁ : ℝ) ^ ((1 : ℝ) / 2) * (K₁ : ℝ) = (K₁ : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_add_one hK₁_pos.ne']; norm_num
          calc Real.pi * C_sep * ((M₁ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ))) * (Real.sqrt (2 * (K₁ : ℝ)) * B_A)
              ≤ Real.pi * C_sep * ((M₁ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ))) *
                  ((2 * (K₁ : ℝ) ^ ((1 : ℝ) / 2)) * (C_A * (X : ℝ) ^ η * (K₁ : ℝ) / ((D₁ : ℝ) * (e : ℝ)))) := by
                gcongr
            _ = (2 * Real.pi * C_sep * C_A) * (X : ℝ) ^ η *
                  ((M₁ : ℝ) * ((K₁ : ℝ) ^ ((1 : ℝ) / 2) * (K₁ : ℝ)) / ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) * (e : ℝ) ^ 2)) := by ring
            _ ≤ (16 * Real.pi * C_sep * C_A) * (X : ℝ) ^ η *
                  ((M₁ : ℝ) * (K₁ : ℝ) ^ ((3 : ℝ) / 2) / ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) * (e : ℝ) ^ 2)) := by
                rw [hK32]
                have hnn : 0 ≤ Real.pi * C_sep * C_A * (X : ℝ) ^ η *
                    ((M₁ : ℝ) * (K₁ : ℝ) ^ ((3 : ℝ) / 2) / ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) * (e : ℝ) ^ 2)) := by positivity
                linarith only [hnn]
        have h8X2_pow : (8 * (X : ℝ) ^ (2 : ℕ)) ^ η = (8 : ℝ) ^ η * (X : ℝ) ^ (2 * η) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; ring_nf
        have h8X2_pow2 : (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η) = (8 : ℝ) ^ (2 * η) * (X : ℝ) ^ (4 * η) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; ring_nf
        have hsq_log : Real.sqrt (1 + Real.log (2 * (X : ℝ))) ≤ 1 + Real.log (2 * (X : ℝ)) := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hlog2X_ge1]
        have h1e_le : (1 : ℝ) / Real.sqrt (e : ℝ) ≤ 1 := by
          have : (1 : ℝ) ≤ Real.sqrt (e : ℝ) := by rw [Real.le_sqrt zero_le_one he_pos.le]; exact_mod_cast he1
          exact (div_le_one (Real.sqrt_pos.mpr he_pos)).mpr this
        -- Bound the 3 pieces `P_d1`, `P_d2`, `P_off`!
        have hP1 : (16 * Real.pi * C_sep * C_A) * (X : ℝ) ^ η *
              ((M₁ : ℝ) * (K₁ : ℝ) ^ ((3 : ℝ) / 2) / ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) * (e : ℝ) ^ 2)) * Real.sqrt T_d1 ≤
            (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
              C_d1 * (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (-(3 * ε / 100)) := by
          have hTd1_le : T_d1 ≤ (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 16) *
              (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (2 * η + ε / 100) *
              ((K₁ : ℝ) * (R₁ : ℝ) ^ 2 * (D₁ : ℝ) * (e : ℝ) / (M₁ : ℝ)) := by
            dsimp only [T_d1, A_j0]
            rw [h8X2_pow]
            have hR2H : (R₂ : ℝ) * (H : ℝ) ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 * (e : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 100) := by
              calc (R₂ : ℝ) * (H : ℝ) ≤ (2 * (R₁ : ℝ)) * (8 * ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 100)) :=
                    mul_le_mul (by exact_mod_cast hR₂) hH_hi (Nat.cast_nonneg _) (by positivity)
                _ = _ := by ring
            calc _ ≤ ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * ((8 : ℝ) ^ η * (X : ℝ) ^ (2 * η)) *
                  (16 * (1 + Real.log (2 * (X : ℝ)))) * (K₁ : ℝ) *
                  (16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 * (e : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 100)) :=
                  mul_le_mul_of_nonneg_left hR2H (by positivity)
              _ = (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 16) *
                  (1 + Real.log (2 * (X : ℝ))) * ((X : ℝ) ^ (2 * η) * (X : ℝ) ^ (ε / 100)) *
                  ((K₁ : ℝ) * (R₁ : ℝ) ^ 2 * (D₁ : ℝ) * (e : ℝ) / (M₁ : ℝ)) := by ring
              _ = _ := by rw [← Real.rpow_add hXpos]
          have hsqTd1 : Real.sqrt T_d1 ≤
              Real.sqrt (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 16) *
              (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (η + ε / 200) *
              ((K₁ : ℝ) ^ ((1 : ℝ) / 2) * (R₁ : ℝ) * Real.sqrt (D₁ : ℝ) * Real.sqrt (e : ℝ) / Real.sqrt (M₁ : ℝ)) := by
            calc Real.sqrt T_d1
                ≤ Real.sqrt ((‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 16) *
                    (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (2 * η + ε / 100) *
                    ((K₁ : ℝ) * (R₁ : ℝ) ^ 2 * (D₁ : ℝ) * (e : ℝ) / (M₁ : ℝ))) := Real.sqrt_le_sqrt hTd1_le
              _ = Real.sqrt (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 16) *
                    Real.sqrt (1 + Real.log (2 * (X : ℝ))) * Real.sqrt ((X : ℝ) ^ (2 * η + ε / 100)) *
                    (Real.sqrt (K₁ : ℝ) * Real.sqrt ((R₁ : ℝ) ^ 2) * Real.sqrt (D₁ : ℝ) * Real.sqrt (e : ℝ) / Real.sqrt (M₁ : ℝ)) := by
                  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
                  congr 1
                  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                    Real.sqrt_mul (by positivity)]
              _ ≤ Real.sqrt (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 16) *
                    (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (η + ε / 200) *
                    ((K₁ : ℝ) ^ ((1 : ℝ) / 2) * (R₁ : ℝ) * Real.sqrt (D₁ : ℝ) * Real.sqrt (e : ℝ) / Real.sqrt (M₁ : ℝ)) := by
                  rw [Real.sqrt_sq hR₁_pos.le, Real.sqrt_eq_rpow (K₁ : ℝ), Real.sqrt_eq_rpow ((X : ℝ) ^ _),
                    ← Real.rpow_mul hXpos.le, show (2 * η + ε / 100) * ((1 : ℝ) / 2) = η + ε / 200 by ring]
                  gcongr
          have hsqDM : Real.sqrt ((D₁ : ℝ) / (M₁ : ℝ)) ≤ 16 * (X : ℝ) ^ (-(3 * ε / 80)) := by
            calc Real.sqrt ((D₁ : ℝ) / (M₁ : ℝ)) ≤ Real.sqrt (256 * (X : ℝ) ^ (-(3 * ε / 40))) := Real.sqrt_le_sqrt hDM_ratio
              _ = Real.sqrt 256 * ((X : ℝ) ^ (-(3 * ε / 40))) ^ ((1 : ℝ) / 2) := by
                  rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((X : ℝ) ^ _)]
              _ = 16 * (X : ℝ) ^ (-(3 * ε / 80)) := by
                  rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), ← Real.rpow_mul hXpos.le]; ring_nf
          have hK2_eq : (K₁ : ℝ) ^ ((3 : ℝ) / 2) * (K₁ : ℝ) ^ ((1 : ℝ) / 2) = (K₁ : ℝ) ^ 2 := by
            rw [← Real.rpow_add hK₁_pos]; norm_num
          calc _ ≤ (16 * Real.pi * C_sep * C_A) * (X : ℝ) ^ η *
                ((M₁ : ℝ) * (K₁ : ℝ) ^ ((3 : ℝ) / 2) / ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) * (e : ℝ) ^ 2)) *
                (Real.sqrt (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 16) *
                  (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (η + ε / 200) *
                  ((K₁ : ℝ) ^ ((1 : ℝ) / 2) * (R₁ : ℝ) * Real.sqrt (D₁ : ℝ) * Real.sqrt (e : ℝ) / Real.sqrt (M₁ : ℝ))) :=
                mul_le_mul_of_nonneg_left hsqTd1 (by positivity)
            _ = (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
                  (16 * Real.pi * C_sep * C_A *
                    Real.sqrt (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 16)) *
                  (1 + Real.log (2 * (X : ℝ))) *
                  ((1 / Real.sqrt (e : ℝ)) * Real.sqrt ((D₁ : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (2 * η + ε / 200)) := by
                have hXpow : (X : ℝ) ^ η * (X : ℝ) ^ (η + ε / 200) = (X : ℝ) ^ (2 * η + ε / 200) := by
                  rw [← Real.rpow_add hXpos]; ring_nf
                have he_sq : Real.sqrt (e : ℝ) * Real.sqrt (e : ℝ) = (e : ℝ) := Real.mul_self_sqrt he_pos.le
                have hse : Real.sqrt (e : ℝ) ≠ 0 := (Real.sqrt_pos.mpr he_pos).ne'
                have hsM : Real.sqrt (M₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₁_pos).ne'
                rw [Real.sqrt_div hD₁_pos.le, ← hXpow, ← hK2_eq]
                field_simp [hD₁_pos.ne', hR₁_pos.ne', he_pos.ne', hse, hsM]
                rw [Real.sq_sqrt he_pos.le]; ring
            _ ≤ (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
                  C_d1 * (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (-(3 * ε / 100)) := by
                have htail : (1 / Real.sqrt (e : ℝ)) * Real.sqrt ((D₁ : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (2 * η + ε / 200) ≤
                    16 * (X : ℝ) ^ (-(3 * ε / 100)) := by
                  calc _ ≤ 1 * (16 * (X : ℝ) ^ (-(3 * ε / 80))) * (X : ℝ) ^ (2 * η + ε / 200) :=
                        mul_le_mul_of_nonneg_right (mul_le_mul h1e_le hsqDM (Real.sqrt_nonneg _) zero_le_one) (by positivity)
                    _ = 16 * (X : ℝ) ^ (-(3 * ε / 80) + (2 * η + ε / 200)) := by rw [one_mul, mul_assoc, ← Real.rpow_add hXpos]
                    _ ≤ 16 * (X : ℝ) ^ (-(3 * ε / 100)) :=
                        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [η]; linarith only [hε])) (by norm_num)
                calc _ ≤ (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
                      (16 * Real.pi * C_sep * C_A *
                        Real.sqrt (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 16)) *
                      (1 + Real.log (2 * (X : ℝ))) * (16 * (X : ℝ) ^ (-(3 * ε / 100))) :=
                      mul_le_mul_of_nonneg_left htail (by positivity)
                  _ = _ := by dsimp only [C_d1]; ring
        have hP2 : (16 * Real.pi * C_sep * C_A) * (X : ℝ) ^ η *
              ((M₁ : ℝ) * (K₁ : ℝ) ^ ((3 : ℝ) / 2) / ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) * (e : ℝ) ^ 2)) * Real.sqrt T_d2 ≤
            (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
              C_d2 * (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (-(3 * ε / 100)) := by
          have hTd2_le : T_d2 ≤ (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 64) *
              (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (2 * η + ε / 50) *
              ((K₁ : ℝ) * (D₁ : ℝ) * (R₁ : ℝ) ^ 2 * (e : ℝ) ^ 2 / (M₁ : ℝ) ^ 2) := by
            dsimp only [T_d2, A_j0]; rw [h8X2_pow]
            have hH2D : (H : ℝ) ^ 2 / (D₁ : ℝ) ≤ 64 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 * (e : ℝ) ^ 2 / (M₁ : ℝ) ^ 2) * (X : ℝ) ^ (ε / 50) := by
              have h1 : (H : ℝ) ^ 2 ≤ (8 * ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 100)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hH_hi 2
              have hpow : ((X : ℝ) ^ (ε / 100)) ^ 2 = (X : ℝ) ^ (ε / 50) := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; ring_nf
              calc (H : ℝ) ^ 2 / (D₁ : ℝ)
                  ≤ (8 * ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 100)) ^ 2 / (D₁ : ℝ) :=
                    div_le_div_of_nonneg_right h1 hD₁_pos.le
                _ = 64 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 * (e : ℝ) ^ 2 / (M₁ : ℝ) ^ 2) * ((X : ℝ) ^ (ε / 100)) ^ 2 := by
                    field_simp [hD₁_pos.ne', hM₁_pos.ne']; ring
                _ = _ := by rw [hpow]
            calc _ ≤ ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * ((8 : ℝ) ^ η * (X : ℝ) ^ (2 * η)) *
                  (16 * (1 + Real.log (2 * (X : ℝ)))) * (K₁ : ℝ) *
                  (64 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 * (e : ℝ) ^ 2 / (M₁ : ℝ) ^ 2) * (X : ℝ) ^ (ε / 50)) :=
                  mul_le_mul_of_nonneg_left hH2D (by positivity)
              _ = (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 64) *
                  (1 + Real.log (2 * (X : ℝ))) * ((X : ℝ) ^ (2 * η) * (X : ℝ) ^ (ε / 50)) *
                  ((K₁ : ℝ) * (D₁ : ℝ) * (R₁ : ℝ) ^ 2 * (e : ℝ) ^ 2 / (M₁ : ℝ) ^ 2) := by ring
              _ = _ := by rw [← Real.rpow_add hXpos]
          have hsqTd2 : Real.sqrt T_d2 ≤
              Real.sqrt (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 64) *
              (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (η + ε / 100) *
              ((K₁ : ℝ) ^ ((1 : ℝ) / 2) * Real.sqrt (D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ) / (M₁ : ℝ)) := by
            calc Real.sqrt T_d2
                ≤ Real.sqrt ((‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 64) *
                    (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (2 * η + ε / 50) *
                    ((K₁ : ℝ) * (D₁ : ℝ) * (R₁ : ℝ) ^ 2 * (e : ℝ) ^ 2 / (M₁ : ℝ) ^ 2)) := Real.sqrt_le_sqrt hTd2_le
              _ = Real.sqrt (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 64) *
                    Real.sqrt (1 + Real.log (2 * (X : ℝ))) * Real.sqrt ((X : ℝ) ^ (2 * η + ε / 50)) *
                    (Real.sqrt (K₁ : ℝ) * Real.sqrt (D₁ : ℝ) * Real.sqrt ((R₁ : ℝ) ^ 2) * Real.sqrt ((e : ℝ) ^ 2) / Real.sqrt ((M₁ : ℝ) ^ 2)) := by
                  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
                  congr 1
                  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                    Real.sqrt_mul (by positivity)]
              _ ≤ _ := by
                  rw [Real.sqrt_sq hR₁_pos.le, Real.sqrt_sq he_pos.le, Real.sqrt_sq hM₁_pos.le,
                    Real.sqrt_eq_rpow (K₁ : ℝ), Real.sqrt_eq_rpow ((X : ℝ) ^ _),
                    ← Real.rpow_mul hXpos.le, show (2 * η + ε / 50) * ((1 : ℝ) / 2) = η + ε / 100 by ring]
                  gcongr
          have hK2_eq : (K₁ : ℝ) ^ ((3 : ℝ) / 2) * (K₁ : ℝ) ^ ((1 : ℝ) / 2) = (K₁ : ℝ) ^ 2 := by
            rw [← Real.rpow_add hK₁_pos]; norm_num
          have hsqD_le : Real.sqrt (D₁ : ℝ) / (M₁ : ℝ) ≤ 256 * (X : ℝ) ^ (-(3 * ε / 40)) := by
            have h1 : Real.sqrt (D₁ : ℝ) ≤ (D₁ : ℝ) := by
              rw [Real.sqrt_le_left hD₁_pos.le]; have : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁
              nlinarith only [this]
            exact (div_le_div_of_nonneg_right h1 hM₁_pos.le).trans hDM_ratio
          calc _ ≤ (16 * Real.pi * C_sep * C_A) * (X : ℝ) ^ η *
                ((M₁ : ℝ) * (K₁ : ℝ) ^ ((3 : ℝ) / 2) / ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) * (e : ℝ) ^ 2)) *
                (Real.sqrt (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 64) *
                  (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (η + ε / 100) *
                  ((K₁ : ℝ) ^ ((1 : ℝ) / 2) * Real.sqrt (D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ) / (M₁ : ℝ))) :=
                mul_le_mul_of_nonneg_left hsqTd2 (by positivity)
            _ = (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
                  (16 * Real.pi * C_sep * C_A *
                    Real.sqrt (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 64)) *
                  (1 + Real.log (2 * (X : ℝ))) *
                  ((Real.sqrt (D₁ : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (2 * η + ε / 100)) := by
                have hXpow : (X : ℝ) ^ η * (X : ℝ) ^ (η + ε / 100) = (X : ℝ) ^ (2 * η + ε / 100) := by
                  rw [← Real.rpow_add hXpos]; ring_nf
                rw [← hXpow, ← hK2_eq]
                field_simp [hD₁_pos.ne', hR₁_pos.ne', he_pos.ne', hM₁_pos.ne']
            _ ≤ (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
                  C_d2 * (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (-(3 * ε / 100)) := by
                have htail : (Real.sqrt (D₁ : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (2 * η + ε / 100) ≤
                    256 * (X : ℝ) ^ (-(3 * ε / 100)) := by
                  calc _ ≤ (256 * (X : ℝ) ^ (-(3 * ε / 40))) * (X : ℝ) ^ (2 * η + ε / 100) :=
                        mul_le_mul_of_nonneg_right hsqD_le (by positivity)
                    _ = 256 * (X : ℝ) ^ (-(3 * ε / 40) + (2 * η + ε / 100)) := by rw [mul_assoc, ← Real.rpow_add hXpos]
                    _ ≤ 256 * (X : ℝ) ^ (-(3 * ε / 100)) :=
                        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [η]; linarith only [hε])) (by norm_num)
                calc _ ≤ (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
                      (16 * Real.pi * C_sep * C_A *
                        Real.sqrt (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 : ℝ) ^ η * 16 * 64)) *
                      (1 + Real.log (2 * (X : ℝ))) * (256 * (X : ℝ) ^ (-(3 * ε / 100))) :=
                      mul_le_mul_of_nonneg_left htail (by positivity)
                  _ = _ := by dsimp only [C_d2]; ring
        have hP3 : (16 * Real.pi * C_sep * C_A) * (X : ℝ) ^ η *
              ((M₁ : ℝ) * (K₁ : ℝ) ^ ((3 : ℝ) / 2) / ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) * (e : ℝ) ^ 2)) * Real.sqrt T_off ≤
            (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
              C_off * (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (-(3 * ε / 100)) := by
          have hToff_le : T_off ≤ (128 * C₂ * Cdiv ^ 2 * (8 : ℝ) ^ (2 * η) * 64) *
              (X : ℝ) ^ (4 * η + ε / 50) *
              (((D₁ : ℝ) * (R₁ : ℝ)) ^ ((5 : ℝ) / 2) * (R₁ : ℝ) ^ ((5 : ℝ) / 2) * (e : ℝ) ^ 2 / (M₁ : ℝ) ^ 2) := by
            dsimp only [T_off]; rw [h8X2_pow2]
            have hH2 : (H : ℝ) ^ 2 ≤ 64 * ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2 * (e : ℝ) ^ 2 / (M₁ : ℝ) ^ 2) * (X : ℝ) ^ (ε / 50) := by
              have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hH_hi 2
              have hpow : ((X : ℝ) ^ (ε / 100)) ^ 2 = (X : ℝ) ^ (ε / 50) := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; ring_nf
              calc (H : ℝ) ^ 2 ≤ (8 * ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 100)) ^ 2 := h1
                _ = 64 * ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2 * (e : ℝ) ^ 2 / (M₁ : ℝ) ^ 2) * ((X : ℝ) ^ (ε / 100)) ^ 2 := by ring
                _ = _ := by rw [hpow]
            have hpow_alg : (R₁ : ℝ) ^ 2 * ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2 * (e : ℝ) ^ 2 / (M₁ : ℝ) ^ 2) *
                Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) =
                ((D₁ : ℝ) * (R₁ : ℝ)) ^ ((5 : ℝ) / 2) * (R₁ : ℝ) ^ ((5 : ℝ) / 2) * (e : ℝ) ^ 2 / (M₁ : ℝ) ^ 2 := by
              rw [Real.sqrt_mul hD₁_pos.le, Real.sqrt_sq hR₁_pos.le, Real.sqrt_eq_rpow,
                Real.mul_rpow hD₁_pos.le hR₁_pos.le]
              have hD52 : (D₁ : ℝ) ^ 2 * (D₁ : ℝ) ^ ((1 : ℝ) / 2) = (D₁ : ℝ) ^ ((5 : ℝ) / 2) := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hD₁_pos]; norm_num
              have hR5 : (R₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2 * (R₁ : ℝ) = (R₁ : ℝ) ^ ((5 : ℝ) / 2) * (R₁ : ℝ) ^ ((5 : ℝ) / 2) := by
                rw [← Real.rpow_add hR₁_pos]; norm_num; ring
              calc _ = ((D₁ : ℝ) ^ 2 * (D₁ : ℝ) ^ ((1 : ℝ) / 2)) * ((R₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2 * (R₁ : ℝ)) *
                    (e : ℝ) ^ 2 / (M₁ : ℝ) ^ 2 := by ring
                _ = _ := by rw [hD52, hR5]; ring
            calc _ ≤ 128 * C₂ * Cdiv ^ 2 * ((8 : ℝ) ^ (2 * η) * (X : ℝ) ^ (4 * η)) * (R₁ : ℝ) ^ 2 *
                  (64 * ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2 * (e : ℝ) ^ 2 / (M₁ : ℝ) ^ 2) * (X : ℝ) ^ (ε / 50)) *
                  Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) := by gcongr
              _ = (128 * C₂ * Cdiv ^ 2 * (8 : ℝ) ^ (2 * η) * 64) *
                  ((X : ℝ) ^ (4 * η) * (X : ℝ) ^ (ε / 50)) *
                  ((R₁ : ℝ) ^ 2 * ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2 * (e : ℝ) ^ 2 / (M₁ : ℝ) ^ 2) *
                    Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) := by ring
              _ = _ := by rw [← Real.rpow_add hXpos, hpow_alg]
          have hsqToff : Real.sqrt T_off ≤
              Real.sqrt (128 * C₂ * Cdiv ^ 2 * (8 : ℝ) ^ (2 * η) * 64) *
              (X : ℝ) ^ (2 * η + ε / 100) *
              (((D₁ : ℝ) * (R₁ : ℝ)) ^ ((5 : ℝ) / 4) * (R₁ : ℝ) ^ ((5 : ℝ) / 4) * (e : ℝ) / (M₁ : ℝ)) := by
            calc Real.sqrt T_off
                ≤ Real.sqrt ((128 * C₂ * Cdiv ^ 2 * (8 : ℝ) ^ (2 * η) * 64) *
                    (X : ℝ) ^ (4 * η + ε / 50) *
                    (((D₁ : ℝ) * (R₁ : ℝ)) ^ ((5 : ℝ) / 2) * (R₁ : ℝ) ^ ((5 : ℝ) / 2) * (e : ℝ) ^ 2 / (M₁ : ℝ) ^ 2)) :=
                  Real.sqrt_le_sqrt hToff_le
              _ = Real.sqrt (128 * C₂ * Cdiv ^ 2 * (8 : ℝ) ^ (2 * η) * 64) *
                    Real.sqrt ((X : ℝ) ^ (4 * η + ε / 50)) *
                    (Real.sqrt (((D₁ : ℝ) * (R₁ : ℝ)) ^ ((5 : ℝ) / 2)) * Real.sqrt ((R₁ : ℝ) ^ ((5 : ℝ) / 2)) *
                      Real.sqrt ((e : ℝ) ^ 2) / Real.sqrt ((M₁ : ℝ) ^ 2)) := by
                  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
                  congr 1
                  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
              _ = _ := by
                  rw [Real.sqrt_sq he_pos.le, Real.sqrt_sq hM₁_pos.le,
                    Real.sqrt_eq_rpow ((X : ℝ) ^ _), ← Real.rpow_mul hXpos.le,
                    Real.sqrt_eq_rpow (((D₁ : ℝ) * (R₁ : ℝ)) ^ _), ← Real.rpow_mul (by positivity),
                    Real.sqrt_eq_rpow ((R₁ : ℝ) ^ _), ← Real.rpow_mul hR₁_pos.le,
                    show (4 * η + ε / 50) * ((1 : ℝ) / 2) = 2 * η + ε / 100 by ring,
                    show ((5 : ℝ) / 2) * ((1 : ℝ) / 2) = (5 : ℝ) / 4 by norm_num]
          have hR_split : (R₁ : ℝ) ^ ((5 : ℝ) / 4) / (R₁ : ℝ) = (R₁ : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_sub_one hR₁_pos.ne']; norm_num
          have hK_split : (K₁ : ℝ) ^ 2 / (K₁ : ℝ) ^ ((3 : ℝ) / 2) = (K₁ : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_sub hK₁_pos]; norm_num
          calc _ ≤ (16 * Real.pi * C_sep * C_A) * (X : ℝ) ^ η *
                ((M₁ : ℝ) * (K₁ : ℝ) ^ ((3 : ℝ) / 2) / ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) * (e : ℝ) ^ 2)) *
                (Real.sqrt (128 * C₂ * Cdiv ^ 2 * (8 : ℝ) ^ (2 * η) * 64) *
                  (X : ℝ) ^ (2 * η + ε / 100) *
                  (((D₁ : ℝ) * (R₁ : ℝ)) ^ ((5 : ℝ) / 4) * (R₁ : ℝ) ^ ((5 : ℝ) / 4) * (e : ℝ) / (M₁ : ℝ))) :=
                mul_le_mul_of_nonneg_left hsqToff (by positivity)
            _ = (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
                  (16 * Real.pi * C_sep * C_A * Real.sqrt (128 * C₂ * Cdiv ^ 2 * (8 : ℝ) ^ (2 * η) * 64)) *
                  ((((D₁ : ℝ) * (R₁ : ℝ)) ^ ((5 : ℝ) / 4) * (R₁ : ℝ) ^ ((1 : ℝ) / 4) / ((M₁ : ℝ) * (K₁ : ℝ) ^ ((1 : ℝ) / 2))) *
                    (X : ℝ) ^ (3 * η + ε / 100)) := by
                have hXpow : (X : ℝ) ^ η * (X : ℝ) ^ (2 * η + ε / 100) = (X : ℝ) ^ (3 * η + ε / 100) := by
                  rw [← Real.rpow_add hXpos]; ring_nf
                rw [← hXpow, ← hR_split, ← hK_split]
                field_simp [hD₁_pos.ne', hR₁_pos.ne', he_pos.ne', hM₁_pos.ne', hK₁_pos.ne',
                  (Real.rpow_pos_of_pos hK₁_pos _).ne']
            _ ≤ (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
                  C_off * (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (-(3 * ε / 100)) := by
                have htail : (((D₁ : ℝ) * (R₁ : ℝ)) ^ ((5 : ℝ) / 4) * (R₁ : ℝ) ^ ((1 : ℝ) / 4) / ((M₁ : ℝ) * (K₁ : ℝ) ^ ((1 : ℝ) / 2))) *
                    (X : ℝ) ^ (3 * η + ε / 100) ≤ 32 * (X : ℝ) ^ (-(3 * ε / 100)) := by
                  calc _ ≤ (32 * (X : ℝ) ^ (-(1 : ℝ) / 56)) * (X : ℝ) ^ (3 * η + ε / 100) :=
                        mul_le_mul_of_nonneg_right hOff_ratio (by positivity)
                    _ = 32 * (X : ℝ) ^ (-(1 : ℝ) / 56 + (3 * η + ε / 100)) := by rw [mul_assoc, ← Real.rpow_add hXpos]
                    _ ≤ 32 * (X : ℝ) ^ (-(3 * ε / 100)) :=
                        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1
                          (by dsimp only [η]; linarith only [hε, hε_le])) (by norm_num)
                calc _ ≤ (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
                      (16 * Real.pi * C_sep * C_A * Real.sqrt (128 * C₂ * Cdiv ^ 2 * (8 : ℝ) ^ (2 * η) * 64)) *
                      (32 * (X : ℝ) ^ (-(3 * ε / 100))) := mul_le_mul_of_nonneg_left htail (by positivity)
                  _ = (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
                      C_off * (X : ℝ) ^ (-(3 * ε / 100)) := by dsimp only [C_off]; ring
                  _ ≤ _ := by
                      have h1 := le_mul_of_one_le_right (by positivity :
                        0 ≤ (1 / ((D₁ : ℝ) * (e : ℝ))) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * C_off) hlog2X_ge1
                      exact mul_le_mul_of_nonneg_right h1 (by positivity)
        calc _ ≤ Real.pi * C_sep * ((M₁ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ))) * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) *
              (Real.sqrt T_d1 + Real.sqrt T_d2 + Real.sqrt T_off) :=
              hBulk_raw.trans (mul_le_mul_of_nonneg_left hsq_split (by positivity))
          _ ≤ (16 * Real.pi * C_sep * C_A) * (X : ℝ) ^ η *
                ((M₁ : ℝ) * (K₁ : ℝ) ^ ((3 : ℝ) / 2) / ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) * (e : ℝ) ^ 2)) *
                (Real.sqrt T_d1 + Real.sqrt T_d2 + Real.sqrt T_off) :=
              mul_le_mul_of_nonneg_right hpref_eq (by positivity)
          _ = (16 * Real.pi * C_sep * C_A) * (X : ℝ) ^ η *
                ((M₁ : ℝ) * (K₁ : ℝ) ^ ((3 : ℝ) / 2) / ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) * (e : ℝ) ^ 2)) * Real.sqrt T_d1 +
              (16 * Real.pi * C_sep * C_A) * (X : ℝ) ^ η *
                ((M₁ : ℝ) * (K₁ : ℝ) ^ ((3 : ℝ) / 2) / ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) * (e : ℝ) ^ 2)) * Real.sqrt T_d2 +
              (16 * Real.pi * C_sep * C_A) * (X : ℝ) ^ η *
                ((M₁ : ℝ) * (K₁ : ℝ) ^ ((3 : ℝ) / 2) / ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) * (e : ℝ) ^ 2)) * Real.sqrt T_off := by ring
          _ ≤ _ := (add_le_add (add_le_add hP1 hP2) hP3).trans_eq (by ring)
      exact (norm_add_le _ _).trans ((add_le_add hBulk_bd hTail_bd).trans_eq (by ring))
  -- Sum `hde_bd` over `d ∈ Dset` (`≤ 2 D₁`) and `e ∈ Icc 1 R₂` (`∑ 1/e ≤ 1 + log(2 X)`)!
  rw [stage1S2Bfi_sub_M3_eq_sum_de hM₁ hK₁ hD₁ hR₁ β γr]
  have hD_card : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ) := by
    have : Dset.card ≤ 2 * D₁ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hharm : ∀ N : ℕ, 1 ≤ N → ∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / (e : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    intro N hN
    induction N with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
          have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
          rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog
          have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
          linarith only [hlog, hsub]
        linarith only [ih hn1, hstep]
  have hsum_inv_e_d : ∀ d : ℕ, ∑ e ∈ (Finset.Icc 1 R₂).filter (fun e => e.Coprime d), (1 : ℝ) / (e : ℝ) ≤
      1 + Real.log (2 * (X : ℝ)) := fun d => by
    have h1 := hharm R₂ (hR₁.trans hR)
    have h2 : Real.log (R₂ : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (hR₁.trans hR)) hR₂_le_2X
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
      (h1.trans (by linarith only [h2]))
  have hlog2_abs : C_tot * (1 + Real.log (2 * (X : ℝ))) ^ 2 ≤ (X : ℝ) ^ (ε / 200) := by
    have hlogX2 : (Real.log (X : ℝ)) ^ 2 ≤ (1 / (8 * C_tot)) * (X : ℝ) ^ (ε / 500) := by
      have h := hXlog (X : ℝ) hX_log
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hX1) _),
        Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hXpos _),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      exact h
    have h1l2 : (1 + Real.log (2 * (X : ℝ))) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      have hX2000 : (2000 : ℝ) ≤ Real.log (X : ℝ) := by
        rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hX_exp
      have h1 : 1 + Real.log (2 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
        rw [Real.log_mul (by norm_num) hXpos.ne']; linarith only [hX2000, Real.log_two_lt_d9]
      calc (1 + Real.log (2 * (X : ℝ))) ^ 2 ≤ (2 * Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 4 * (Real.log (X : ℝ)) ^ 2 := by ring
    calc C_tot * (1 + Real.log (2 * (X : ℝ))) ^ 2
        ≤ C_tot * (4 * (Real.log (X : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left h1l2 hCtot_pos.le
      _ ≤ C_tot * (4 * ((1 / (8 * C_tot)) * (X : ℝ) ^ (ε / 500))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogX2 (by norm_num)) hCtot_pos.le
      _ = (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 500) := by field_simp [hCtot_pos.ne']; ring
      _ ≤ 1 * (X : ℝ) ^ (ε / 200) := mul_le_mul (by norm_num)
          (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])) (by positivity) zero_le_one
      _ = (X : ℝ) ^ (ε / 200) := one_mul _
  calc ‖∑ d ∈ Dset, ∑ e ∈ (Finset.Icc 1 R₂).filter (fun e => e.Coprime d), _‖
      ≤ ∑ d ∈ Dset, ∑ e ∈ (Finset.Icc 1 R₂).filter (fun e => e.Coprime d),
          ((1 / (e : ℝ)) * ((1 / (D₁ : ℝ)) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
            (C_tail + C_d1 + C_d2 + C_off) * (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (-(3 * ε / 100)))) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
        rw [norm_mul]
        have hμ : ‖((ArithmeticFunction.moebius e : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
        exact ((mul_le_of_le_one_left (norm_nonneg _) hμ).trans (hde_bd d hd e he)).trans_eq (by ring)
    _ ≤ ∑ _d ∈ Dset, (1 + Real.log (2 * (X : ℝ))) *
          ((1 / (D₁ : ℝ)) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
            (C_tail + C_d1 + C_d2 + C_off) * (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (-(3 * ε / 100))) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hsum_inv_e_d d) (by positivity)
    _ ≤ (2 * (D₁ : ℝ)) * ((1 + Real.log (2 * (X : ℝ))) *
          ((1 / (D₁ : ℝ)) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
            (C_tail + C_d1 + C_d2 + C_off) * (1 + Real.log (2 * (X : ℝ))) * (X : ℝ) ^ (-(3 * ε / 100)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hD_card (by positivity)
    _ = (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
          ((2 * (C_tail + C_d1 + C_d2 + C_off)) * (1 + Real.log (2 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (-(3 * ε / 100))) := by
        field_simp [hD₁_pos.ne']
    _ ≤ (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
          ((C_tot * (1 + Real.log (2 * (X : ℝ))) ^ 2) * (X : ℝ) ^ (-(3 * ε / 100))) := by
        have hc : 2 * (C_tail + C_d1 + C_d2 + C_off) ≤ (1 / 16 : ℝ) * C_tot := by dsimp only [C_tot]; linarith
        calc _ ≤ (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
              (((1 / 16 : ℝ) * C_tot) * (1 + Real.log (2 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (-(3 * ε / 100))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)) (by positivity)
          _ = _ := by ring
    _ ≤ (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
          ((X : ℝ) ^ (ε / 200) * (X : ℝ) ^ (-(3 * ε / 100))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog2_abs (by positivity)) (by positivity)
    _ ≤ (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40)) := by
        rw [← Real.rpow_add hXpos]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])) (by positivity)

end
end Bfi47
