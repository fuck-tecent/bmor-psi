import Conjectures.Erdos.P374.Helpers

/-!
CLEAN-ROOM PROOF COMPONENT FOR ERDOS PROBLEM 374 (LARGE-X THRESHOLD BUNDLE).

ATTRIBUTION (CC BY 4.0):
MATHEMATICAL FRAMEWORK ADAPTED FROM FEDIR YUDIN,
SQUARE PRODUCTS OF FACTORIALS AND A CONJECTURE OF ERDOS AND GRAHAM,
ARXIV:2610.01899V1 (SUBMITTED 1 OCT 2026),
LICENSED UNDER CREATIVE COMMONS ATTRIBUTION 4.0 INTERNATIONAL (CC BY 4.0),
HTTPS://CREATIVECOMMONS.ORG/LICENSES/BY/4.0/ .
-/

namespace Conjectures.Erdos.P374Aux

open Finset Real Filter

/-- Collected asymptotic inequalities holding for all sufficiently large `X`. -/
structure LargeXBounds (Cθ κ α : ℝ) (X_dy X_pi X_me Z₀ X : ℕ) : Prop where
  hX20 : 20 ≤ X
  hXme : X_me ≤ X
  hXdy : X_dy ≤ X
  hXpi : X_pi ≤ X
  h3_5a : (3 : ℝ) ≤ (X : ℝ) ^ (5 * α)
  hZ0_le : max 2 (Z₀ : ℝ) ≤ (X : ℝ) ^ (α / 2)
  h4_half : 4 * ((X : ℝ) ^ (α / 2) + 2) ≤ (X : ℝ) ^ α
  hlog_kap : 4 * (Real.log 4 + 1 / κ) / α ≤ Real.log (X : ℝ)
  hpi_b : 2 * (X_pi : ℝ) ≤ (X : ℝ) ^ (1 - α)
  h10_ap : 10 * ((X : ℝ) ^ α / 2 + 1) < (X : ℝ) ^ (1 - α)
  hrank_tail : 2 * (X : ℝ) ^ (3 / 4 : ℝ) ≤ (κ * α / 100) * (X : ℝ)
  hC_log4 : 2000 * Cθ * (Real.log (X : ℝ)) ^ 4 < (X : ℝ) ^ (1 / 2 - α)
  h20_dy : 20 * (X_dy : ℝ) < (X : ℝ) ^ (1 - α)
  hC_log2 : 200 * Cθ * (Real.log (X : ℝ)) ^ 2 < (X : ℝ) ^ (1 / 2 : ℝ)
  hX20_big : 1100000000000000000 ≤ (X : ℝ) / 20
  hlog8 : 8 ≤ Real.log (X : ℝ)
  hlog3_hi : (Real.log (X : ℝ)) ^ 3 ≤ (X : ℝ) / 20 / 10000000000000
  h7a_err : 256 * Real.sqrt (2 * (X : ℝ)) +
    640 * (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ))) ^ 2 / ((Real.log (X : ℝ)) ^ 3 / 2) ≤
    (κ * α / 100) * (X : ℝ)
  hA7b_big : 1100000000000000000 ≤ (X : ℝ) ^ (1 - α) / 20
  h2_3a : (2 : ℝ) ≤ (X : ℝ) ^ (3 * α)
  h12_a3a : 12 * (X : ℝ) ^ α ≤ (X : ℝ) ^ (3 * α)
  hl4_3a : 24 * (Real.log (X : ℝ)) ^ 4 < (X : ℝ) ^ (3 * α)
  hl2_3a : 24 * (Real.log (2 * (X : ℝ))) ^ 2 ≤ (X : ℝ) ^ (3 * α)
  h3a_hi : (X : ℝ) ^ (3 * α) ≤ (X : ℝ) ^ (1 - α) / 20 / 10000000000000
  h7b_err : 2 * (256 * Real.sqrt (2 * (X : ℝ)) +
    640 * (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ))) ^ 2 / ((X : ℝ) ^ (3 * α) / 6)) *
    (X : ℝ) ^ α * (1 + Real.log (X : ℝ)) ≤ (κ * α / 100) * (X : ℝ)
  hl3_5a : (Real.log (X : ℝ)) ^ 3 < (X : ℝ) ^ (5 * α)
  hdy_4a : (X_dy : ℝ) ≤ (X : ℝ) ^ (4 * α)
  h4l_4a : 4 * ((Real.log (X : ℝ)) ^ 3 + (X : ℝ) ^ (3 * α)) * Real.log (X : ℝ) ≤
    (X : ℝ) ^ (4 * α)
  h4lt5 : (X : ℝ) ^ (4 * α) < (X : ℝ) ^ (5 * α)
  h500_6a : 500 * (X : ℝ) ^ (6 * α) ≤ (X : ℝ) ^ (8 / 100 : ℝ)
  h3_8 : (3 : ℝ) ≤ (X : ℝ) ^ (8 / 100 : ℝ)
  hgal_err : 40 * (X : ℝ) ^ (92 / 100 : ℝ) / Real.log (X : ℝ) ≤ (κ * α / 100) * (X : ℝ)

private lemma ev_basic {κ α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 200)
    (X_dy X_pi X_me Z₀ : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      20 ≤ X ∧ X_me ≤ X ∧ X_dy ≤ X ∧ X_pi ≤ X ∧
      (3 : ℝ) ≤ (X : ℝ) ^ (5 * α) ∧
      max 2 (Z₀ : ℝ) ≤ (X : ℝ) ^ (α / 2) ∧
      4 * ((X : ℝ) ^ (α / 2) + 2) ≤ (X : ℝ) ^ α ∧
      4 * (Real.log 4 + 1 / κ) / α ≤ Real.log (X : ℝ) ∧
      2 * (X_pi : ℝ) ≤ (X : ℝ) ^ (1 - α) ∧
      10 * ((X : ℝ) ^ α / 2 + 1) < (X : ℝ) ^ (1 - α) := by
  filter_upwards [eventually_ge_atTop (max (max (max 20 X_me) X_dy) X_pi),
    eventually_const_le_rpow 3 (by positivity : 0 < 5 * α),
    eventually_const_le_rpow (max 2 (Z₀ : ℝ)) (by positivity : 0 < α / 2),
    eventually_const_le_rpow 16 (by positivity : 0 < α / 2),
    eventually_const_le_log (4 * (Real.log 4 + 1 / κ) / α),
    eventually_const_le_rpow (2 * (X_pi : ℝ)) (by linarith : 0 < 1 - α),
    eventually_const_lt_rpow 20 (by linarith : 0 < 1 - 2 * α)] with
    X hXge h3 hZ h16 hlog hpi_b h20
  have hX20 : 20 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  refine ⟨hX20, by omega, by omega, by omega, h3, hZ, ?_, hlog, hpi_b, ?_⟩
  · have hsq : (X : ℝ) ^ (α / 2) * (X : ℝ) ^ (α / 2) = (X : ℝ) ^ α := by
      rw [← Real.rpow_add hXpos]; ring_nf
    nlinarith only [h16, hsq]
  · have hprod : (X : ℝ) ^ (1 - 2 * α) * (X : ℝ) ^ α = (X : ℝ) ^ (1 - α) := by
      rw [← Real.rpow_add hXpos]; ring_nf
    have hXa1 : (1 : ℝ) ≤ (X : ℝ) ^ α :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) hα_pos.le
    nlinarith only [h20, hprod, hXa1]

private lemma ev_coarse {Cθ κ α : ℝ} (hCθ : 1 ≤ Cθ) (hκ : 0 < κ)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 200) (X_dy : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      2 * (X : ℝ) ^ (3 / 4 : ℝ) ≤ (κ * α / 100) * (X : ℝ) ∧
      2000 * Cθ * (Real.log (X : ℝ)) ^ 4 < (X : ℝ) ^ (1 / 2 - α) ∧
      20 * (X_dy : ℝ) < (X : ℝ) ^ (1 - α) ∧
      200 * Cθ * (Real.log (X : ℝ)) ^ 2 < (X : ℝ) ^ (1 / 2 : ℝ) := by
  filter_upwards [
    eventually_const_le_rpow (200 / (κ * α)) (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_mul_log_pow_le_rpow (4000 * Cθ) 4 (by linarith : 0 < 1 / 2 - α),
    eventually_const_lt_rpow (20 * (X_dy : ℝ)) (by linarith : 0 < 1 - α),
    eventually_mul_log_pow_le_rpow (400 * Cθ) 2 (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop (2 : ℕ)] with X hrank hlog4 hdy_b hlog2 hX2
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX2)
  refine ⟨?_, ?_, hdy_b, ?_⟩
  · have hsp : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have h1 : (200 / (κ * α)) * (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) :=
      (mul_le_mul_of_nonneg_right hrank (Real.rpow_nonneg hXpos.le _)).trans_eq hsp
    have hka : 0 < κ * α := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ κ * α / 100 by positivity)
    have heq : (κ * α / 100) * ((200 / (κ * α)) * (X : ℝ) ^ (3 / 4 : ℝ)) =
        2 * (X : ℝ) ^ (3 / 4 : ℝ) := by field_simp [hka.ne']; ring
    linarith only [h2, heq]
  · have hpos : 0 < 2000 * Cθ * (Real.log (X : ℝ)) ^ 4 := by positivity
    linarith only [hlog4, hpos]
  · have hpos : 0 < 200 * Cθ * (Real.log (X : ℝ)) ^ 2 := by positivity
    linarith only [hlog2, hpos]

private lemma ev_7a {κ α : ℝ} (hκ : 0 < κ) (hα_pos : 0 < α) :
    ∀ᶠ X : ℕ in atTop,
      1100000000000000000 ≤ (X : ℝ) / 20 ∧
      8 ≤ Real.log (X : ℝ) ∧
      (Real.log (X : ℝ)) ^ 3 ≤ (X : ℝ) / 20 / 10000000000000 ∧
      256 * Real.sqrt (2 * (X : ℝ)) +
        640 * (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ))) ^ 2 / ((Real.log (X : ℝ)) ^ 3 / 2) ≤
        (κ * α / 100) * (X : ℝ) := by
  filter_upwards [
    eventually_const_le_rpow (20 * 1100000000000000000 : ℝ) (by norm_num : (0 : ℝ) < 1),
    eventually_const_le_log (max 8 (2048000 / (κ * α))),
    eventually_mul_log_pow_le_rpow (20 * 10000000000000 : ℝ) 3 (by norm_num : (0 : ℝ) < 1),
    eventually_const_le_rpow (80000 / (κ * α)) (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop (4 : ℕ)] with X hXbig hlog_big hlog3 hsq_big hX4
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rw [Real.rpow_one] at hXbig hlog3
  have hlog8 : 8 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_big
  have hlog_ka : 2048000 / (κ * α) ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlog_big
  refine ⟨by linarith only [hXbig], hlog8, by linarith only [hlog3], ?_⟩
  have hlog2X : Real.log (2 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
    rw [Real.log_mul (by norm_num) hXpos.ne']
    linarith [Real.log_two_lt_d9]
  have hlog2X_nn : 0 ≤ Real.log (2 * (X : ℝ)) := by
    apply Real.log_nonneg
    have h4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
    linarith only [h4]
  have hka : 0 < κ * α := by positivity
  have hterm1 : 256 * Real.sqrt (2 * (X : ℝ)) ≤ (κ * α / 200) * (X : ℝ) := by
    have hsq2 : Real.sqrt (2 * (X : ℝ)) ≤ 1.5 * Real.sqrt (X : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 2 ≤ 1.5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith only [this, Real.sqrt_nonneg (X : ℝ)]
    have hss : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
    rw [← Real.sqrt_eq_rpow] at hsq_big
    have h1 : (80000 / (κ * α)) * Real.sqrt (X : ℝ) ≤ (X : ℝ) :=
      (mul_le_mul_of_nonneg_right hsq_big (Real.sqrt_nonneg _)).trans_eq hss
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ κ * α / 200 by positivity)
    have heq : (κ * α / 200) * ((80000 / (κ * α)) * Real.sqrt (X : ℝ)) =
        400 * Real.sqrt (X : ℝ) := by field_simp [hka.ne']; ring
    linarith only [hsq2, h2, heq, Real.sqrt_nonneg (X : ℝ)]
  have hterm2 : 640 * (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ))) ^ 2 /
      ((Real.log (X : ℝ)) ^ 3 / 2) ≤ (κ * α / 200) * (X : ℝ) := by
    have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog8]
    have hsq_l : (Real.log (2 * (X : ℝ))) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      calc (Real.log (2 * (X : ℝ))) ^ 2 ≤ (2 * Real.log (X : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlog2X_nn hlog2X 2
        _ = 4 * (Real.log (X : ℝ)) ^ 2 := by ring
    calc 640 * (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ))) ^ 2 / ((Real.log (X : ℝ)) ^ 3 / 2)
        ≤ 640 * (2 * (X : ℝ)) * (4 * (Real.log (X : ℝ)) ^ 2) / ((Real.log (X : ℝ)) ^ 3 / 2) := by
            gcongr
      _ = 10240 * (X : ℝ) / Real.log (X : ℝ) := by field_simp [hlog_pos.ne']; ring
      _ ≤ (κ * α / 200) * (X : ℝ) := by
            rw [div_le_iff₀ hlog_pos]
            have h := mul_le_mul_of_nonneg_left hlog_ka (show 0 ≤ κ * α / 200 by positivity)
            have heq : (κ * α / 200) * (2048000 / (κ * α)) = 10240 := by
              field_simp [hka.ne']; ring
            nlinarith only [h, heq, hXpos]
  linarith only [hterm1, hterm2]

private lemma ev_7b {κ α : ℝ} (hκ : 0 < κ) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 200) :
    ∀ᶠ X : ℕ in atTop,
      1100000000000000000 ≤ (X : ℝ) ^ (1 - α) / 20 ∧
      (2 : ℝ) ≤ (X : ℝ) ^ (3 * α) ∧
      12 * (X : ℝ) ^ α ≤ (X : ℝ) ^ (3 * α) ∧
      24 * (Real.log (X : ℝ)) ^ 4 < (X : ℝ) ^ (3 * α) ∧
      24 * (Real.log (2 * (X : ℝ))) ^ 2 ≤ (X : ℝ) ^ (3 * α) ∧
      (X : ℝ) ^ (3 * α) ≤ (X : ℝ) ^ (1 - α) / 20 / 10000000000000 ∧
      2 * (256 * Real.sqrt (2 * (X : ℝ)) +
        640 * (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ))) ^ 2 / ((X : ℝ) ^ (3 * α) / 6)) *
        (X : ℝ) ^ α * (1 + Real.log (X : ℝ)) ≤ (κ * α / 100) * (X : ℝ) := by
  filter_upwards [
    eventually_const_le_rpow (20 * 1100000000000000000 : ℝ) (by linarith : 0 < 1 - α),
    eventually_const_le_rpow 2 (by positivity : 0 < 3 * α),
    eventually_const_le_rpow 12 (by positivity : 0 < 2 * α),
    eventually_mul_log_pow_le_rpow 48 4 (by positivity : 0 < 3 * α),
    eventually_mul_log_pow_le_rpow 96 2 (by positivity : 0 < 3 * α),
    eventually_const_le_rpow (20 * 10000000000000 : ℝ) (by linarith : 0 < 1 - 4 * α),
    eventually_mul_log_pow_le_rpow (320000 / (κ * α)) 1 (by linarith : 0 < 1 / 2 - α),
    eventually_mul_log_pow_le_rpow (32000000 / (κ * α)) 3 (by positivity : 0 < 2 * α),
    eventually_ge_atTop (4 : ℕ),
    eventually_const_le_log 2] with X hA h2 h12 hl4 hl2 hhi hterm1 hterm2 hX4 hlog2
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog2]
  have hlog2X : Real.log (2 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
    rw [Real.log_mul (by norm_num) hXpos.ne']; linarith [Real.log_two_lt_d9]
  have hlog2X_nn : 0 ≤ Real.log (2 * (X : ℝ)) := by
    apply Real.log_nonneg
    have h4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
    linarith only [h4]
  have hsq_l : (Real.log (2 * (X : ℝ))) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
    calc _ ≤ (2 * Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ hlog2X_nn hlog2X 2
      _ = 4 * (Real.log (X : ℝ)) ^ 2 := by ring
  have h12' : 12 * (X : ℝ) ^ α ≤ (X : ℝ) ^ (3 * α) := by
    have hsp : (X : ℝ) ^ (2 * α) * (X : ℝ) ^ α = (X : ℝ) ^ (3 * α) := by
      rw [← Real.rpow_add hXpos]; ring_nf
    exact (mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hXpos.le _)).trans_eq hsp
  have hhi' : (X : ℝ) ^ (3 * α) ≤ (X : ℝ) ^ (1 - α) / 20 / 10000000000000 := by
    have hsp : (X : ℝ) ^ (1 - 4 * α) * (X : ℝ) ^ (3 * α) = (X : ℝ) ^ (1 - α) := by
      rw [← Real.rpow_add hXpos]; ring_nf
    have h := (mul_le_mul_of_nonneg_right hhi (Real.rpow_nonneg hXpos.le (3 * α))).trans_eq hsp
    linarith only [h]
  have hka : 0 < κ * α := by positivity
  have h1l : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith only [hlog2]
  have hpart1 : 2 * (256 * Real.sqrt (2 * (X : ℝ))) * (X : ℝ) ^ α * (1 + Real.log (X : ℝ)) ≤
      (κ * α / 200) * (X : ℝ) := by
    have hsq2 : Real.sqrt (2 * (X : ℝ)) ≤ 1.5 * Real.sqrt (X : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 2 ≤ 1.5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith only [this, Real.sqrt_nonneg (X : ℝ)]
    have hsp : (X : ℝ) ^ (1 / 2 - α) * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ α) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; ring_nf; norm_num
    simp only [pow_one] at hterm1
    have hbd := (mul_le_mul_of_nonneg_right hterm1
      (mul_nonneg (Real.rpow_nonneg hXpos.le (1 / 2 : ℝ)) (Real.rpow_nonneg hXpos.le α))).trans_eq hsp
    have hbd2 := mul_le_mul_of_nonneg_left hbd (show 0 ≤ κ * α / 200 by positivity)
    have heq : (κ * α / 200) * ((320000 / (κ * α)) * Real.log (X : ℝ) *
        ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ α)) =
        1600 * Real.sqrt (X : ℝ) * (X : ℝ) ^ α * Real.log (X : ℝ) := by
      rw [Real.sqrt_eq_rpow]; field_simp [hka.ne']; ring
    have hnn : 0 ≤ Real.sqrt (X : ℝ) * (X : ℝ) ^ α * Real.log (X : ℝ) := by positivity
    calc 2 * (256 * Real.sqrt (2 * (X : ℝ))) * (X : ℝ) ^ α * (1 + Real.log (X : ℝ))
        ≤ 2 * (256 * (1.5 * Real.sqrt (X : ℝ))) * (X : ℝ) ^ α * (2 * Real.log (X : ℝ)) := by
            gcongr
      _ = 1536 * (Real.sqrt (X : ℝ) * (X : ℝ) ^ α * Real.log (X : ℝ)) := by ring
      _ ≤ 1600 * Real.sqrt (X : ℝ) * (X : ℝ) ^ α * Real.log (X : ℝ) := by linarith only [hnn]
      _ ≤ (κ * α / 200) * (X : ℝ) := by linarith only [hbd2, heq]
  have hpart2 : 2 * (640 * (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ))) ^ 2 /
      ((X : ℝ) ^ (3 * α) / 6)) * (X : ℝ) ^ α * (1 + Real.log (X : ℝ)) ≤
      (κ * α / 200) * (X : ℝ) := by
    have hX3a : 0 < (X : ℝ) ^ (3 * α) := Real.rpow_pos_of_pos hXpos _
    have hX2a : (X : ℝ) ^ (3 * α) = (X : ℝ) ^ (2 * α) * (X : ℝ) ^ α := by
      rw [← Real.rpow_add hXpos]; ring_nf
    have hrat : (X : ℝ) ^ α / (X : ℝ) ^ (3 * α) = 1 / (X : ℝ) ^ (2 * α) := by
      rw [hX2a]; field_simp [(Real.rpow_pos_of_pos hXpos α).ne',
        (Real.rpow_pos_of_pos hXpos (2 * α)).ne']
    have hbd : 160000 * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (2 * α) ≤ κ * α / 200 := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hXpos (2 * α))]
      have h := mul_le_mul_of_nonneg_left hterm2 (show 0 ≤ κ * α / 200 by positivity)
      have heq : (κ * α / 200) * ((32000000 / (κ * α)) * (Real.log (X : ℝ)) ^ 3) =
          160000 * (Real.log (X : ℝ)) ^ 3 := by field_simp [hka.ne']; ring
      linarith only [h, heq]
    calc 2 * (640 * (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ))) ^ 2 / ((X : ℝ) ^ (3 * α) / 6)) *
            (X : ℝ) ^ α * (1 + Real.log (X : ℝ))
        ≤ 2 * (640 * (2 * (X : ℝ)) * (4 * (Real.log (X : ℝ)) ^ 2) / ((X : ℝ) ^ (3 * α) / 6)) *
            (X : ℝ) ^ α * (2 * Real.log (X : ℝ)) := by gcongr
      _ = 122880 * (Real.log (X : ℝ)) ^ 3 * ((X : ℝ) ^ α / (X : ℝ) ^ (3 * α)) * (X : ℝ) := by
            field_simp [hX3a.ne']; ring
      _ = (122880 * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (2 * α)) * (X : ℝ) := by
            rw [hrat]; ring
      _ ≤ (160000 * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (2 * α)) * (X : ℝ) := by
            gcongr; norm_num
      _ ≤ (κ * α / 200) * (X : ℝ) := mul_le_mul_of_nonneg_right hbd hXpos.le
  have hdist : 2 * (256 * Real.sqrt (2 * (X : ℝ)) +
        640 * (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ))) ^ 2 / ((X : ℝ) ^ (3 * α) / 6)) *
        (X : ℝ) ^ α * (1 + Real.log (X : ℝ)) =
      2 * (256 * Real.sqrt (2 * (X : ℝ))) * (X : ℝ) ^ α * (1 + Real.log (X : ℝ)) +
      2 * (640 * (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ))) ^ 2 / ((X : ℝ) ^ (3 * α) / 6)) *
        (X : ℝ) ^ α * (1 + Real.log (X : ℝ)) := by ring
  refine ⟨by linarith only [hA], h2, h12',
    by linarith only [hl4, show 0 < 24 * (Real.log (X : ℝ)) ^ 4 by positivity],
    by linarith only [hl2, hsq_l], hhi', by linarith only [hdist, hpart1, hpart2]⟩

private lemma ev_7c_9 {κ α : ℝ} (hκ : 0 < κ) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 200)
    (X_dy : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      (Real.log (X : ℝ)) ^ 3 < (X : ℝ) ^ (5 * α) ∧
      (X_dy : ℝ) ≤ (X : ℝ) ^ (4 * α) ∧
      4 * ((Real.log (X : ℝ)) ^ 3 + (X : ℝ) ^ (3 * α)) * Real.log (X : ℝ) ≤ (X : ℝ) ^ (4 * α) ∧
      (X : ℝ) ^ (4 * α) < (X : ℝ) ^ (5 * α) ∧
      500 * (X : ℝ) ^ (6 * α) ≤ (X : ℝ) ^ (8 / 100 : ℝ) ∧
      (3 : ℝ) ≤ (X : ℝ) ^ (8 / 100 : ℝ) ∧
      40 * (X : ℝ) ^ (92 / 100 : ℝ) / Real.log (X : ℝ) ≤ (κ * α / 100) * (X : ℝ) := by
  filter_upwards [
    eventually_mul_log_pow_le_rpow 2 3 (by positivity : 0 < 5 * α),
    eventually_const_le_rpow (X_dy : ℝ) (by positivity : 0 < 4 * α),
    eventually_mul_log_pow_le_rpow 8 4 (by positivity : 0 < 4 * α),
    eventually_mul_log_pow_le_rpow 8 1 (by positivity : 0 < α),
    eventually_const_lt_rpow 1 hα_pos,
    eventually_const_le_rpow 500 (by linarith : 0 < 8 / 100 - 6 * α),
    eventually_const_le_rpow 3 (by norm_num : (0 : ℝ) < 8 / 100),
    eventually_const_le_rpow (4000 / (κ * α)) (by norm_num : (0 : ℝ) < 8 / 100),
    eventually_const_le_log 1,
    eventually_ge_atTop (2 : ℕ)] with X hl3 hdy4 hl4_4 hl1 h1a h500 h3_8 hgal hlog1 hX2
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog1]
  have h4l : 4 * ((Real.log (X : ℝ)) ^ 3 + (X : ℝ) ^ (3 * α)) * Real.log (X : ℝ) ≤
      (X : ℝ) ^ (4 * α) := by
    have ht1 : 4 * (Real.log (X : ℝ)) ^ 4 ≤ (X : ℝ) ^ (4 * α) / 2 := by linarith only [hl4_4]
    have ht2 : 4 * (X : ℝ) ^ (3 * α) * Real.log (X : ℝ) ≤ (X : ℝ) ^ (4 * α) / 2 := by
      simp only [pow_one] at hl1
      have hsp : (X : ℝ) ^ α * (X : ℝ) ^ (3 * α) = (X : ℝ) ^ (4 * α) := by
        rw [← Real.rpow_add hXpos]; ring_nf
      have h := (mul_le_mul_of_nonneg_right hl1 (Real.rpow_nonneg hXpos.le (3 * α))).trans_eq hsp
      linarith only [h]
    have hexp : 4 * ((Real.log (X : ℝ)) ^ 3 + (X : ℝ) ^ (3 * α)) * Real.log (X : ℝ) =
        4 * (Real.log (X : ℝ)) ^ 4 + 4 * (X : ℝ) ^ (3 * α) * Real.log (X : ℝ) := by ring
    linarith only [hexp, ht1, ht2]
  have h4lt5 : (X : ℝ) ^ (4 * α) < (X : ℝ) ^ (5 * α) := by
    have hsp : (X : ℝ) ^ α * (X : ℝ) ^ (4 * α) = (X : ℝ) ^ (5 * α) := by
      rw [← Real.rpow_add hXpos]; ring_nf
    have hpos4 : 0 < (X : ℝ) ^ (4 * α) := Real.rpow_pos_of_pos hXpos _
    nlinarith only [h1a, hsp, hpos4]
  have h500' : 500 * (X : ℝ) ^ (6 * α) ≤ (X : ℝ) ^ (8 / 100 : ℝ) := by
    have hsp : (X : ℝ) ^ (8 / 100 - 6 * α) * (X : ℝ) ^ (6 * α) = (X : ℝ) ^ (8 / 100 : ℝ) := by
      rw [← Real.rpow_add hXpos]; ring_nf
    exact (mul_le_mul_of_nonneg_right h500 (Real.rpow_nonneg hXpos.le _)).trans_eq hsp
  have hgal' : 40 * (X : ℝ) ^ (92 / 100 : ℝ) / Real.log (X : ℝ) ≤ (κ * α / 100) * (X : ℝ) := by
    have h1 : 40 * (X : ℝ) ^ (92 / 100 : ℝ) / Real.log (X : ℝ) ≤
        40 * (X : ℝ) ^ (92 / 100 : ℝ) := div_le_self (by positivity) hlog1
    have hsp : (X : ℝ) ^ (8 / 100 : ℝ) * (X : ℝ) ^ (92 / 100 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have h2 := (mul_le_mul_of_nonneg_right hgal (Real.rpow_nonneg hXpos.le (92 / 100 : ℝ))).trans_eq hsp
    have hka : 0 < κ * α := by positivity
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ κ * α / 100 by positivity)
    have heq : (κ * α / 100) * ((4000 / (κ * α)) * (X : ℝ) ^ (92 / 100 : ℝ)) =
        40 * (X : ℝ) ^ (92 / 100 : ℝ) := by field_simp [hka.ne']; ring
    linarith only [h1, h3, heq]
  exact ⟨by linarith only [hl3, show 0 < (Real.log (X : ℝ)) ^ 3 by positivity],
    hdy4, h4l, h4lt5, h500', h3_8, hgal'⟩

/-- All large-`X` threshold inequalities hold eventually in `Filter.atTop`. -/
theorem eventually_largeXBounds {Cθ κ α : ℝ} (hCθ : 1 ≤ Cθ) (hκ : 0 < κ)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 200) (X_dy X_pi X_me Z₀ : ℕ) :
    ∀ᶠ X : ℕ in atTop, LargeXBounds Cθ κ α X_dy X_pi X_me Z₀ X := by
  filter_upwards [ev_basic hα_pos hα_le X_dy X_pi X_me Z₀,
    ev_coarse hCθ hκ hα_pos hα_le X_dy,
    ev_7a hκ hα_pos,
    ev_7b hκ hα_pos hα_le,
    ev_7c_9 hκ hα_pos hα_le X_dy] with X hb hc h7a h7b h7c
  exact {
    hX20 := hb.1, hXme := hb.2.1, hXdy := hb.2.2.1, hXpi := hb.2.2.2.1,
    h3_5a := hb.2.2.2.2.1, hZ0_le := hb.2.2.2.2.2.1, h4_half := hb.2.2.2.2.2.2.1,
    hlog_kap := hb.2.2.2.2.2.2.2.1, hpi_b := hb.2.2.2.2.2.2.2.2.1,
    h10_ap := hb.2.2.2.2.2.2.2.2.2,
    hrank_tail := hc.1, hC_log4 := hc.2.1, h20_dy := hc.2.2.1, hC_log2 := hc.2.2.2,
    hX20_big := h7a.1, hlog8 := h7a.2.1, hlog3_hi := h7a.2.2.1, h7a_err := h7a.2.2.2,
    hA7b_big := h7b.1, h2_3a := h7b.2.1, h12_a3a := h7b.2.2.1, hl4_3a := h7b.2.2.2.1,
    hl2_3a := h7b.2.2.2.2.1, h3a_hi := h7b.2.2.2.2.2.1, h7b_err := h7b.2.2.2.2.2.2,
    hl3_5a := h7c.1, hdy_4a := h7c.2.1, h4l_4a := h7c.2.2.1, h4lt5 := h7c.2.2.2.1,
    h500_6a := h7c.2.2.2.2.1, h3_8 := h7c.2.2.2.2.2.1, hgal_err := h7c.2.2.2.2.2.2
  }

end Conjectures.Erdos.P374Aux
