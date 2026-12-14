import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassSiegelWalfiszRiesz
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeDiscrepancy

/-!
# Module 69b: Unconditional Siegel-Walfisz Quantitative Prime Ideal Theorem

Applies twice finite-differencing and Abel summation to `rayRiesz2_siegel_walfisz`
from `CubicRayClassSiegelWalfiszRiesz` to establish all four fields of
`QuantPITBoundsSW` unconditionally:
- `cubicTheta_quant_sw`
- `rayTheta_quant_sw`
- `rayPi_nontrivial_sw`
- `rayPi_short_trivial_sw`
- `quantPITBoundsSW_unconditional : QuantPITBoundsSW`
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators MeasureTheory
open scoped Classical Real FourierTransform

noncomputable section

/-! ### 1. Elementary Helpers -/

private lemma riesz2_kernel_fwd_diff_ge_sw (t : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (if 0 ≤ t then Δ ^ 2 else 0) ≤
      (1 / 2) * (max (t + 2 * Δ) 0) ^ 2 - 2 * ((1 / 2) * (max (t + Δ) 0) ^ 2) +
        (1 / 2) * (max t 0) ^ 2 := by
  by_cases h0 : 0 ≤ t
  · simp only [h0, ↓reduceIte, max_eq_left h0, max_eq_left (by linarith : 0 ≤ t + Δ),
      max_eq_left (by linarith : 0 ≤ t + 2 * Δ)]
    linarith
  · simp only [h0, ↓reduceIte, max_eq_right (le_of_not_ge h0)]
    by_cases h1 : 0 ≤ t + Δ
    · rw [max_eq_left h1, max_eq_left (by linarith : 0 ≤ t + 2 * Δ)]
      nlinarith
    · rw [max_eq_right (le_of_not_ge h1)]
      by_cases h2 : 0 ≤ t + 2 * Δ
      · rw [max_eq_left h2]; nlinarith
      · rw [max_eq_right (le_of_not_ge h2)]; norm_num

private lemma riesz2_kernel_bwd_diff_le_sw (t : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (1 / 2) * (max t 0) ^ 2 - 2 * ((1 / 2) * (max (t - Δ) 0) ^ 2) +
      (1 / 2) * (max (t - 2 * Δ) 0) ^ 2 ≤
      if 0 ≤ t then Δ ^ 2 else 0 := by
  by_cases h0 : 0 ≤ t
  · simp only [h0, ↓reduceIte, max_eq_left h0]
    by_cases h1 : 0 ≤ t - Δ
    · rw [max_eq_left h1]
      by_cases h2 : 0 ≤ t - 2 * Δ
      · rw [max_eq_left h2]; linarith
      · rw [max_eq_right (le_of_not_ge h2)]; nlinarith
    · rw [max_eq_right (le_of_not_ge h1), max_eq_right (by linarith : t - 2 * Δ ≤ 0)]
      nlinarith
  · simp only [h0, ↓reduceIte, max_eq_right (le_of_not_ge h0),
      max_eq_right (by linarith : t - Δ ≤ 0), max_eq_right (by linarith : t - 2 * Δ ≤ 0)]
    norm_num

private lemma riesz2_second_diff_sandwich_sw (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    {X Δ : ℝ} (hΔ : 0 < Δ) (hX : 2 * Δ ≤ X) :
    ((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * (X - (n : ℝ)) ^ 2) -
      2 * ((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊X - Δ⌋₊, a n * (X - Δ - (n : ℝ)) ^ 2) +
      ((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊X - 2 * Δ⌋₊, a n * (X - 2 * Δ - (n : ℝ)) ^ 2) ≤
      Δ ^ 2 * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) ∧
    Δ ^ 2 * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) ≤
      ((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊X + 2 * Δ⌋₊, a n * (X + 2 * Δ - (n : ℝ)) ^ 2) -
      2 * ((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊X + Δ⌋₊, a n * (X + Δ - (n : ℝ)) ^ 2) +
      ((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * (X - (n : ℝ)) ^ 2) := by
  have hrewrite : ∀ (Y : ℝ) (N : ℕ), 0 ≤ Y → ⌊Y⌋₊ ≤ N →
      (1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n * (Y - (n : ℝ)) ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, a n * ((1 / 2) * (max (Y - (n : ℝ)) 0) ^ 2) := by
    intro Y N hY hYN
    rw [Finset.mul_sum]
    have hsub : Finset.Icc 1 ⌊Y⌋₊ ⊆ Finset.Icc 1 N := fun n hn => by
      simp only [Finset.mem_Icc] at hn ⊢; exact ⟨hn.1, le_trans hn.2 hYN⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hle : (n : ℝ) ≤ Y := (Nat.le_floor_iff hY).mp (Finset.mem_Icc.mp hn).2
      rw [max_eq_left (by linarith)]; ring
    · intro n hn hnot
      have hgt : Y < (n : ℝ) := by
        by_contra hle; push_neg at hle
        exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Nat.le_floor_iff hY).mpr hle⟩)
      rw [max_eq_right (by linarith)]; ring
  constructor
  · set N : ℕ := ⌊X⌋₊
    rw [hrewrite X N (by linarith) le_rfl,
      hrewrite (X - Δ) N (by linarith) (Nat.floor_mono (by linarith)),
      hrewrite (X - 2 * Δ) N (by linarith) (Nat.floor_mono (by linarith)),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have hle : (n : ℝ) ≤ X := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hn).2
    have hkern := riesz2_kernel_bwd_diff_le_sw (X - (n : ℝ)) hΔ
    simp only [show 0 ≤ X - (n : ℝ) by linarith, ↓reduceIte] at hkern
    have hmul := mul_le_mul_of_nonneg_left hkern (ha n)
    have h1 : X - (n : ℝ) - Δ = X - Δ - (n : ℝ) := by ring
    have h2 : X - (n : ℝ) - 2 * Δ = X - 2 * Δ - (n : ℝ) := by ring
    rw [h1, h2] at hmul
    linarith
  · set N : ℕ := ⌊X + 2 * Δ⌋₊
    rw [hrewrite (X + 2 * Δ) N (by linarith) le_rfl,
      hrewrite (X + Δ) N (by linarith) (Nat.floor_mono (by linarith)),
      hrewrite X N (by linarith) (Nat.floor_mono (by linarith)),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hS_rew : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Δ ^ 2 * a n =
        ∑ n ∈ Finset.Icc 1 N, a n * (if 0 ≤ X - (n : ℝ) then Δ ^ 2 else 0) := by
      have hsub : Finset.Icc 1 ⌊X⌋₊ ⊆ Finset.Icc 1 N := fun n hn => by
        simp only [Finset.mem_Icc] at hn ⊢
        exact ⟨hn.1, le_trans hn.2 (Nat.floor_mono (by linarith))⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hle : (n : ℝ) ≤ X := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hn).2
        simp [show 0 ≤ X - (n : ℝ) by linarith, mul_comm]
      · intro n hn hnot
        have hgt : X < (n : ℝ) := by
          by_contra hle; push_neg at hle
          exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Nat.le_floor_iff (by linarith)).mpr hle⟩)
        simp [show ¬ (0 ≤ X - (n : ℝ)) by linarith]
    rw [hS_rew]
    refine Finset.sum_le_sum fun n _ => ?_
    have hkern := riesz2_kernel_fwd_diff_ge_sw (X - (n : ℝ)) hΔ
    have hmul := mul_le_mul_of_nonneg_left hkern (ha n)
    have h1 : X - (n : ℝ) + Δ = X + Δ - (n : ℝ) := by ring
    have h2 : X - (n : ℝ) + 2 * Δ = X + 2 * Δ - (n : ℝ) := by ring
    rw [h1, h2] at hmul
    linarith

private lemma abel_summation_Icc_sw (S w : ℕ → ℂ) {K N : ℕ} (hKN : K < N) :
    (∑ n ∈ Finset.Icc (K + 1) N, (S n - S (n - 1)) * w n) =
      S N * w N - S K * w (K + 1) +
        ∑ n ∈ Finset.Icc (K + 1) (N - 1), S n * (w n - w (n + 1)) := by
  induction N, hKN using Nat.le_induction with
  | base =>
    have h1 : Finset.Icc (K + 1) (K + 1) = {K + 1} := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    have h2 : Finset.Icc (K + 1) K = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, h1, h2, Finset.sum_singleton,
      Finset.sum_empty, add_zero]; ring
  | succ m hm ih =>
    have hIcc1 : Finset.Icc (K + 1) (m + 1) = insert (m + 1) (Finset.Icc (K + 1) m) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : m + 1 ∉ Finset.Icc (K + 1) m := by simp
    have hIcc2 : Finset.Icc (K + 1) m = insert m (Finset.Icc (K + 1) (m - 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : m ∉ Finset.Icc (K + 1) (m - 1) := by simp; omega
    rw [hIcc1, Finset.sum_insert hnot1, ih, Nat.add_sub_cancel, hIcc2, Finset.sum_insert hnot2]
    ring

private lemma one_le_pow_mul_div_log_pow (B : ℕ) {X : ℝ} (hX : 1 < X) :
    (1 : ℝ) ≤ ((B + 1 : ℕ) : ℝ) ^ B * X / (Real.log X) ^ B := by
  have hX_pos : 0 < X := by linarith
  have hL_pos : 0 < Real.log X := Real.log_pos hX
  set m : ℝ := ((B + 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := by positivity
  have hm_ge : (B : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast Nat.le_succ B
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / m))
  rw [Real.log_rpow hX_pos] at hlog
  have hL_le : Real.log X ≤ m * X ^ (1 / m) := by
    have h1 : Real.log X / m ≤ X ^ (1 / m) := by
      have : 1 / m * Real.log X = Real.log X / m := by ring
      linarith
    rw [mul_comm]; exact (div_le_iff₀ hm_pos).mp h1
  have hpow : (Real.log X) ^ B ≤ m ^ B * X := by
    have hexp_le : (B : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr hm_ge
    calc (Real.log X) ^ B
        ≤ (m * X ^ (1 / m)) ^ B := pow_le_pow_left₀ hL_pos.le hL_le B
      _ = m ^ B * (X ^ (1 / m)) ^ B := mul_pow m (X ^ (1 / m)) B
      _ = m ^ B * X ^ ((1 / m) * (B : ℝ)) := by
            rw [← Real.rpow_natCast (X ^ (1 / m)) B, ← Real.rpow_mul hX_pos.le]
      _ = m ^ B * X ^ ((B : ℝ) / m) := by ring_nf
      _ ≤ m ^ B * X ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX.le hexp_le) (by positivity)
      _ = m ^ B * X := by rw [Real.rpow_one]
  exact (one_le_div (pow_pos hL_pos B)).mpr hpow

private lemma log_pow_le_const_mul_sqrt (B : ℕ) {X : ℝ} (hX : 1 < X) :
    (Real.log X) ^ B ≤ (2 * ((B + 1 : ℕ) : ℝ)) ^ B * Real.sqrt X := by
  have hX_pos : 0 < X := by linarith
  have hL_pos : 0 < Real.log X := Real.log_pos hX
  set m : ℝ := 2 * ((B + 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := by positivity
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / m))
  rw [Real.log_rpow hX_pos] at hlog
  have hL_le : Real.log X ≤ m * X ^ (1 / m) := by
    have h1 : Real.log X / m ≤ X ^ (1 / m) := by
      have : 1 / m * Real.log X = Real.log X / m := by ring
      linarith
    rw [mul_comm]; exact (div_le_iff₀ hm_pos).mp h1
  have hexp_le : (B : ℝ) / m ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    have hB_le : (B : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ B
    dsimp only [m]; linarith
  calc (Real.log X) ^ B
      ≤ (m * X ^ (1 / m)) ^ B := pow_le_pow_left₀ hL_pos.le hL_le B
    _ = m ^ B * (X ^ (1 / m)) ^ B := mul_pow m (X ^ (1 / m)) B
    _ = m ^ B * X ^ ((1 / m) * (B : ℝ)) := by
          rw [← Real.rpow_natCast (X ^ (1 / m)) B, ← Real.rpow_mul hX_pos.le]
    _ = m ^ B * X ^ ((B : ℝ) / m) := by ring_nf
    _ ≤ m ^ B * X ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX.le hexp_le) (by positivity)
    _ = m ^ B * Real.sqrt X := by rw [← Real.sqrt_eq_rpow]

private lemma log_shift_pow_ge_half (B : ℕ) {X Y : ℝ}
    (hX_pos : 0 < X) (hL_ge : (8 * (3 * B + 8) : ℝ) ≤ Real.log X)
    (hY_lo : X - 2 * (X / (Real.log X) ^ (B + 2)) ≤ Y) :
    (1 - 1 / (2 * (3 * B + 8 : ℝ))) * Real.log X ≤ Real.log Y ∧
    (1 / 2 : ℝ) * (Real.log X) ^ (3 * B + 8) ≤ (Real.log Y) ^ (3 * B + 8) := by
  set L : ℝ := Real.log X
  set K_e : ℕ := 3 * B + 8
  have hKe_ge8 : (8 : ℝ) ≤ (K_e : ℝ) := by exact_mod_cast (show 8 ≤ 3 * B + 8 by omega)
  have hL_ge64 : (64 : ℝ) ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hL2_le : L ^ 2 ≤ L ^ (B + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2Δ_le : 2 * (X / L ^ (B + 2)) ≤ X / 2 := by
    rw [show 2 * (X / L ^ (B + 2)) = X * (2 / L ^ (B + 2)) by ring]
    have h4 : (4 : ℝ) ≤ L ^ (B + 2) := by nlinarith
    have hdiv : 2 / L ^ (B + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hY_ge_half : X / 2 ≤ Y := by linarith
  have hY_pos : 0 < Y := by linarith
  have hXY_sub : X / Y - 1 ≤ 4 / L ^ 2 := by
    have h1 : X - Y ≤ 2 * (X / L ^ (B + 2)) := by linarith
    have h2 : X / Y - 1 = (X - Y) / Y := by field_simp [hY_pos.ne']
    rw [h2]
    calc (X - Y) / Y ≤ (2 * (X / L ^ (B + 2))) / (X / 2) :=
          div_le_div₀ (by positivity) h1 (by positivity) hY_ge_half
      _ = 4 / L ^ (B + 2) := by field_simp [hX_pos.ne', (show L ^ (B + 2) ≠ 0 by positivity)]; ring
      _ ≤ 4 / L ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hL2_le
  have hlogY_lo : L - 4 / L ^ 2 ≤ Real.log Y := by
    have hinv : Real.log (X / Y) ≤ X / Y - 1 := Real.log_le_sub_one_of_pos (div_pos hX_pos hY_pos)
    have hneg : Real.log (Y / X) = -Real.log (X / Y) := by rw [← Real.log_inv, inv_div]
    rw [Real.log_div hY_pos.ne' hX_pos.ne'] at hneg
    linarith
  have h4L2_le : 4 / L ^ 2 ≤ L / (2 * (K_e : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hKe_le_L : 8 * (K_e : ℝ) ≤ L := by exact_mod_cast hL_ge
    have hL2_ge1 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    nlinarith
  have hstep1 : (1 - 1 / (2 * (K_e : ℝ))) * L ≤ Real.log Y := by
    have heq : (1 - 1 / (2 * (K_e : ℝ))) * L = L - L / (2 * (K_e : ℝ)) := by ring
    linarith
  have hKe_cast : (K_e : ℝ) = (3 * B + 8 : ℝ) := by dsimp only [K_e]; push_cast; ring
  have hstep1' : (1 - 1 / (2 * (3 * B + 8 : ℝ))) * L ≤ Real.log Y := by rwa [← hKe_cast]
  refine ⟨hstep1', ?_⟩
  have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (K_e : ℝ))) ^ K_e := by
    have hge : (-2 : ℝ) ≤ -(1 / (2 * (K_e : ℝ))) := by
      have : 1 / (2 * (K_e : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have hb := one_add_mul_le_pow hge K_e
    have h1 : (1 : ℝ) + -(1 / (2 * (K_e : ℝ))) = 1 - 1 / (2 * (K_e : ℝ)) := by ring
    have h2 : (K_e : ℝ) * -(1 / (2 * (K_e : ℝ))) = -(1 / 2) := by
      field_simp [(show (K_e : ℝ) ≠ 0 by linarith)]
    rw [h1, h2] at hb; linarith
  have h1m_nn : 0 ≤ 1 - 1 / (2 * (K_e : ℝ)) := by
    have : 1 / (2 * (K_e : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  calc (1 / 2 : ℝ) * L ^ K_e
      ≤ (1 - 1 / (2 * (K_e : ℝ))) ^ K_e * L ^ K_e :=
        mul_le_mul_of_nonneg_right hbern (by positivity)
    _ = ((1 - 1 / (2 * (K_e : ℝ))) * L) ^ K_e := (mul_pow _ L K_e).symm
    _ ≤ (Real.log Y) ^ K_e := pow_le_pow_left₀ (mul_nonneg h1m_nn hL_pos.le) hstep1 K_e

/-! ### 2. Arbitrary-Power Quantitative PIT for `cubicTheta` -/

/-- Unconditional arbitrary-power quantitative PIT for `cubicTheta X`:
    for every `B : ℕ`, `|cubicTheta X - X| ≤ C * X / (Real.log X) ^ B`. -/
theorem cubicTheta_quant_sw (B : ℕ) :
    ∃ (C X₁ : ℝ), 0 < C ∧ 16 ≤ X₁ ∧
      ∀ X : ℝ, X₁ ≤ X → |cubicTheta X - X| ≤ C * X / (Real.log X) ^ B := by
  obtain ⟨C_R, X₀, hCR_pos, hX0_ge16, hR⟩ := rayRiesz2_siegel_walfisz 0 B
  set X₁ : ℝ := max (2 * X₀) (Real.exp (8 * (3 * B + 8 : ℝ)))
  set C_th : ℝ := ((B + 1 : ℕ) : ℝ) ^ B + 16 * C_R + 2
  refine ⟨C_th, X₁, by positivity,
    by linarith [le_max_left (2 * X₀) (Real.exp (8 * (3 * B + 8 : ℝ)))],
    fun X hX => ?_⟩
  have hX_ge2X0 : 2 * X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hL_ge : (8 * (3 * B + 8 : ℝ)) ≤ Real.log X := by
    rw [← Real.log_exp (8 * (3 * B + 8 : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hX)
  set L : ℝ := Real.log X
  have hL_ge64 : (64 : ℝ) ≤ L := by
    have : (8 : ℝ) ≤ (3 * B + 8 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) B]
    linarith
  have hL_pos : 0 < L := by linarith
  have hX_pos : 0 < X := by linarith
  set Δ : ℝ := X / L ^ (B + 2)
  have hΔ_pos : 0 < Δ := by positivity
  have h2Δ_le : 2 * Δ ≤ X / 4 := by
    dsimp only [Δ]; rw [show 2 * (X / L ^ (B + 2)) = X * (2 / L ^ (B + 2)) by ring]
    have hL2 : (8 : ℝ) ≤ L ^ (B + 2) := by
      have h1 : (8 : ℝ) ≤ L ^ 2 := by nlinarith
      exact h1.trans (pow_le_pow_right₀ (by linarith) (by omega))
    have : 2 / L ^ (B + 2) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hR_real : ∀ Y : ℝ,
      (1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ)) * (Y - (n : ℝ)) ^ 2 =
      (rayRiesz2 (RayChar.trivial 1) 0 0 Y).re := by
    intro Y; unfold rayRiesz2
    have hrc : ∀ n : ℕ, rayPrimeCoeff (RayChar.trivial 1) 0 0 n = (primeIdealNormCount n : ℂ) := by
      intro n; unfold rayPrimeCoeff primeIdealNormCount
      have h1 : ∀ p ∈ primeIdealNormFinset n, rayGrossenchar (RayChar.trivial 1) 0 0 p = 1 := by
        intro p hp
        simp only [primeIdealNormFinset, Finset.mem_filter] at hp
        have hp0 : p ≠ 0 := hp.2.ne_zero
        simp [rayGrossenchar, RayChar.trivial, thetaOf, deltaOf, grossencharReal, hp0]
        intro h; norm_num at h
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hrc]
    have hcast : (1 / 2 : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        (primeIdealNormCount n : ℂ) * (Real.log (n : ℝ) : ℂ) * (((Y - (n : ℝ)) : ℝ) : ℂ) ^ 2 =
        (((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ)) * (Y - (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
      push_cast; simp [mul_assoc]
    rw [hcast, Complex.ofReal_re]
  have ha_nn : ∀ n : ℕ, 0 ≤ (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) := fun n => by
    by_cases hn0 : n = 0
    · subst hn0; simp [primeIdealNormCount_zero]
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  have hsand := riesz2_second_diff_sandwich_sw (X := X)
    (fun n => (primeIdealNormCount n : ℝ) * Real.log (n : ℝ)) ha_nn hΔ_pos (by linarith)
  simp_rw [hR_real] at hsand
  have hS_eq : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (primeIdealNormCount n : ℝ) * Real.log (n : ℝ)) = cubicTheta X := rfl
  rw [hS_eq] at hsand
  have hf_err : ∀ Y : ℝ, X - 2 * Δ ≤ Y → Y ≤ X + 2 * Δ →
      |(rayRiesz2 (RayChar.trivial 1) 0 0 Y).re - (Y - 1) ^ 3 / 6| ≤
        4 * C_R * X ^ 3 / L ^ (3 * B + 8) := by
    intro Y hY_lo hY_hi
    have hY_geX0 : X₀ ≤ Y := by linarith
    have hnot : ¬ ((RayChar.trivial 1).isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by
      simp [RayChar.isNontrivial, RayChar.trivial]
    have h1 := hR (M := 1) le_rfl (RayChar.trivial 1) 0 0 Y hY_geX0
      (by simp) (by simp) (by simp)
    simp only [hnot, ↓reduceIte] at h1
    have hre : |(rayRiesz2 (RayChar.trivial 1) 0 0 Y).re - (Y - 1) ^ 3 / 6| ≤
        ‖rayRiesz2 (RayChar.trivial 1) 0 0 Y - (((Y - 1) ^ 3 / 6 : ℝ) : ℂ)‖ := by
      have h := Complex.abs_re_le_norm (rayRiesz2 (RayChar.trivial 1) 0 0 Y - (((Y - 1) ^ 3 / 6 : ℝ) : ℂ))
      rwa [Complex.sub_re, Complex.ofReal_re] at h
    have hY3 : Y ^ 3 ≤ 2 * X ^ 3 := by
      have hle : Y ≤ (5 / 4) * X := by linarith
      calc Y ^ 3 ≤ ((5 / 4) * X) ^ 3 := pow_le_pow_left₀ (by linarith) hle 3
        _ = (125 / 64) * X ^ 3 := by ring
        _ ≤ 2 * X ^ 3 := by nlinarith [pow_pos hX_pos 3]
    have hpow := (log_shift_pow_ge_half B hX_pos hL_ge hY_lo).2
    calc |(rayRiesz2 (RayChar.trivial 1) 0 0 Y).re - (Y - 1) ^ 3 / 6|
        ≤ C_R * Y ^ 3 / (Real.log Y) ^ (3 * B + 8) := hre.trans h1
      _ ≤ C_R * (2 * X ^ 3) / ((1 / 2) * L ^ (3 * B + 8)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hY3 hCR_pos.le) (by positivity) hpow
      _ = 4 * C_R * X ^ 3 / L ^ (3 * B + 8) := by ring
  have he0 := hf_err X (by linarith) (by linarith)
  have he1 := hf_err (X + Δ) (by linarith) (by linarith)
  have he2 := hf_err (X + 2 * Δ) (by linarith) le_rfl
  have hem1 := hf_err (X - Δ) (by linarith) (by linarith)
  have hem2 := hf_err (X - 2 * Δ) le_rfl (by linarith)
  have hpoly_fwd : ((X + 2 * Δ - 1) ^ 3 / 6) - 2 * ((X + Δ - 1) ^ 3 / 6) + ((X - 1) ^ 3 / 6) =
      Δ ^ 2 * (X - 1 + Δ) := by ring
  have hpoly_bwd : ((X - 1) ^ 3 / 6) - 2 * ((X - Δ - 1) ^ 3 / 6) + ((X - 2 * Δ - 1) ^ 3 / 6) =
      Δ ^ 2 * (X - 1 - Δ) := by ring
  have h4err : 4 * (4 * C_R * X ^ 3 / L ^ (3 * B + 8)) = 16 * C_R * X ^ 3 / L ^ (3 * B + 8) := by ring
  have hupper : Δ ^ 2 * cubicTheta X ≤ Δ ^ 2 * (X - 1 + Δ) + 16 * C_R * X ^ 3 / L ^ (3 * B + 8) := by
    linarith [hsand.2, (abs_le.mp he2).2, (abs_le.mp he1).1, (abs_le.mp he0).2, hpoly_fwd, h4err]
  have hlower : Δ ^ 2 * (X - 1 - Δ) - 16 * C_R * X ^ 3 / L ^ (3 * B + 8) ≤ Δ ^ 2 * cubicTheta X := by
    linarith [hsand.1, (abs_le.mp he0).1, (abs_le.mp hem1).2, (abs_le.mp hem2).1, hpoly_bwd, h4err]
  have hdiv_err : (16 * C_R * X ^ 3 / L ^ (3 * B + 8)) / Δ ^ 2 = 16 * C_R * X / L ^ (B + 4) := by
    dsimp only [Δ]
    have hpow_eq : L ^ (3 * B + 8) = L ^ (B + 4) * (L ^ (B + 2)) ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hpow_eq]; field_simp [hX_pos.ne', hL_pos.ne']
  have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_pos hΔ_pos
  have hup2 : cubicTheta X - X ≤ Δ + 16 * C_R * X / L ^ (B + 4) := by
    have hmul_sub : Δ ^ 2 * (cubicTheta X - X) = Δ ^ 2 * cubicTheta X - Δ ^ 2 * X := by ring
    have hexp : Δ ^ 2 * (X - 1 + Δ) - Δ ^ 2 * X = Δ ^ 2 * (Δ - 1) := by ring
    have h1 := (le_div_iff₀' hΔ2_pos).mpr (by
      linarith : Δ ^ 2 * (cubicTheta X - X) ≤ Δ ^ 2 * (Δ - 1) + 16 * C_R * X ^ 3 / L ^ (3 * B + 8))
    have h2 : (Δ ^ 2 * (Δ - 1) + 16 * C_R * X ^ 3 / L ^ (3 * B + 8)) / Δ ^ 2 =
        Δ - 1 + 16 * C_R * X / L ^ (B + 4) := by
      rw [add_div, mul_div_cancel_left₀ _ hΔ2_pos.ne', hdiv_err]
    linarith
  have hlo2 : -(1 + Δ + 16 * C_R * X / L ^ (B + 4)) ≤ cubicTheta X - X := by
    have hmul_sub : Δ ^ 2 * (cubicTheta X - X) = Δ ^ 2 * cubicTheta X - Δ ^ 2 * X := by ring
    have hexp : Δ ^ 2 * (X - 1 - Δ) - Δ ^ 2 * X = Δ ^ 2 * (-1 - Δ) := by ring
    have h1 := (div_le_iff₀' hΔ2_pos).mpr (by
      linarith : Δ ^ 2 * (-1 - Δ) - 16 * C_R * X ^ 3 / L ^ (3 * B + 8) ≤ Δ ^ 2 * (cubicTheta X - X))
    have h2 : (Δ ^ 2 * (-1 - Δ) - 16 * C_R * X ^ 3 / L ^ (3 * B + 8)) / Δ ^ 2 =
        -1 - Δ - 16 * C_R * X / L ^ (B + 4) := by
      rw [sub_div, mul_div_cancel_left₀ _ hΔ2_pos.ne', hdiv_err]
    linarith
  have h1_le : (1 : ℝ) ≤ ((B + 1 : ℕ) : ℝ) ^ B * X / L ^ B :=
    one_le_pow_mul_div_log_pow B (by linarith)
  have hΔ_le : Δ ≤ X / L ^ B :=
    div_le_div_of_nonneg_left hX_pos.le (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have h16_le : 16 * C_R * X / L ^ (B + 4) ≤ 16 * C_R * X / L ^ B :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have hcomb : ((B + 1 : ℕ) : ℝ) ^ B * X / L ^ B + X / L ^ B + 16 * C_R * X / L ^ B ≤
      C_th * X / L ^ B := by
    have hpos : 0 ≤ X / L ^ B := by positivity
    have heq : C_th * X / L ^ B =
        ((B + 1 : ℕ) : ℝ) ^ B * X / L ^ B + 16 * C_R * X / L ^ B + 2 * (X / L ^ B) := by
      dsimp only [C_th]; ring
    linarith
  rw [abs_le]; constructor <;> linarith

/-! ### 3. Siegel-Walfisz Uniform Quantitative PIT for `rayTheta` -/

set_option maxHeartbeats 800000 in
/-- **Siegel-Walfisz Uniform Quantitative PIT for `rayTheta`**:
    For arbitrary `A B : ℕ`, uniformly over `1 ≤ M ≤ (log X)^A`, `χ : RayChar M`,
    and `|j|, |k| ≤ (log X)^A`. -/
theorem rayTheta_quant_sw (A B : ℕ) :
    ∃ (C X₁ : ℝ), 0 < C ∧ 16 ≤ X₁ ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (j k : ℤ) (X : ℝ),
        X₁ ≤ X → (M : ℝ) ≤ (Real.log X) ^ A → (|j| : ℝ) ≤ (Real.log X) ^ A →
        (|k| : ℝ) ≤ (Real.log X) ^ A →
        ‖rayTheta χ j k X - (if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then 0 else (X : ℂ))‖ ≤
          C * X / (Real.log X) ^ B := by
  obtain ⟨C_R, X₀, hCR_pos, hX0_ge16, hR⟩ := rayRiesz2_siegel_walfisz (A + 1) B
  obtain ⟨C_R1, X₀1, hCR1_pos, hX01_ge16, hR1⟩ := rayRiesz2_siegel_walfisz 0 B
  obtain ⟨C_th, X_th, hCth_pos, hXth_ge16, hth⟩ := cubicTheta_quant_sw B
  set L_min : ℝ := max (8 * (3 * B + 8 : ℝ)) ((2 : ℝ) ^ (A + 1))
  set X₁ : ℝ := max (max (2 * X₀) (2 * X₀1)) (max X_th (Real.exp L_min))
  set C_big : ℝ := 2 * (C_th + 2 * ((B + 1 : ℕ) : ℝ) ^ B + 32 * (C_R + C_R1) + 4)
  refine ⟨C_big, X₁, by positivity,
    le_trans hXth_ge16 (le_trans (le_max_left _ _) (le_max_right _ _)),
    fun {M} hM χ j k X hX hM_le hj hk => ?_⟩
  have hX_ge2X0 : 2 * X₀ ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hX_ge2X01 : 2 * X₀1 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hX_ge_th : X_th ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hL_ge_min : L_min ≤ Real.log X := by
    rw [← Real.log_exp L_min]
    exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
  set L : ℝ := Real.log X
  have hL_ge_8K : (8 * (3 * B + 8 : ℝ)) ≤ L := le_trans (le_max_left _ _) hL_ge_min
  have hL_ge_2A : (2 : ℝ) ^ (A + 1) ≤ L := le_trans (le_max_right _ _) hL_ge_min
  have hL_ge64 : (64 : ℝ) ≤ L := by
    have : (8 : ℝ) ≤ (3 * B + 8 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) B]
    linarith
  have hL_pos : 0 < L := by linarith
  have hX_pos : 0 < X := by linarith
  set Δ : ℝ := X / L ^ (B + 2)
  have hΔ_pos : 0 < Δ := by positivity
  have h2Δ_le : 2 * Δ ≤ X / 4 := by
    dsimp only [Δ]; rw [show 2 * (X / L ^ (B + 2)) = X * (2 / L ^ (B + 2)) by ring]
    have hL2 : (8 : ℝ) ≤ L ^ (B + 2) := by
      have h1 : (8 : ℝ) ≤ L ^ 2 := by nlinarith
      exact h1.trans (pow_le_pow_right₀ (by linarith) (by omega))
    have : 2 / L ^ (B + 2) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hMjk_Y : ∀ Y : ℝ, X - 2 * Δ ≤ Y →
      (M : ℝ) ≤ (Real.log Y) ^ (A + 1) ∧ (|j| : ℝ) ≤ (Real.log Y) ^ (A + 1) ∧
      (|k| : ℝ) ≤ (Real.log Y) ^ (A + 1) := by
    intro Y hY_lo
    have hlogY_ge : (1 / 2) * L ≤ Real.log Y := by
      have h1 := (log_shift_pow_ge_half B hX_pos hL_ge_8K hY_lo).1
      have h2 : (1 / 2 : ℝ) ≤ 1 - 1 / (2 * (3 * B + 8 : ℝ)) := by
        have hK : (8 : ℝ) ≤ (3 * B + 8 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) B]
        have : 1 / (2 * (3 * B + 8 : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      nlinarith
    have hLA_le : L ^ A ≤ (Real.log Y) ^ (A + 1) := by
      have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (A + 1) * L := by
        rw [one_div, inv_pow, inv_mul_eq_div, one_le_div (by positivity)]
        exact hL_ge_2A
      calc L ^ A = 1 * L ^ A := (one_mul _).symm
        _ ≤ ((1 / 2 : ℝ) ^ (A + 1) * L) * L ^ A := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((1 / 2) * L) ^ (A + 1) := by rw [mul_pow, pow_succ']; ring
        _ ≤ (Real.log Y) ^ (A + 1) := pow_le_pow_left₀ (by positivity) hlogY_ge (A + 1)
    exact ⟨hM_le.trans hLA_le, hj.trans hLA_le, hk.trans hLA_le⟩
  have hR_chi_bnd : ∀ Y : ℝ, X - 2 * Δ ≤ Y → Y ≤ X + 2 * Δ →
      ‖rayRiesz2 χ j k Y -
        (if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then 0 else (((Y - 1) ^ 3 / 6 : ℝ) : ℂ))‖ ≤
        4 * C_R * X ^ 3 / L ^ (3 * B + 8) := by
    intro Y hY_lo hY_hi
    have ⟨hMY, hjY, hkY⟩ := hMjk_Y Y hY_lo
    have h1 := hR hM χ j k Y (by linarith) hMY hjY hkY
    have hY3 : Y ^ 3 ≤ 2 * X ^ 3 := by
      have hle : Y ≤ (5 / 4) * X := by linarith
      calc Y ^ 3 ≤ ((5 / 4) * X) ^ 3 := pow_le_pow_left₀ (by linarith) hle 3
        _ = (125 / 64) * X ^ 3 := by ring
        _ ≤ 2 * X ^ 3 := by nlinarith [pow_pos hX_pos 3]
    have hpow := (log_shift_pow_ge_half B hX_pos hL_ge_8K hY_lo).2
    calc _ ≤ C_R * Y ^ 3 / (Real.log Y) ^ (3 * B + 8) := h1
      _ ≤ C_R * (2 * X ^ 3) / ((1 / 2) * L ^ (3 * B + 8)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hY3 hCR_pos.le) (by positivity) hpow
      _ = 4 * C_R * X ^ 3 / L ^ (3 * B + 8) := by ring
  have hR1_bnd : ∀ Y : ℝ, X - 2 * Δ ≤ Y → Y ≤ X + 2 * Δ →
      |(rayRiesz2 (RayChar.trivial 1) 0 0 Y).re - (Y - 1) ^ 3 / 6| ≤
        4 * C_R1 * X ^ 3 / L ^ (3 * B + 8) := by
    intro Y hY_lo hY_hi
    have hnot : ¬ ((RayChar.trivial 1).isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by
      simp [RayChar.isNontrivial, RayChar.trivial]
    have h1 := hR1 (M := 1) le_rfl (RayChar.trivial 1) 0 0 Y (by linarith)
      (by simp) (by simp) (by simp)
    simp only [hnot, ↓reduceIte] at h1
    have hre : |(rayRiesz2 (RayChar.trivial 1) 0 0 Y).re - (Y - 1) ^ 3 / 6| ≤
        ‖rayRiesz2 (RayChar.trivial 1) 0 0 Y - (((Y - 1) ^ 3 / 6 : ℝ) : ℂ)‖ := by
      have h := Complex.abs_re_le_norm (rayRiesz2 (RayChar.trivial 1) 0 0 Y - (((Y - 1) ^ 3 / 6 : ℝ) : ℂ))
      rwa [Complex.sub_re, Complex.ofReal_re] at h
    have hY3 : Y ^ 3 ≤ 2 * X ^ 3 := by
      have hle : Y ≤ (5 / 4) * X := by linarith
      calc Y ^ 3 ≤ ((5 / 4) * X) ^ 3 := pow_le_pow_left₀ (by linarith) hle 3
        _ = (125 / 64) * X ^ 3 := by ring
        _ ≤ 2 * X ^ 3 := by nlinarith [pow_pos hX_pos 3]
    have hpow := (log_shift_pow_ge_half B hX_pos hL_ge_8K hY_lo).2
    calc _ ≤ C_R1 * Y ^ 3 / (Real.log Y) ^ (3 * B + 8) := hre.trans h1
      _ ≤ C_R1 * (2 * X ^ 3) / ((1 / 2) * L ^ (3 * B + 8)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hY3 hCR1_pos.le) (by positivity) hpow
      _ = 4 * C_R1 * X ^ 3 / L ^ (3 * B + 8) := by ring
  have hcomp_bnd : ∀ (proj : ℂ → ℝ) (hproj_add : ∀ z w, proj (z + w) = proj z + proj w)
      (hproj_mul : ∀ (z : ℂ) (r : ℝ), proj (z * (r : ℂ)) = proj z * r)
      (hproj_le : ∀ z, |proj z| ≤ ‖z‖)
      (m_f : ℝ)
      (hm_eq : ∀ Y : ℝ, X - 2 * Δ ≤ Y → Y ≤ X + 2 * Δ →
        |proj (rayRiesz2 χ j k Y) - m_f * ((Y - 1) ^ 3 / 6)| ≤ 4 * C_R * X ^ 3 / L ^ (3 * B + 8)),
      |proj (rayTheta χ j k X) - m_f * X| ≤
        (C_th + (1 + |m_f|) * ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2 + |m_f|) * X / L ^ B := by
    intro proj hproj_add hproj_mul hproj_le m_f hm_eq
    have hproj_sum : ∀ (s : Finset ℕ) (g : ℕ → ℂ), proj (∑ n ∈ s, g n) = ∑ n ∈ s, proj (g n) := by
      intro s g
      refine Finset.induction_on s ?_ ?_
      · have h0 : proj (0 + 0) = proj 0 + proj 0 := hproj_add 0 0
        simp at h0 ⊢; linarith
      · intro a s ha ih; rw [Finset.sum_insert ha, Finset.sum_insert ha, hproj_add, ih]
    let a : ℕ → ℝ := fun n => ((primeIdealNormCount n : ℝ) + proj (rayPrimeCoeff χ j k n)) * Real.log (n : ℝ)
    have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n => by
      by_cases hn0 : n = 0
      · subst hn0; dsimp only [a]; simp [primeIdealNormCount_zero, rayPrimeCoeff_zero]
      · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hge : -(primeIdealNormCount n : ℝ) ≤ proj (rayPrimeCoeff χ j k n) := by
          have := (abs_le.mp (hproj_le (rayPrimeCoeff χ j k n))).1
          linarith [norm_rayPrimeCoeff_le χ j k n]
        exact mul_nonneg (by linarith) (Real.log_nonneg h1)
    have hS_a : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) = cubicTheta X + proj (rayTheta χ j k X) := by
      unfold cubicTheta rayTheta
      rw [hproj_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [a]; rw [hproj_mul]; ring
    have hR_a : ∀ Y : ℝ,
        (1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n * (Y - (n : ℝ)) ^ 2 =
        (rayRiesz2 (RayChar.trivial 1) 0 0 Y).re + proj (rayRiesz2 χ j k Y) := by
      intro Y
      have hR1_eq : (1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ)) * (Y - (n : ℝ)) ^ 2 =
          (rayRiesz2 (RayChar.trivial 1) 0 0 Y).re := by
        unfold rayRiesz2
        have hrc : ∀ n : ℕ, rayPrimeCoeff (RayChar.trivial 1) 0 0 n = (primeIdealNormCount n : ℂ) := by
          intro n; unfold rayPrimeCoeff primeIdealNormCount
          have h1 : ∀ p ∈ primeIdealNormFinset n, rayGrossenchar (RayChar.trivial 1) 0 0 p = 1 := by
            intro p hp
            simp only [primeIdealNormFinset, Finset.mem_filter] at hp
            have hp0 : p ≠ 0 := hp.2.ne_zero
            simp [rayGrossenchar, RayChar.trivial, thetaOf, deltaOf, grossencharReal, hp0]
            intro h; norm_num at h
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        simp_rw [hrc]
        have hcast : (1 / 2 : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
            (primeIdealNormCount n : ℂ) * (Real.log (n : ℝ) : ℂ) * (((Y - (n : ℝ)) : ℝ) : ℂ) ^ 2 =
            (((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
              ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ)) * (Y - (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
          push_cast; simp [mul_assoc]
        rw [hcast, Complex.ofReal_re]
      have hRchi_eq : (1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          (proj (rayPrimeCoeff χ j k n) * Real.log (n : ℝ)) * (Y - (n : ℝ)) ^ 2 =
          proj (rayRiesz2 χ j k Y) := by
        unfold rayRiesz2
        have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
        rw [hhalf, mul_comm ((1 / 2 : ℝ) : ℂ), hproj_mul, hproj_sum, mul_comm]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        have hpow : (((Y - (n : ℝ)) : ℝ) : ℂ) ^ 2 = (((Y - (n : ℝ)) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hpow, hproj_mul, hproj_mul]
      rw [← hR1_eq, ← hRchi_eq, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun n _ => ?_; dsimp only [a]; ring
    have hsand := riesz2_second_diff_sandwich_sw (X := X) a ha_nn hΔ_pos (by linarith)
    simp_rw [hR_a, hS_a] at hsand
    have herr : ∀ Y : ℝ, X - 2 * Δ ≤ Y → Y ≤ X + 2 * Δ →
        |((rayRiesz2 (RayChar.trivial 1) 0 0 Y).re + proj (rayRiesz2 χ j k Y)) -
          (1 + m_f) * ((Y - 1) ^ 3 / 6)| ≤ 4 * (C_R + C_R1) * X ^ 3 / L ^ (3 * B + 8) := by
      intro Y hlo hhi
      have h1 := hR1_bnd Y hlo hhi
      have h2 := hm_eq Y hlo hhi
      have hsp : ((rayRiesz2 (RayChar.trivial 1) 0 0 Y).re + proj (rayRiesz2 χ j k Y)) -
          (1 + m_f) * ((Y - 1) ^ 3 / 6) =
          ((rayRiesz2 (RayChar.trivial 1) 0 0 Y).re - (Y - 1) ^ 3 / 6) +
          (proj (rayRiesz2 χ j k Y) - m_f * ((Y - 1) ^ 3 / 6)) := by ring
      rw [hsp]
      have ht := abs_add_le ((rayRiesz2 (RayChar.trivial 1) 0 0 Y).re - (Y - 1) ^ 3 / 6)
        (proj (rayRiesz2 χ j k Y) - m_f * ((Y - 1) ^ 3 / 6))
      have hsum : 4 * C_R1 * X ^ 3 / L ^ (3 * B + 8) + 4 * C_R * X ^ 3 / L ^ (3 * B + 8) =
          4 * (C_R + C_R1) * X ^ 3 / L ^ (3 * B + 8) := by ring
      linarith
    have he0 := herr X (by linarith) (by linarith)
    have he1 := herr (X + Δ) (by linarith) (by linarith)
    have he2 := herr (X + 2 * Δ) (by linarith) le_rfl
    have hem1 := herr (X - Δ) (by linarith) (by linarith)
    have hem2 := herr (X - 2 * Δ) le_rfl (by linarith)
    have hpoly_fwd : (1 + m_f) * ((X + 2 * Δ - 1) ^ 3 / 6) - 2 * ((1 + m_f) * ((X + Δ - 1) ^ 3 / 6)) +
        (1 + m_f) * ((X - 1) ^ 3 / 6) = Δ ^ 2 * ((1 + m_f) * (X - 1 + Δ)) := by ring
    have hpoly_bwd : (1 + m_f) * ((X - 1) ^ 3 / 6) - 2 * ((1 + m_f) * ((X - Δ - 1) ^ 3 / 6)) +
        (1 + m_f) * ((X - 2 * Δ - 1) ^ 3 / 6) = Δ ^ 2 * ((1 + m_f) * (X - 1 - Δ)) := by ring
    have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_pos hΔ_pos
    have hdiv_err : (16 * (C_R + C_R1) * X ^ 3 / L ^ (3 * B + 8)) / Δ ^ 2 =
        16 * (C_R + C_R1) * X / L ^ (B + 4) := by
      dsimp only [Δ]
      have hpow_eq : L ^ (3 * B + 8) = L ^ (B + 4) * (L ^ (B + 2)) ^ 2 := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hpow_eq]; field_simp [hX_pos.ne', hL_pos.ne']
    have h4err : 4 * (4 * (C_R + C_R1) * X ^ 3 / L ^ (3 * B + 8)) =
        16 * (C_R + C_R1) * X ^ 3 / L ^ (3 * B + 8) := by ring
    have hup : cubicTheta X + proj (rayTheta χ j k X) ≤
        (1 + m_f) * (X - 1 + Δ) + 16 * (C_R + C_R1) * X / L ^ (B + 4) := by
      have h1 := (le_div_iff₀' hΔ2_pos).mpr (by
        linarith [hsand.2, (abs_le.mp he2).2, (abs_le.mp he1).1, (abs_le.mp he0).2, hpoly_fwd, h4err] :
        Δ ^ 2 * (cubicTheta X + proj (rayTheta χ j k X)) ≤
        Δ ^ 2 * ((1 + m_f) * (X - 1 + Δ)) + 16 * (C_R + C_R1) * X ^ 3 / L ^ (3 * B + 8))
      rwa [add_div, mul_div_cancel_left₀ _ hΔ2_pos.ne', hdiv_err] at h1
    have hlo : (1 + m_f) * (X - 1 - Δ) - 16 * (C_R + C_R1) * X / L ^ (B + 4) ≤
        cubicTheta X + proj (rayTheta χ j k X) := by
      have h1 := (div_le_iff₀' hΔ2_pos).mpr (by
        linarith [hsand.1, (abs_le.mp he0).1, (abs_le.mp hem1).2, (abs_le.mp hem2).1, hpoly_bwd, h4err] :
        Δ ^ 2 * ((1 + m_f) * (X - 1 - Δ)) - 16 * (C_R + C_R1) * X ^ 3 / L ^ (3 * B + 8) ≤
        Δ ^ 2 * (cubicTheta X + proj (rayTheta χ j k X)))
      rwa [sub_div, mul_div_cancel_left₀ _ hΔ2_pos.ne', hdiv_err] at h1
    have hcth := hth X hX_ge_th
    have h1_le : (1 : ℝ) ≤ ((B + 1 : ℕ) : ℝ) ^ B * X / L ^ B :=
      one_le_pow_mul_div_log_pow B (by linarith)
    have hΔ_le : Δ ≤ X / L ^ B :=
      div_le_div_of_nonneg_left hX_pos.le (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    have h16_le : 16 * (C_R + C_R1) * X / L ^ (B + 4) ≤ 16 * (C_R + C_R1) * X / L ^ B :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    have habs_1mf : |1 + m_f| ≤ 1 + |m_f| := by
      linarith [abs_add_le (1 : ℝ) m_f, (abs_one : |(1 : ℝ)| = 1)]
    have hterm_1mf : |1 + m_f| * (1 + Δ) ≤
        ((1 + |m_f|) * ((B + 1 : ℕ) : ℝ) ^ B + 1 + |m_f|) * X / L ^ B := by
      have h1 : 1 + Δ ≤ (((B + 1 : ℕ) : ℝ) ^ B + 1) * X / L ^ B := by
        have : (((B + 1 : ℕ) : ℝ) ^ B + 1) * X / L ^ B =
            ((B + 1 : ℕ) : ℝ) ^ B * X / L ^ B + X / L ^ B := by ring
        linarith
      calc |1 + m_f| * (1 + Δ) ≤ (1 + |m_f|) * ((((B + 1 : ℕ) : ℝ) ^ B + 1) * X / L ^ B) :=
            mul_le_mul habs_1mf h1 (by positivity) (by positivity)
        _ = ((1 + |m_f|) * ((B + 1 : ℕ) : ℝ) ^ B + 1 + |m_f|) * X / L ^ B := by ring
    have hup_diff : (1 + m_f) * (Δ - 1) ≤ |1 + m_f| * (1 + Δ) := by
      calc (1 + m_f) * (Δ - 1) ≤ |(1 + m_f) * (Δ - 1)| := le_abs_self _
        _ = |1 + m_f| * |Δ - 1| := abs_mul _ _
        _ ≤ |1 + m_f| * (1 + Δ) :=
            mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _)
    have hlo_diff : -(|1 + m_f| * (1 + Δ)) ≤ (1 + m_f) * (-1 - Δ) := by
      have h1 : |(1 + m_f) * (-1 - Δ)| = |1 + m_f| * (1 + Δ) := by
        rw [abs_mul, show |-1 - Δ| = 1 + Δ by
          rw [show -1 - Δ = -(1 + Δ) by ring, abs_neg, abs_of_pos (by linarith)]]
      linarith [(abs_le.mp h1.le).1]
    have hsub_up : proj (rayTheta χ j k X) - m_f * X ≤
        |cubicTheta X - X| + |1 + m_f| * (1 + Δ) + 16 * (C_R + C_R1) * X / L ^ (B + 4) := by
      have hexp : (1 + m_f) * (X - 1 + Δ) = X + m_f * X + (1 + m_f) * (Δ - 1) := by ring
      have hcth_lo : -(cubicTheta X - X) ≤ |cubicTheta X - X| := neg_le_abs _
      linarith
    have hsub_lo : -(|cubicTheta X - X| + |1 + m_f| * (1 + Δ) + 16 * (C_R + C_R1) * X / L ^ (B + 4)) ≤
        proj (rayTheta χ j k X) - m_f * X := by
      have hexp : (1 + m_f) * (X - 1 - Δ) = X + m_f * X + (1 + m_f) * (-1 - Δ) := by ring
      have hcth_hi : cubicTheta X - X ≤ |cubicTheta X - X| := le_abs_self _
      linarith
    have hsum_le : C_th * X / L ^ B + ((1 + |m_f|) * ((B + 1 : ℕ) : ℝ) ^ B + 1 + |m_f|) * X / L ^ B +
        16 * (C_R + C_R1) * X / L ^ B ≤
        (C_th + (1 + |m_f|) * ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2 + |m_f|) * X / L ^ B := by
      have hpos : 0 ≤ X / L ^ B := by positivity
      have heq : (C_th + (1 + |m_f|) * ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2 + |m_f|) * X / L ^ B =
          C_th * X / L ^ B + ((1 + |m_f|) * ((B + 1 : ℕ) : ℝ) ^ B + 1 + |m_f|) * X / L ^ B +
          16 * (C_R + C_R1) * X / L ^ B + X / L ^ B := by ring
      linarith
    rw [abs_le]; constructor <;> linarith
  by_cases hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0)
  · simp only [hnt, ↓reduceIte, sub_zero]
    have hre := hcomp_bnd Complex.re Complex.add_re
      (fun z r => by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero])
      Complex.abs_re_le_norm 0 (fun Y hlo hhi => by
        have h1 := hR_chi_bnd Y hlo hhi; simp only [hnt, ↓reduceIte, sub_zero] at h1
        simpa using (Complex.abs_re_le_norm _).trans h1)
    have him := hcomp_bnd Complex.im Complex.add_im
      (fun z r => by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add])
      Complex.abs_im_le_norm 0 (fun Y hlo hhi => by
        have h1 := hR_chi_bnd Y hlo hhi; simp only [hnt, ↓reduceIte, sub_zero] at h1
        simpa using (Complex.abs_im_le_norm _).trans h1)
    simp only [zero_mul, sub_zero, abs_zero, add_zero, one_mul] at hre him
    have hnorm_le : ‖rayTheta χ j k X‖ ≤ |(rayTheta χ j k X).re| + |(rayTheta χ j k X).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    have hC_le : 2 * (C_th + ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2) * X / L ^ B ≤
        C_big * X / L ^ B := by
      have hle : 2 * (C_th + ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2) ≤ C_big := by
        dsimp only [C_big]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (B + 1)) B]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)
    have hsum2 : (C_th + ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2) * X / L ^ B +
        (C_th + ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2) * X / L ^ B =
        2 * (C_th + ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2) * X / L ^ B := by ring
    linarith
  · simp only [hnt, ↓reduceIte]
    have hre := hcomp_bnd Complex.re Complex.add_re
      (fun z r => by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero])
      Complex.abs_re_le_norm 1 (fun Y hlo hhi => by
        have h1 := hR_chi_bnd Y hlo hhi; simp only [hnt, ↓reduceIte] at h1
        have h2 := Complex.abs_re_le_norm (rayRiesz2 χ j k Y - (((Y - 1) ^ 3 / 6 : ℝ) : ℂ))
        rw [Complex.sub_re, Complex.ofReal_re] at h2
        rw [one_mul]; exact h2.trans h1)
    have him := hcomp_bnd Complex.im Complex.add_im
      (fun z r => by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add])
      Complex.abs_im_le_norm 0 (fun Y hlo hhi => by
        have h1 := hR_chi_bnd Y hlo hhi; simp only [hnt, ↓reduceIte] at h1
        have h2 := Complex.abs_im_le_norm (rayRiesz2 χ j k Y - (((Y - 1) ^ 3 / 6 : ℝ) : ℂ))
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
        rw [zero_mul, sub_zero]; exact h2.trans h1)
    simp only [one_mul, zero_mul, sub_zero, abs_one, abs_zero, add_zero] at hre him
    have hnorm_le : ‖rayTheta χ j k X - (X : ℂ)‖ ≤
        |(rayTheta χ j k X - (X : ℂ)).re| + |(rayTheta χ j k X - (X : ℂ)).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hnorm_le
    have hC_le : ((C_th + (1 + 1) * ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2 + 1) +
        (C_th + ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2)) * X / L ^ B ≤ C_big * X / L ^ B := by
      have hle : ((C_th + (1 + 1) * ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2 + 1) +
          (C_th + ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2)) ≤ C_big := by
        dsimp only [C_big]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (B + 1)) B]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)
    have hsum_eq : (C_th + (1 + 1) * ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2 + 1) * X / L ^ B +
        (C_th + ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2) * X / L ^ B =
        ((C_th + (1 + 1) * ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2 + 1) +
        (C_th + ((B + 1 : ℕ) : ℝ) ^ B + 16 * (C_R + C_R1) + 2)) * X / L ^ B := by ring
    linarith

/-! ### 4. Siegel-Walfisz Uniform Quantitative PIT for `rayPi` (Nontrivial & Short-Interval Trivial) -/

/-- **Siegel-Walfisz Uniform Quantitative PIT for `rayPi` (Nontrivial Characters & Frequencies)**. -/
theorem rayPi_nontrivial_sw (A B : ℕ) :
    ∃ (C X₂ : ℝ), 0 < C ∧ 16 ≤ X₂ ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (j k : ℤ) (X : ℝ),
        (χ.isNontrivial ∨ (j, k) ≠ (0, 0)) →
        X₂ ≤ X → (M : ℝ) ≤ (Real.log X) ^ A → (|j| : ℝ) ≤ (Real.log X) ^ A →
        (|k| : ℝ) ≤ (Real.log X) ^ A →
        ‖rayPi χ j k X‖ ≤ C * X / (Real.log X) ^ B := by
  obtain ⟨C_M, X₁, hCM_pos, hX1_ge16, hth⟩ := rayTheta_quant_sw (A + 1) B
  obtain ⟨C_th, X_th, hCth_pos, hXth_ge16, hcth⟩ := cubicTheta_quant_sw B
  set L_min : ℝ := max 9 ((3 : ℝ) ^ (A + 1))
  set X₂ : ℝ := max (max ((X₁ + 1) ^ 2) ((X_th + 1) ^ 2)) (Real.exp L_min)
  set C_pi : ℝ := 9 * (3 : ℝ) ^ B * C_M + 2 * (1 + C_th) * (2 * ((B + 1 : ℕ) : ℝ)) ^ B + 1
  refine ⟨C_pi, X₂, by positivity,
    le_trans hX1_ge16 (le_trans (by nlinarith : X₁ ≤ (X₁ + 1) ^ 2)
      (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun {M} hM χ j k X hnt hX hM_le hj hk => ?_⟩
  have hX_ge_sq : (X₁ + 1) ^ 2 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hX_ge_thsq : (X_th + 1) ^ 2 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hL_ge_min : L_min ≤ Real.log X := by
    rw [← Real.log_exp L_min]
    exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hX)
  set L : ℝ := Real.log X
  have hL_ge9 : (9 : ℝ) ≤ L := le_trans (le_max_left _ _) hL_ge_min
  have hL_ge3A : (3 : ℝ) ^ (A + 1) ≤ L := le_trans (le_max_right _ _) hL_ge_min
  have hL_pos : 0 < L := by linarith
  have hX_pos : 0 < X := by nlinarith
  set Y : ℝ := Real.sqrt X
  have hY_geX1 : X₁ + 1 ≤ Y := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ X₁ + 1)]; exact Real.sqrt_le_sqrt hX_ge_sq
  have hY_geXth : X_th ≤ Y := by
    have : X_th + 1 ≤ Y := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ X_th + 1)]; exact Real.sqrt_le_sqrt hX_ge_thsq
    linarith
  have hX_ge1 : (1 : ℝ) ≤ X := by nlinarith
  have hY_leX : Y ≤ X := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  set N : ℕ := ⌊X⌋₊
  set K : ℕ := ⌊Y⌋₊
  have hK_geX1 : X₁ ≤ (K : ℝ) := by
    have := Nat.lt_floor_add_one Y; linarith
  have hK_ge2 : 2 ≤ K := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (K : ℝ))
  have hKN_lt : K < N := by
    have hY_lt : Y + 1 < X := by
      have hY_sq : Y ^ 2 = X := Real.sq_sqrt hX_pos.le
      nlinarith
    have hK_le : (K : ℝ) ≤ Y := Nat.floor_le (by positivity)
    have hX_lt : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
    exact_mod_cast (by linarith : (K : ℝ) < (N : ℝ))
  have hsplit : rayPi χ j k X =
      (∑ n ∈ Finset.Icc 1 K, rayPrimeCoeff χ j k n) +
      (∑ n ∈ Finset.Icc (K + 1) N, rayPrimeCoeff χ j k n) := by
    unfold rayPi
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) N) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 N = Finset.Icc 1 K ∪ Finset.Icc (K + 1) N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
  have hsmall : ‖∑ n ∈ Finset.Icc 1 K, rayPrimeCoeff χ j k n‖ ≤ 2 * (1 + C_th) * Y := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hle_cth : ∑ n ∈ Finset.Icc 1 K, (primeIdealNormCount n : ℝ) ≤ 2 * cubicTheta Y := by
      unfold cubicTheta
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hn1 : n = 1
      · subst hn1; simp [primeIdealNormCount_one]
      · have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
          hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
        nlinarith [Nat.cast_nonneg (α := ℝ) (primeIdealNormCount n)]
    have hcth_Y : cubicTheta Y ≤ (1 + C_th) * Y := by
      have h1 := (abs_le.mp (hcth Y hY_geXth)).2
      have hlogY_ge1 : 1 ≤ Real.log Y := by
        have hexp : Real.exp 1 ≤ Y := (Real.exp_one_lt_d9.le).trans (by linarith)
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
      have hdiv : C_th * Y / (Real.log Y) ^ B ≤ C_th * Y :=
        div_le_self (by positivity) (one_le_pow₀ hlogY_ge1)
      linarith
    calc ‖∑ n ∈ Finset.Icc 1 K, rayPrimeCoeff χ j k n‖
        ≤ ∑ n ∈ Finset.Icc 1 K, ‖rayPrimeCoeff χ j k n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 K, (primeIdealNormCount n : ℝ) :=
          Finset.sum_le_sum fun n _ => norm_rayPrimeCoeff_le χ j k n
      _ ≤ 2 * cubicTheta Y := hle_cth
      _ ≤ 2 * ((1 + C_th) * Y) := by linarith
      _ = 2 * (1 + C_th) * Y := by ring
  have hY_small : 2 * (1 + C_th) * Y ≤
      2 * (1 + C_th) * (2 * ((B + 1 : ℕ) : ℝ)) ^ B * X / L ^ B := by
    have hpow := log_pow_le_const_mul_sqrt B (by nlinarith : (1 : ℝ) < X)
    have hY2 : Y * Y = X := Real.mul_self_sqrt hX_pos.le
    rw [le_div_iff₀ (by positivity)]
    calc 2 * (1 + C_th) * Y * L ^ B
        ≤ 2 * (1 + C_th) * Y * ((2 * ((B + 1 : ℕ) : ℝ)) ^ B * Y) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 * (1 + C_th) * (2 * ((B + 1 : ℕ) : ℝ)) ^ B * (Y * Y) := by ring
      _ = 2 * (1 + C_th) * (2 * ((B + 1 : ℕ) : ℝ)) ^ B * X := by rw [hY2]
  have hlog_ge : ∀ n : ℕ, K ≤ n → L / 3 ≤ Real.log (n : ℝ) := by
    intro n hnK
    have hK_ge_half : Y / 2 ≤ (n : ℝ) := by
      have h1 : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnK
      have h2 := Nat.lt_floor_add_one Y
      linarith
    have hlogY : Real.log Y = L / 2 := by rw [Real.log_sqrt hX_pos.le]
    have hlog2 : Real.log 2 ≤ 1 := by
      calc Real.log 2 ≤ Real.log (Real.exp 1) :=
            Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
        _ = 1 := Real.log_exp 1
    calc L / 3 ≤ L / 2 - Real.log 2 := by linarith
      _ = Real.log (Y / 2) := by rw [Real.log_div (by positivity) (by norm_num), hlogY]
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hK_ge_half
  have hth_bnd : ∀ n : ℕ, K ≤ n → n ≤ N →
      ‖rayTheta χ j k (n : ℝ)‖ ≤ (3 : ℝ) ^ B * C_M * X / L ^ B := by
    intro n hnK hnN
    have hn_geX1 : X₁ ≤ (n : ℝ) := le_trans hK_geX1 (by exact_mod_cast hnK)
    have hn_leX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast hnN) (Nat.floor_le hX_pos.le)
    have hlogn_ge : L / 3 ≤ Real.log (n : ℝ) := hlog_ge n hnK
    have hLA_le : L ^ A ≤ (Real.log (n : ℝ)) ^ (A + 1) := by
      have h1 : (1 : ℝ) ≤ L / (3 : ℝ) ^ (A + 1) := (one_le_div (by positivity)).mpr hL_ge3A
      calc L ^ A = 1 * L ^ A := (one_mul _).symm
        _ ≤ (L / (3 : ℝ) ^ (A + 1)) * L ^ A := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (L / 3) ^ (A + 1) := by rw [div_pow, pow_succ']; ring
        _ ≤ (Real.log (n : ℝ)) ^ (A + 1) := pow_le_pow_left₀ (by positivity) hlogn_ge (A + 1)
    have h1 := hth hM χ j k (n : ℝ) hn_geX1 (hM_le.trans hLA_le) (hj.trans hLA_le) (hk.trans hLA_le)
    simp only [hnt, ↓reduceIte, sub_zero] at h1
    have hpowB : (L / 3) ^ B ≤ (Real.log (n : ℝ)) ^ B := pow_le_pow_left₀ (by positivity) hlogn_ge B
    calc ‖rayTheta χ j k (n : ℝ)‖
        ≤ C_M * (n : ℝ) / (Real.log (n : ℝ)) ^ B := h1
      _ ≤ C_M * X / (L / 3) ^ B :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn_leX hCM_pos.le) (by positivity) hpowB
      _ = (3 : ℝ) ^ B * C_M * X / L ^ B := by rw [div_pow]; field_simp [hL_pos.ne']
  have hrew : (∑ n ∈ Finset.Icc (K + 1) N, rayPrimeCoeff χ j k n) =
      ∑ n ∈ Finset.Icc (K + 1) N,
        (rayTheta χ j k (n : ℝ) - rayTheta χ j k ((n - 1 : ℕ) : ℝ)) *
          ((1 / Real.log (n : ℝ) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hlog_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    have hsucc := rayTheta_nat_succ_sub χ j k (n - 1)
    have hnm1 : n - 1 + 1 = n := by omega
    rw [hnm1] at hsucc
    rw [hsucc, Complex.ofReal_div, Complex.ofReal_one, mul_one_div, mul_div_cancel_right₀ _ hlog_ne]
  have hbig : ‖∑ n ∈ Finset.Icc (K + 1) N, rayPrimeCoeff χ j k n‖ ≤
      9 * (3 : ℝ) ^ B * C_M * X / L ^ B := by
    rw [hrew, abel_summation_Icc_sw (fun n => rayTheta χ j k (n : ℝ))
      (fun n => ((1 / Real.log (n : ℝ) : ℝ) : ℂ)) hKN_lt]
    set M_th : ℝ := (3 : ℝ) ^ B * C_M * X / L ^ B
    have hMth_nn : 0 ≤ M_th := by positivity
    have hlogN_ge : L / 3 ≤ Real.log (N : ℝ) := hlog_ge N hKN_lt.le
    have hlogK1_ge : L / 3 ≤ Real.log ((K + 1 : ℕ) : ℝ) := hlog_ge (K + 1) (Nat.le_succ K)
    have hterm1 : ‖rayTheta χ j k (N : ℝ) * ((1 / Real.log (N : ℝ) : ℝ) : ℂ)‖ ≤ M_th * (3 / L) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hinv : 1 / Real.log (N : ℝ) ≤ 3 / L := by
        calc 1 / Real.log (N : ℝ) ≤ 1 / (L / 3) := one_div_le_one_div_of_le (by positivity) hlogN_ge
          _ = 3 / L := by ring
      exact mul_le_mul (hth_bnd N hKN_lt.le le_rfl) hinv (by positivity) hMth_nn
    have hterm2 : ‖rayTheta χ j k (K : ℝ) * ((1 / Real.log ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤ M_th * (3 / L) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hinv : 1 / Real.log ((K + 1 : ℕ) : ℝ) ≤ 3 / L := by
        calc 1 / Real.log ((K + 1 : ℕ) : ℝ) ≤ 1 / (L / 3) := one_div_le_one_div_of_le (by positivity) hlogK1_ge
          _ = 3 / L := by ring
      exact mul_le_mul (hth_bnd K le_rfl hKN_lt.le) hinv (by positivity) hMth_nn
    have hterm3 : ‖∑ n ∈ Finset.Icc (K + 1) (N - 1),
        rayTheta χ j k (n : ℝ) * (((1 / Real.log (n : ℝ) : ℝ) : ℂ) -
          ((1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖ ≤ M_th * (3 / L) := by
      have hmono : ∀ n ∈ Finset.Icc (K + 1) (N - 1),
          0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
        intro n hn
        have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        have h1 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast Nat.le_succ n)
        have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        linarith [one_div_le_one_div_of_le hpos h1]
      have htele : ∑ n ∈ Finset.Icc (K + 1) (N - 1),
          (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
          1 / Real.log ((K + 1 : ℕ) : ℝ) - 1 / Real.log (N : ℝ) := by
        have htele_gen : ∀ m : ℕ, K < m →
            ∑ n ∈ Finset.Icc (K + 1) (m - 1),
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
              1 / Real.log ((K + 1 : ℕ) : ℝ) - 1 / Real.log (m : ℝ) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base =>
            have h2 : Finset.Icc (K + 1) K = ∅ := by
              ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, h2, Finset.sum_empty, sub_self]
          | succ r hr ih =>
            have hIcc : Finset.Icc (K + 1) r = insert r (Finset.Icc (K + 1) (r - 1)) := by
              ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : r ∉ Finset.Icc (K + 1) (r - 1) := by simp; omega
            rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hnot, ih]; ring
        exact htele_gen N hKN_lt
      calc ‖∑ n ∈ Finset.Icc (K + 1) (N - 1),
            rayTheta χ j k (n : ℝ) * (((1 / Real.log (n : ℝ) : ℝ) : ℂ) -
              ((1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖
          ≤ ∑ n ∈ Finset.Icc (K + 1) (N - 1),
            ‖rayTheta χ j k (n : ℝ) * (((1 / Real.log (n : ℝ) : ℝ) : ℂ) -
              ((1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc (K + 1) (N - 1),
            M_th * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (hmono n hn)]
            have hmem := Finset.mem_Icc.mp hn
            exact mul_le_mul_of_nonneg_right (hth_bnd n (by omega) (by omega)) (hmono n hn)
        _ = M_th * (1 / Real.log ((K + 1 : ℕ) : ℝ) - 1 / Real.log (N : ℝ)) := by
            rw [← Finset.mul_sum, htele]
        _ ≤ M_th * (3 / L) := by
            refine mul_le_mul_of_nonneg_left ?_ hMth_nn
            have h1 : 1 / Real.log ((K + 1 : ℕ) : ℝ) ≤ 3 / L := by
              calc 1 / Real.log ((K + 1 : ℕ) : ℝ) ≤ 1 / (L / 3) :=
                    one_div_le_one_div_of_le (by positivity) hlogK1_ge
                _ = 3 / L := by ring
            have h2 : 0 ≤ 1 / Real.log (N : ℝ) := by positivity
            linarith
    have htri : ‖rayTheta χ j k (N : ℝ) * ((1 / Real.log (N : ℝ) : ℝ) : ℂ) -
        rayTheta χ j k (K : ℝ) * ((1 / Real.log ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) +
        ∑ n ∈ Finset.Icc (K + 1) (N - 1),
          rayTheta χ j k (n : ℝ) * (((1 / Real.log (n : ℝ) : ℝ) : ℂ) -
            ((1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖ ≤
        ‖rayTheta χ j k (N : ℝ) * ((1 / Real.log (N : ℝ) : ℝ) : ℂ)‖ +
        ‖rayTheta χ j k (K : ℝ) * ((1 / Real.log ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ +
        ‖∑ n ∈ Finset.Icc (K + 1) (N - 1),
          rayTheta χ j k (n : ℝ) * (((1 / Real.log (n : ℝ) : ℝ) : ℂ) -
            ((1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have h3L_le1 : 3 / L ≤ 1 := by rw [div_le_one hL_pos]; linarith
    calc _ ≤ M_th * (3 / L) + M_th * (3 / L) + M_th * (3 / L) := by linarith
      _ = 3 * M_th * (3 / L) := by ring
      _ ≤ 9 * M_th := by
          have : 3 / L ≤ 3 := by linarith
          nlinarith
      _ = 9 * (3 : ℝ) ^ B * C_M * X / L ^ B := by dsimp only [M_th]; ring
  rw [hsplit]
  have hcomb := (norm_add_le _ _).trans (add_le_add (hsmall.trans hY_small) hbig)
  have hCpi_le : 2 * (1 + C_th) * (2 * ((B + 1 : ℕ) : ℝ)) ^ B + 9 * (3 : ℝ) ^ B * C_M ≤ C_pi := by
    dsimp only [C_pi]; linarith
  have hCpi_ge : (2 * (1 + C_th) * (2 * ((B + 1 : ℕ) : ℝ)) ^ B + 9 * (3 : ℝ) ^ B * C_M) * X / L ^ B ≤
      C_pi * X / L ^ B :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCpi_le (by positivity)) (by positivity)
  have hrew_sum : 2 * (1 + C_th) * (2 * ((B + 1 : ℕ) : ℝ)) ^ B * X / L ^ B +
      9 * (3 : ℝ) ^ B * C_M * X / L ^ B =
      (2 * (1 + C_th) * (2 * ((B + 1 : ℕ) : ℝ)) ^ B + 9 * (3 : ℝ) ^ B * C_M) * X / L ^ B := by ring
  linarith

/-- **Siegel-Walfisz Short-Interval Quantitative PIT for Trivial Ray Character**. -/
theorem rayPi_short_trivial_sw (A B : ℕ) :
    ∃ (C X₂ : ℝ), 0 < C ∧ 16 ≤ X₂ ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (X Δ : ℝ),
        ¬ χ.isNontrivial → X₂ ≤ X → (M : ℝ) ≤ (Real.log X) ^ A → 0 ≤ Δ → Δ ≤ X →
        ‖rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X - ((Δ / Real.log X : ℝ) : ℂ)‖ ≤
          C * (X / (Real.log X) ^ B + Δ ^ 2 / (X * (Real.log X) ^ 2)) := by
  obtain ⟨C_M, X₁, hCM_pos, hX1_ge16, hth⟩ := rayTheta_quant_sw A B
  set X₂ : ℝ := max X₁ (Real.exp 4)
  set C_tr : ℝ := 4 * C_M + 3 * Real.log 4 + 2
  refine ⟨C_tr, X₂, by positivity, le_trans hX1_ge16 (le_max_left _ _),
    fun {M} hM χ X Δ htriv hX hM_le hΔ0 hΔX => ?_⟩
  have hX_geX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hL_ge4 : 4 ≤ Real.log X := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) (le_trans (le_max_right _ _) hX)
  set L : ℝ := Real.log X
  have hL_pos : 0 < L := by linarith
  have hX_pos : 0 < X := by linarith
  have hnot_nt : ¬ (χ.isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by simp [htriv]
  have hlogXD_ge : L ≤ Real.log (X + Δ) := Real.log_le_log hX_pos (by linarith)
  have hth_X := hth hM χ 0 0 X hX_geX1 hM_le (by positivity) (by positivity)
  have hth_XD := hth hM χ 0 0 (X + Δ) (by linarith)
    (hM_le.trans (pow_le_pow_left₀ hL_pos.le hlogXD_ge A))
    (by simp; exact pow_nonneg (hL_pos.le.trans hlogXD_ge) A)
    (by simp; exact pow_nonneg (hL_pos.le.trans hlogXD_ge) A)
  simp only [hnot_nt, ↓reduceIte] at hth_X hth_XD
  have hth_diff : ‖(rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) - (Δ : ℂ)‖ ≤
      3 * C_M * X / L ^ B := by
    have hsp : (rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) - (Δ : ℂ) =
        (rayTheta χ 0 0 (X + Δ) - ((X + Δ : ℝ) : ℂ)) - (rayTheta χ 0 0 X - (X : ℂ)) := by
      push_cast; ring
    rw [hsp]
    have hXD_bnd : C_M * (X + Δ) / (Real.log (X + Δ)) ^ B ≤ 2 * C_M * X / L ^ B :=
      div_le_div₀ (by positivity) (by nlinarith) (by positivity)
        (pow_le_pow_left₀ hL_pos.le hlogXD_ge B)
    have htri := norm_sub_le (rayTheta χ 0 0 (X + Δ) - ((X + Δ : ℝ) : ℂ))
      (rayTheta χ 0 0 X - (X : ℂ))
    have hX_bnd : ‖rayTheta χ 0 0 X - (X : ℂ)‖ ≤ C_M * X / L ^ B := hth_X
    have hXD_bnd2 : ‖rayTheta χ 0 0 (X + Δ) - ((X + Δ : ℝ) : ℂ)‖ ≤ 2 * C_M * X / L ^ B :=
      hth_XD.trans hXD_bnd
    have hadd : 2 * C_M * X / L ^ B + C_M * X / L ^ B = 3 * C_M * X / L ^ B := by ring
    linarith
  have hpi_diff : rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X =
      ∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊, rayPrimeCoeff χ 0 0 n := by
    unfold rayPi
    have hle : ⌊X⌋₊ ≤ ⌊X + Δ⌋₊ := Nat.floor_mono (by linarith)
    have hdisj : Disjoint (Finset.Icc 1 ⌊X⌋₊) (Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 ⌊X + Δ⌋₊ = Finset.Icc 1 ⌊X⌋₊ ∪ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  have hth_diff_sum : rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X =
      ∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊, rayPrimeCoeff χ 0 0 n * (Real.log (n : ℝ) : ℂ) := by
    unfold rayTheta
    have hle : ⌊X⌋₊ ≤ ⌊X + Δ⌋₊ := Nat.floor_mono (by linarith)
    have hdisj : Disjoint (Finset.Icc 1 ⌊X⌋₊) (Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 ⌊X + Δ⌋₊ = Finset.Icc 1 ⌊X⌋₊ ∪ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  have hlog_err : ‖(rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X) -
      (rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) / (L : ℂ)‖ ≤
      (3 * C_M * X / L ^ B + Δ) * (Δ / (X * L ^ 2)) := by
    rw [hpi_diff, hth_diff_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    have hlog_step : ∀ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊,
        0 ≤ Real.log (n : ℝ) - L ∧ Real.log (n : ℝ) - L ≤ Δ / X := by
      intro n hn
      have hmem := Finset.mem_Icc.mp hn
      have hn_gtX : X < (n : ℝ) := by
        have h1 : (⌊X⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmem.1
        linarith [Nat.lt_floor_add_one X]
      have hn_leXD : (n : ℝ) ≤ X + Δ := le_trans (by exact_mod_cast hmem.2) (Nat.floor_le (by linarith))
      constructor
      · linarith [Real.log_le_log hX_pos hn_gtX.le]
      · have h1 : Real.log (n : ℝ) ≤ Real.log (X + Δ) := Real.log_le_log (by linarith) hn_leXD
        have h2 : Real.log (X + Δ) - L = Real.log ((X + Δ) / X) :=
          (Real.log_div (by linarith) hX_pos.ne').symm
        have h3 : Real.log ((X + Δ) / X) ≤ (X + Δ) / X - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by linarith) hX_pos)
        have h4 : (X + Δ) / X - 1 = Δ / X := by field_simp [hX_pos.ne']; ring
        linarith
    have hcoeff_nonneg_real : ∀ n : ℕ, ‖rayPrimeCoeff χ 0 0 n‖ = (rayPrimeCoeff χ 0 0 n).re := by
      intro n
      have hterm_eq : ∀ p ∈ primeIdealNormFinset n,
          rayGrossenchar χ 0 0 p = if p.norm.natAbs.Coprime M then 1 else 0 := by
        intro p hp
        simp only [primeIdealNormFinset, Finset.mem_filter] at hp
        have hp0 : p ≠ 0 := hp.2.ne_zero
        have hval_all : ∀ z : CubicInt, z.norm.natAbs.Coprime M → χ.val z = 1 := by
          intro z hcop
          have hmod_mem : cubicMod M z ∈ cubicUnitResidues M :=
            Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM z,
              (coprime_norm_of_cubicCongr (cubicCongr_cubicMod z)).mp hcop⟩
          rw [χ.periodic _ _ (cubicCongr_cubicMod z)]
          by_contra hne; exact htriv ⟨cubicMod M z, hmod_mem, hne⟩
        have hdel0 : deltaOf χ = false := by
          unfold deltaOf; rw [hval_all (-1) (by simp [CubicInt.norm])]; norm_num
        have hth0 : thetaOf χ = 0 := by
          unfold thetaOf; rw [hval_all CubicInt.fundUnit (by simp [CubicInt.norm_fundUnit])]; simp
        by_cases hcop : p.norm.natAbs.Coprime M
        · simp [hcop, rayGrossenchar, hval_all p hcop, hth0, hdel0, grossencharReal, hp0]
        · simp only [hcop, ↓reduceIte, rayGrossenchar, χ.eq_zero_of_not_coprime p hcop, zero_mul]
      have hsum_nat : rayPrimeCoeff χ 0 0 n =
          (((primeIdealNormFinset n).filter (fun p => p.norm.natAbs.Coprime M)).card : ℂ) := by
        unfold rayPrimeCoeff
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_boole]
      rw [hsum_nat, Complex.norm_natCast, Complex.natCast_re]
    have hsum_pos : ∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊,
        ‖rayPrimeCoeff χ 0 0 n‖ * Real.log (n : ℝ) ≤ 3 * C_M * X / L ^ B + Δ := by
      have heq_re : ∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊,
          ‖rayPrimeCoeff χ 0 0 n‖ * Real.log (n : ℝ) =
          (rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X).re := by
        rw [hth_diff_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hcoeff_nonneg_real n, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [heq_re]
      have hre_le := (abs_le.mp ((Complex.abs_re_le_norm _).trans hth_diff)).2
      rw [Complex.sub_re, Complex.ofReal_re] at hre_le
      linarith
    calc ‖∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊,
          (rayPrimeCoeff χ 0 0 n - rayPrimeCoeff χ 0 0 n * (Real.log (n : ℝ) : ℂ) / (L : ℂ))‖
        ≤ ∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊,
          ‖rayPrimeCoeff χ 0 0 n‖ * ((Real.log (n : ℝ) - L) / L) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
          have hrew : rayPrimeCoeff χ 0 0 n - rayPrimeCoeff χ 0 0 n * (Real.log (n : ℝ) : ℂ) / (L : ℂ) =
              -(rayPrimeCoeff χ 0 0 n * (((Real.log (n : ℝ) - L) / L : ℝ) : ℂ)) := by
            push_cast; field_simp [show (L : ℂ) ≠ 0 by exact_mod_cast hL_pos.ne']; ring
          rw [hrew, norm_neg, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (hlog_step n hn).1 hL_pos.le)]
      _ ≤ (Δ / (X * L ^ 2)) * ∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊,
            ‖rayPrimeCoeff χ 0 0 n‖ * Real.log (n : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun n hn => ?_
          have hstep := hlog_step n hn
          have hlogn_geL : L ≤ Real.log (n : ℝ) := by linarith
          have hrat : (Real.log (n : ℝ) - L) / L ≤ (Δ / (X * L ^ 2)) * Real.log (n : ℝ) := by
            calc (Real.log (n : ℝ) - L) / L ≤ (Δ / X) / L :=
                  div_le_div_of_nonneg_right hstep.2 hL_pos.le
              _ = (Δ / (X * L ^ 2)) * L := by field_simp [hX_pos.ne', hL_pos.ne']
              _ ≤ (Δ / (X * L ^ 2)) * Real.log (n : ℝ) :=
                  mul_le_mul_of_nonneg_left hlogn_geL (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hrat (norm_nonneg (rayPrimeCoeff χ 0 0 n))
          linarith
      _ ≤ (3 * C_M * X / L ^ B + Δ) * (Δ / (X * L ^ 2)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsum_pos (by positivity)
  have hmain_div : ‖(rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) / (L : ℂ) - ((Δ / L : ℝ) : ℂ)‖ ≤
      3 * C_M * X / L ^ B := by
    have hrew : (rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) / (L : ℂ) - ((Δ / L : ℝ) : ℂ) =
        ((rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) - (Δ : ℂ)) / (L : ℂ) := by
      push_cast; field_simp [show (L : ℂ) ≠ 0 by exact_mod_cast hL_pos.ne']
    rw [hrew, norm_div, Complex.norm_real, Real.norm_of_nonneg hL_pos.le]
    calc ‖(rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) - (Δ : ℂ)‖ / L
        ≤ (3 * C_M * X / L ^ B) / L := div_le_div_of_nonneg_right hth_diff hL_pos.le
      _ ≤ 3 * C_M * X / L ^ B := div_le_self (by positivity) (by linarith)
  have hsp : rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X - ((Δ / L : ℝ) : ℂ) =
      ((rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X) - (rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) / (L : ℂ)) +
      ((rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) / (L : ℂ) - ((Δ / L : ℝ) : ℂ)) := by ring
  rw [hsp]
  have htri := (norm_add_le _ _).trans (add_le_add hlog_err hmain_div)
  have hcross : (3 * C_M * X / L ^ B + Δ) * (Δ / (X * L ^ 2)) ≤
      C_M * X / L ^ B + Δ ^ 2 / (X * L ^ 2) := by
    have h1 : Δ / (X * L ^ 2) ≤ 1 / 3 := by
      have hL2 : (16 : ℝ) ≤ L ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : (3 * C_M * X / L ^ B) * (Δ / (X * L ^ 2)) ≤ C_M * X / L ^ B := by
      calc (3 * C_M * X / L ^ B) * (Δ / (X * L ^ 2))
          ≤ (3 * C_M * X / L ^ B) * (1 / 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C_M * X / L ^ B := by ring
    have h3 : Δ * (Δ / (X * L ^ 2)) = Δ ^ 2 / (X * L ^ 2) := by ring
    linarith
  have hfinal : 4 * C_M * X / L ^ B + Δ ^ 2 / (X * L ^ 2) ≤
      C_tr * (X / L ^ B + Δ ^ 2 / (X * L ^ 2)) := by
    dsimp only [C_tr]
    have h1 : 0 ≤ X / L ^ B := by positivity
    have h2 : 0 ≤ Δ ^ 2 / (X * L ^ 2) := by positivity
    have h3 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h4 : 4 * C_M * X / L ^ B = 4 * C_M * (X / L ^ B) := by ring
    rw [h4]; nlinarith
  have hadd : C_M * X / L ^ B + 3 * C_M * X / L ^ B = 4 * C_M * X / L ^ B := by ring
  linarith

/-! ### 5. Unconditional `QuantPITBoundsSW` Instance -/

/-- **Unconditional Siegel-Walfisz Quantitative Prime Ideal Theorem Package**:
    packages all four arbitrary-power, modulus-uniform bounds into `QuantPITBoundsSW`. -/
theorem quantPITBoundsSW_unconditional : QuantPITBoundsSW where
  cubicTheta_quant := cubicTheta_quant_sw
  rayTheta_quant_sw := rayTheta_quant_sw
  rayPi_nontrivial_sw := rayPi_nontrivial_sw
  rayPi_short_trivial_sw := rayPi_short_trivial_sw

end

end HeathBrown2001
