import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.SplitData
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Inner2
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Inner3
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Inner4
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Cores
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Analytic

noncomputable section
namespace DualSmale.Sec6

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

/-- Isolated arithmetic budget for Regime 3 (`k > 10^15`, `k ≤ 10^(-40) d`, `d ≥ 10^100`). -/
lemma r3_scale_arith {d N k : ℕ}
    (hd_big : (10 : ℝ) ^ 100 ≤ (d : ℝ))
    (hk_big : 10 ^ 15 < k)
    (hk_le : (k : ℝ) ≤ (10 : ℝ)⁻¹ ^ 40 * (d : ℝ))
    (hN_ge : (1 - 2 * (10 : ℝ)⁻¹ ^ 40) * (d : ℝ) ≤ (N : ℝ))
    (hN_le_d : (N : ℝ) ≤ (d : ℝ)) :
    let h₀ : ℝ := (10 : ℝ)⁻¹ ^ 3
    let R₀ : ℝ := h₀ * (N : ℝ) / 100
    let ϱ₁ : ℝ := (10 : ℝ)⁻¹ ^ 9
    let R₁ : ℝ := ϱ₁ * (N : ℝ)
    let ρ_in : ℝ := (10 : ℝ) ^ 10 * (k : ℝ) * (1 + Real.log ((N : ℝ) / (k : ℝ)))
    let δ : ℝ := 1 / 100
    let ε₁ : ℝ := (10 : ℝ)⁻¹ ^ 7
    (0 : ℝ) < (k : ℝ) ∧
    (0 : ℝ) < (N : ℝ) ∧
    16 * (3 : ℝ) ^ 2 ≤ (N : ℝ) ∧
    (k : ℝ) / (N : ℝ) ≤ 2 * (10 : ℝ)⁻¹ ^ 40 ∧
    1 ≤ Real.log ((N : ℝ) / (k : ℝ)) ∧
    ((k : ℝ) / (N : ℝ)) * (1 + Real.log ((N : ℝ) / (k : ℝ))) ≤ (10 : ℝ)⁻¹ ^ 28 ∧
    ((k : ℝ) / (N : ℝ)) * (1 + Real.log ((N : ℝ) / (k : ℝ))) ^ 2 ≤ (10 : ℝ)⁻¹ ^ 18 ∧
    0 < ρ_in ∧
    (10 : ℝ) ^ 7 * ρ_in < R₁ / 2 ∧
    64 * R₁ < R₀ ∧
    2 * ρ_in < R₀ ∧
    ((1 + 5 * ((1 : ℝ) + 1)) + 3 * ((1 : ℝ) + 1) * Real.log (7200 * Real.exp 1 / δ)) * ε₁ < Real.sin δ / 2 ∧
    1 + (199 / 100 : ℝ) * ((k : ℝ) / (N : ℝ)) ≤
      (((N + k + 1 : ℕ) : ℝ) ^ 2) / (((N : ℝ) + 1 + (10 : ℝ)⁻¹ ^ 19) ^ 2) := by
  intro h₀ R₀ ϱ₁ R₁ ρ_in δ ε₁
  have hk_ge : (10 : ℝ) ^ 15 < (k : ℝ) := by exact_mod_cast hk_big
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk_ge
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (by positivity) hd_big
  have hN_ge_half : (1 / 2 : ℝ) * (d : ℝ) ≤ (N : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - 2 * (10 : ℝ)⁻¹ ^ 40 := by norm_num
    exact le_trans (mul_le_mul_of_nonneg_right h1 hd_pos.le) hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge_half
  have hN_ge_big : (10 : ℝ) ^ 99 ≤ (N : ℝ) := by
    have h1 : (10 : ℝ) ^ 99 ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ 100 := by norm_num
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hd_big (by norm_num)) hN_ge_half)
  have hN_ge144 : 16 * (3 : ℝ) ^ 2 ≤ (N : ℝ) := le_trans (by norm_num) hN_ge_big
  have hkN_le : (k : ℝ) / (N : ℝ) ≤ 2 * (10 : ℝ)⁻¹ ^ 40 := by
    rw [div_le_iff₀ hN_pos]
    calc (k : ℝ) ≤ (10 : ℝ)⁻¹ ^ 40 * (d : ℝ) := hk_le
      _ = 2 * (10 : ℝ)⁻¹ ^ 40 * ((1 / 2 : ℝ) * (d : ℝ)) := by ring
      _ ≤ 2 * (10 : ℝ)⁻¹ ^ 40 * (N : ℝ) := mul_le_mul_of_nonneg_left hN_ge_half (by positivity)
  have hNk_ge : 5 * (10 : ℝ) ^ 39 ≤ (N : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have h1 : (5 * (10 : ℝ) ^ 39) * (2 * (10 : ℝ)⁻¹ ^ 40) = 1 := by norm_num
    have h2 : (k : ℝ) ≤ 2 * (10 : ℝ)⁻¹ ^ 40 * (N : ℝ) := (div_le_iff₀ hN_pos).mp hkN_le
    calc 5 * (10 : ℝ) ^ 39 * (k : ℝ) ≤ 5 * (10 : ℝ) ^ 39 * (2 * (10 : ℝ)⁻¹ ^ 40 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (5 * (10 : ℝ) ^ 39 * (2 * (10 : ℝ)⁻¹ ^ 40)) * (N : ℝ) := by ring
      _ = (N : ℝ) := by rw [h1, one_mul]
  have hlog_ge1 : 1 ≤ Real.log ((N : ℝ) / (k : ℝ)) := by
    have he3 : Real.exp 1 ≤ 5 * (10 : ℝ) ^ 39 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      exact le_trans h1.le (by norm_num)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans he3 hNk_ge)
  -- Fourth-root bound: `log(N/k) ≤ 4 * (N/k)^(1/4)` via nested `Real.sqrt`.
  set r2 : ℝ := Real.sqrt ((N : ℝ) / (k : ℝ))
  set r4 : ℝ := Real.sqrt r2
  have hNk_pos : 0 < (N : ℝ) / (k : ℝ) := div_pos hN_pos hk_pos
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr hNk_pos
  have hr4_pos : 0 < r4 := Real.sqrt_pos.mpr hr2_pos
  have hr2_sq : r2 ^ 2 = (N : ℝ) / (k : ℝ) := Real.sq_sqrt hNk_pos.le
  have hr4_sq : r4 ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
  have hlog_le_4r4 : Real.log ((N : ℝ) / (k : ℝ)) ≤ 4 * r4 := by
    have h1 : Real.log ((N : ℝ) / (k : ℝ)) = 4 * Real.log r4 := by
      rw [← hr2_sq, Real.log_pow, ← hr4_sq, Real.log_pow]; push_cast; ring
    rw [h1]
    have h2 : Real.log r4 ≤ r4 - 1 := Real.log_le_sub_one_of_pos hr4_pos
    linarith only [h2]
  have hr2_ge : 7 * (10 : ℝ) ^ 19 ≤ r2 := by
    have hsq : (7 * (10 : ℝ) ^ 19) ^ 2 ≤ r2 ^ 2 := by
      rw [hr2_sq]; exact le_trans (by norm_num) hNk_ge
    nlinarith only [hsq, hr2_pos]
  have hr4_ge : 8 * (10 : ℝ) ^ 9 ≤ r4 := by
    have hsq : (8 * (10 : ℝ) ^ 9) ^ 2 ≤ r4 ^ 2 := by
      rw [hr4_sq]; exact le_trans (by norm_num) hr2_ge
    nlinarith only [hsq, hr4_pos]
  have hr2_inv : r2⁻¹ ≤ (7 * (10 : ℝ) ^ 19)⁻¹ := inv_anti₀ (by positivity) hr2_ge
  have hr4_inv : r4⁻¹ ≤ (8 * (10 : ℝ) ^ 9)⁻¹ := inv_anti₀ (by positivity) hr4_ge
  have h1log_le : 1 + Real.log ((N : ℝ) / (k : ℝ)) ≤ 5 * r4 := by
    have h1 : (1 : ℝ) ≤ r4 := le_trans (by norm_num) hr4_ge
    linarith only [hlog_le_4r4, h1]
  have heq_kN : (k : ℝ) / (N : ℝ) = (r2 * r4 * r4)⁻¹ := by
    have hprod : r2 * r4 * r4 = (N : ℝ) / (k : ℝ) := by
      calc r2 * r4 * r4 = r2 * r4 ^ 2 := by ring
        _ = r2 * r2 := by rw [hr4_sq]
        _ = r2 ^ 2 := by ring
        _ = (N : ℝ) / (k : ℝ) := hr2_sq
    rw [hprod, inv_div]
  have hkN_log1 : ((k : ℝ) / (N : ℝ)) * (1 + Real.log ((N : ℝ) / (k : ℝ))) ≤ (10 : ℝ)⁻¹ ^ 28 := by
    calc ((k : ℝ) / (N : ℝ)) * (1 + Real.log ((N : ℝ) / (k : ℝ)))
        ≤ ((k : ℝ) / (N : ℝ)) * (5 * r4) := mul_le_mul_of_nonneg_left h1log_le (by positivity)
      _ = 5 * (r2⁻¹ * r4⁻¹) := by rw [heq_kN]; field_simp [hr2_pos.ne', hr4_pos.ne']
      _ ≤ 5 * ((7 * (10 : ℝ) ^ 19)⁻¹ * (8 * (10 : ℝ) ^ 9)⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul hr2_inv hr4_inv (inv_nonneg.mpr hr4_pos.le) (by positivity)
      _ ≤ (10 : ℝ)⁻¹ ^ 28 := by norm_num
  have hkN_log2 : ((k : ℝ) / (N : ℝ)) * (1 + Real.log ((N : ℝ) / (k : ℝ))) ^ 2 ≤ (10 : ℝ)⁻¹ ^ 18 := by
    have hsq : (1 + Real.log ((N : ℝ) / (k : ℝ))) ^ 2 ≤ (5 * r4) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hlog_ge1]) h1log_le 2
    calc ((k : ℝ) / (N : ℝ)) * (1 + Real.log ((N : ℝ) / (k : ℝ))) ^ 2
        ≤ ((k : ℝ) / (N : ℝ)) * (5 * r4) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 25 * r2⁻¹ := by rw [heq_kN]; field_simp [hr2_pos.ne', hr4_pos.ne']; ring
      _ ≤ 25 * (7 * (10 : ℝ) ^ 19)⁻¹ := mul_le_mul_of_nonneg_left hr2_inv (by norm_num)
      _ ≤ (10 : ℝ)⁻¹ ^ 18 := by norm_num
  have hρ_in_pos : 0 < ρ_in := by
    dsimp [ρ_in]; have : (0 : ℝ) < 1 + Real.log ((N : ℝ) / (k : ℝ)) := by linarith only [hlog_ge1]
    positivity
  have hρ_in_le : ρ_in ≤ (10 : ℝ)⁻¹ ^ 18 * (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hkN_log1 hN_pos.le
    have h2 : ((k : ℝ) / (N : ℝ)) * (1 + Real.log ((N : ℝ) / (k : ℝ))) * (N : ℝ) =
        (k : ℝ) * (1 + Real.log ((N : ℝ) / (k : ℝ))) := by field_simp [hN_pos.ne']
    rw [h2] at h1
    dsimp [ρ_in]
    calc (10 : ℝ) ^ 10 * (k : ℝ) * (1 + Real.log ((N : ℝ) / (k : ℝ)))
        = (10 : ℝ) ^ 10 * ((k : ℝ) * (1 + Real.log ((N : ℝ) / (k : ℝ)))) := by ring
      _ ≤ (10 : ℝ) ^ 10 * ((10 : ℝ)⁻¹ ^ 28 * (N : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (10 : ℝ)⁻¹ ^ 18 * (N : ℝ) := by ring
  have h1e7_ρ : (10 : ℝ) ^ 7 * ρ_in < R₁ / 2 := by
    dsimp [R₁, ϱ₁]
    have h1 : (10 : ℝ) ^ 7 * ρ_in ≤ (10 : ℝ)⁻¹ ^ 11 * (N : ℝ) := by
      calc (10 : ℝ) ^ 7 * ρ_in ≤ (10 : ℝ) ^ 7 * ((10 : ℝ)⁻¹ ^ 18 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hρ_in_le (by positivity)
        _ = (10 : ℝ)⁻¹ ^ 11 * (N : ℝ) := by ring
    have h2 : (10 : ℝ)⁻¹ ^ 11 < (10 : ℝ)⁻¹ ^ 9 / 2 := by norm_num
    calc (10 : ℝ) ^ 7 * ρ_in ≤ (10 : ℝ)⁻¹ ^ 11 * (N : ℝ) := h1
      _ < ((10 : ℝ)⁻¹ ^ 9 / 2) * (N : ℝ) := mul_lt_mul_of_pos_right h2 hN_pos
      _ = (10 : ℝ)⁻¹ ^ 9 * (N : ℝ) / 2 := by ring
  have h64R1 : 64 * R₁ < R₀ := by
    dsimp [R₁, ϱ₁, R₀, h₀]
    have h1 : 64 * (10 : ℝ)⁻¹ ^ 9 < (10 : ℝ)⁻¹ ^ 3 / 100 := by norm_num
    calc 64 * ((10 : ℝ)⁻¹ ^ 9 * (N : ℝ)) = (64 * (10 : ℝ)⁻¹ ^ 9) * (N : ℝ) := by ring
      _ < ((10 : ℝ)⁻¹ ^ 3 / 100) * (N : ℝ) := mul_lt_mul_of_pos_right h1 hN_pos
      _ = (10 : ℝ)⁻¹ ^ 3 * (N : ℝ) / 100 := by ring
  have h2ρR0 : 2 * ρ_in < R₀ := by
    have h1 : 2 * ρ_in < (10 : ℝ) ^ 7 * ρ_in :=
      mul_lt_mul_of_pos_right (by norm_num) hρ_in_pos
    have h2 : R₁ / 2 < 64 * R₁ := by dsimp [R₁, ϱ₁]; linarith [mul_pos (by positivity : (0 : ℝ) < (10 : ℝ)⁻¹ ^ 9) hN_pos]
    exact lt_trans (lt_trans h1 h1e7_ρ) (lt_trans h2 h64R1)
  have hε_small : ((1 + 5 * ((1 : ℝ) + 1)) + 3 * ((1 : ℝ) + 1) * Real.log (7200 * Real.exp 1 / δ)) * ε₁ <
      Real.sin δ / 2 := by
    have hlog_le : Real.log (7200 * Real.exp 1 / δ) ≤ 20 := by
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he20 : (2.7 : ℝ) ^ 20 ≤ Real.exp 20 := by
        have h20 : Real.exp 20 = (Real.exp 1) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h20]; exact pow_le_pow_left₀ (by norm_num) h27 20
      have harg : 7200 * Real.exp 1 / δ ≤ Real.exp 20 := by
        dsimp [δ]
        have h1 : 7200 * Real.exp 1 / (1 / 100 : ℝ) ≤ 7200 * 3 / (1 / 100 : ℝ) := by linarith only [he3]
        have h2 : (7200 * 3 / (1 / 100 : ℝ)) ≤ (2.7 : ℝ) ^ 20 := by norm_num
        linarith only [h1, h2, he20]
      calc Real.log (7200 * Real.exp 1 / δ) ≤ Real.log (Real.exp 20) := Real.log_le_log (by dsimp [δ]; positivity) harg
        _ = 20 := Real.log_exp 20
    have hsin_ge : (1 / 200 : ℝ) ≤ Real.sin δ := by
      dsimp [δ]
      have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 100)
      linarith only [h]
    dsimp [ε₁]
    nlinarith only [hlog_le, hsin_ge]
  have hZ_sq_ratio : 1 + (199 / 100 : ℝ) * ((k : ℝ) / (N : ℝ)) ≤
      (((N + k + 1 : ℕ) : ℝ) ^ 2) / (((N : ℝ) + 1 + (10 : ℝ)⁻¹ ^ 19) ^ 2) := by
    have hden_pos : 0 < ((N : ℝ) + 1 + (10 : ℝ)⁻¹ ^ 19) ^ 2 := by positivity
    rw [le_div_iff₀ hden_pos]
    push_cast
    have hden_le : (N : ℝ) + 1 + (10 : ℝ)⁻¹ ^ 19 ≤ (N : ℝ) + 2 := by
      linarith only [show (10 : ℝ)⁻¹ ^ 19 ≤ (1 : ℝ) by norm_num]
    have hden_sq : ((N : ℝ) + 1 + (10 : ℝ)⁻¹ ^ 19) ^ 2 ≤ ((N : ℝ) + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hden_le 2
    have hlhs : (1 + (199 / 100 : ℝ) * ((k : ℝ) / (N : ℝ))) * ((N : ℝ) + 1 + (10 : ℝ)⁻¹ ^ 19) ^ 2 ≤
        (1 + (199 / 100 : ℝ) * ((k : ℝ) / (N : ℝ))) * ((N : ℝ) + 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hden_sq (by positivity)
    refine hlhs.trans ?_
    have hdiff : ((N : ℝ) + (k : ℝ) + 1) ^ 2 - (1 + (199 / 100 : ℝ) * ((k : ℝ) / (N : ℝ))) * ((N : ℝ) + 2) ^ 2 =
        (N : ℝ)⁻¹ * ((1 / 100 : ℝ) * (N : ℝ) ^ 2 * (k : ℝ) - 2 * (N : ℝ) ^ 2 +
          (N : ℝ) * (k : ℝ) ^ 2 - (596 / 100 : ℝ) * (N : ℝ) * (k : ℝ) - 3 * (N : ℝ) - (796 / 100 : ℝ) * (k : ℝ)) := by
      field_simp [hN_pos.ne']; ring
    have hk_ge_10000 : (10000 : ℝ) ≤ (k : ℝ) := le_trans (by norm_num) hk_ge.le
    have hN_ge_10000 : (10000 : ℝ) ≤ (N : ℝ) := le_trans (by norm_num) hN_ge_big
    have hpos_num : 0 ≤ (1 / 100 : ℝ) * (N : ℝ) ^ 2 * (k : ℝ) - 2 * (N : ℝ) ^ 2 +
        (N : ℝ) * (k : ℝ) ^ 2 - (596 / 100 : ℝ) * (N : ℝ) * (k : ℝ) - 3 * (N : ℝ) - (796 / 100 : ℝ) * (k : ℝ) := by
      have h1 : 2 * (N : ℝ) ^ 2 ≤ (1 / 400 : ℝ) * (N : ℝ) ^ 2 * (k : ℝ) := by nlinarith only [hk_ge_10000, hN_pos]
      have h2 : (596 / 100 : ℝ) * (N : ℝ) * (k : ℝ) ≤ (1 / 400 : ℝ) * (N : ℝ) ^ 2 * (k : ℝ) := by
        have hcoef : (596 / 100 : ℝ) ≤ (1 / 400 : ℝ) * (N : ℝ) := by linarith only [hN_ge_10000]
        calc (596 / 100 : ℝ) * (N : ℝ) * (k : ℝ)
            = (596 / 100 : ℝ) * ((N : ℝ) * (k : ℝ)) := by ring
          _ ≤ ((1 / 400 : ℝ) * (N : ℝ)) * ((N : ℝ) * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoef (mul_nonneg hN_pos.le hk_pos.le)
          _ = (1 / 400 : ℝ) * (N : ℝ) ^ 2 * (k : ℝ) := by ring
      have h3 : 3 * (N : ℝ) + (796 / 100 : ℝ) * (k : ℝ) ≤ (1 / 400 : ℝ) * (N : ℝ) ^ 2 * (k : ℝ) := by
        have ha : 3 * (N : ℝ) ≤ (1 / 800 : ℝ) * (N : ℝ) ^ 2 * (k : ℝ) := by
          have : (3 : ℝ) ≤ (1 / 800 : ℝ) * (N : ℝ) * (k : ℝ) := by nlinarith only [hN_ge_10000, hk_ge_10000]
          nlinarith only [this, hN_pos]
        have hb : (796 / 100 : ℝ) * (k : ℝ) ≤ (1 / 800 : ℝ) * (N : ℝ) ^ 2 * (k : ℝ) := by
          have : (796 / 100 : ℝ) ≤ (1 / 800 : ℝ) * (N : ℝ) ^ 2 := by nlinarith only [hN_ge_10000]
          nlinarith only [this, hk_pos]
        linarith only [ha, hb]
      nlinarith only [h1, h2, h3, hN_pos, hk_pos]
    have hdiff_nn : 0 ≤ ((N : ℝ) + (k : ℝ) + 1) ^ 2 -
        (1 + (199 / 100 : ℝ) * ((k : ℝ) / (N : ℝ))) * ((N : ℝ) + 2) ^ 2 := by
      rw [hdiff]; exact mul_nonneg (inv_nonneg.mpr hN_pos.le) hpos_num
    linarith only [hdiff_nn]
  exact ⟨hk_pos, hN_pos, hN_ge144, hkN_le, hlog_ge1, hkN_log1, hkN_log2,
    hρ_in_pos, h1e7_ρ, h64R1, h2ρR0, hε_small, hZ_sq_ratio⟩

/-- Convexity of `quadMajorant N v` along a straight segment `[(1-u) z₁ + u z₂]`. -/
lemma quadMajorant_convex_segment {N : ℕ} {v : ℝ} (hv : 0 ≤ v) (z₁ z₂ : ℂ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    quadMajorant N v ((1 - (u : ℂ)) * z₁ + (u : ℂ) * z₂) ≤ max (quadMajorant N v z₁) (quadMajorant N v z₂) := by
  unfold quadMajorant
  set z : ℂ := (1 - (u : ℂ)) * z₁ + (u : ℂ) * z₂
  have hre : z.re = (1 - u) * z₁.re + u * z₂.re := by
    dsimp [z]; simp [Complex.add_re, Complex.mul_re, Complex.sub_re]
  have hnorm_sq : ‖z‖ ^ 2 ≤ (1 - u) * ‖z₁‖ ^ 2 + u * ‖z₂‖ ^ 2 := by
    have hdiff : (1 - u) * ‖z₁‖ ^ 2 + u * ‖z₂‖ ^ 2 - ‖z‖ ^ 2 = u * (1 - u) * ‖z₁ - z₂‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, z,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im]
      ring
    have hnn : 0 ≤ u * (1 - u) * ‖z₁ - z₂‖ ^ 2 :=
      mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) (sq_nonneg _)
    linarith only [hdiff, hnn]
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hconv : -(N : ℝ) * z.re + (N : ℝ) * (1 + v) * ‖z‖ ^ 2 / 2 ≤
      (1 - u) * (-(N : ℝ) * z₁.re + (N : ℝ) * (1 + v) * ‖z₁‖ ^ 2 / 2) +
      u * (-(N : ℝ) * z₂.re + (N : ℝ) * (1 + v) * ‖z₂‖ ^ 2 / 2) := by
    rw [hre]
    have h1 : (N : ℝ) * (1 + v) * ‖z‖ ^ 2 / 2 ≤ (N : ℝ) * (1 + v) * ((1 - u) * ‖z₁‖ ^ 2 + u * ‖z₂‖ ^ 2) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_sq (mul_nonneg hN_nn (by linarith only [hv]))) (by norm_num)
    linarith only [h1]
  have hm1 := le_max_left (-(N : ℝ) * z₁.re + (N : ℝ) * (1 + v) * ‖z₁‖ ^ 2 / 2) (-(N : ℝ) * z₂.re + (N : ℝ) * (1 + v) * ‖z₂‖ ^ 2 / 2)
  have hm2 := le_max_right (-(N : ℝ) * z₁.re + (N : ℝ) * (1 + v) * ‖z₁‖ ^ 2 / 2) (-(N : ℝ) * z₂.re + (N : ℝ) * (1 + v) * ‖z₂‖ ^ 2 / 2)
  have h4 : (1 - u) * (-(N : ℝ) * z₁.re + (N : ℝ) * (1 + v) * ‖z₁‖ ^ 2 / 2) +
      u * (-(N : ℝ) * z₂.re + (N : ℝ) * (1 + v) * ‖z₂‖ ^ 2 / 2) ≤
      (1 - u) * max (-(N : ℝ) * z₁.re + (N : ℝ) * (1 + v) * ‖z₁‖ ^ 2 / 2) (-(N : ℝ) * z₂.re + (N : ℝ) * (1 + v) * ‖z₂‖ ^ 2 / 2) +
      u * max (-(N : ℝ) * z₁.re + (N : ℝ) * (1 + v) * ‖z₁‖ ^ 2 / 2) (-(N : ℝ) * z₂.re + (N : ℝ) * (1 + v) * ‖z₂‖ ^ 2 / 2) :=
    (add_le_add (mul_le_mul_of_nonneg_left hm1 (sub_nonneg.mpr hu.2)) (mul_le_mul_of_nonneg_left hm2 hu.1))
  have hm_eq : (1 - u) * max (-(N : ℝ) * z₁.re + (N : ℝ) * (1 + v) * ‖z₁‖ ^ 2 / 2) (-(N : ℝ) * z₂.re + (N : ℝ) * (1 + v) * ‖z₂‖ ^ 2 / 2) +
      u * max (-(N : ℝ) * z₁.re + (N : ℝ) * (1 + v) * ‖z₁‖ ^ 2 / 2) (-(N : ℝ) * z₂.re + (N : ℝ) * (1 + v) * ‖z₂‖ ^ 2 / 2) =
      max (-(N : ℝ) * z₁.re + (N : ℝ) * (1 + v) * ‖z₁‖ ^ 2 / 2) (-(N : ℝ) * z₂.re + (N : ℝ) * (1 + v) * ‖z₂‖ ^ 2 / 2) := by ring
  exact hconv.trans (h4.trans_eq hm_eq)

/-- Straight-line FTC bound on `factoredAntideriv α x z₂ - factoredAntideriv α x z₁`. -/
lemma factoredAntideriv_sub_norm_le_segment {N k : ℕ} (hN : 1 ≤ N)
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1)
    (x : Fin k → ℂ) (hx_ne : ∀ i, x i ≠ 0)
    (z₁ z₂ : ℂ) {M : ℝ}
    (hquad : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      let v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
      quadMajorant N v ((1 - (u : ℂ)) * z₁ + (u : ℂ) * z₂) ≤ -M)
    (hz_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖(1 - (u : ℂ)) * z₁ + (u : ℂ) * z₂‖ ≤ 2) :
    ‖factoredAntideriv α x z₂ - factoredAntideriv α x z₁‖ ≤
      ‖z₂ - z₁‖ * Real.exp (-M + lambdaCount N k x (2 * (N : ℝ))) := by
  let γ : ℝ → ℂ := fun u => (1 - (u : ℂ)) * z₁ + (u : ℂ) * z₂
  let f' : ℝ → ℂ := fun u => outerProd α (γ u) * innerProd x (γ u) * (z₂ - z₁)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (z₂ - z₁) u := fun u => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (1 - (t : ℂ)) * z₁ + (t : ℂ) * z₂)
        ((0 - 1) * z₁ + 1 * z₂) u :=
      (((hasDerivAt_const u (1 : ℂ)).sub h1).mul_const z₁).add (h1.mul_const z₂)
    convert h2 using 1; ring
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => factoredAntideriv α x (γ t)) (f' u) u := fun u _ => by
    have hc := (factoredAntideriv_hasDerivAt α x (γ u)).2
    have hcomp := (hc.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u (hγ_deriv u)
    simpa [f', Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hcomp
  have hf'_cont : Continuous f' := by
    unfold f' γ outerProd innerProd; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf'_cont.intervalIntegrable 0 1)
  have hγ0 : γ 0 = z₁ := by simp [γ]
  have hγ1 : γ 1 = z₂ := by simp [γ]
  rw [hγ0, hγ1] at hftc
  rw [← hftc]
  have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ‖f' u‖ ≤ ‖z₂ - z₁‖ * Real.exp (-M + lambdaCount N k x (2 * (N : ℝ))) := by
    intro u hu
    have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hB := outerProd_norm_le_exp_quadMajorant hN α hmean (γ u)
    have hq := hquad u hu_Icc
    have hB_le : ‖outerProd α (γ u)‖ ≤ Real.exp (-M) := hB.trans (Real.exp_le_exp.mpr hq)
    have hE := (innerProd_norm_bounds hN x hx_ne (γ u)).1
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hLam_mono : lambdaCount N k x ((N : ℝ) * ‖γ u‖) ≤ lambdaCount N k x (2 * (N : ℝ)) := by
      unfold lambdaCount
      refine Finset.sum_le_sum fun i _ => ?_
      have hNx_pos : 0 < (N : ℝ) * ‖x i‖ := mul_pos (Nat.cast_pos.mpr (by omega)) (norm_pos_iff.mpr (hx_ne i))
      apply Real.log_le_log (by positivity)
      have hle : (N : ℝ) * ‖γ u‖ ≤ 2 * (N : ℝ) := by
        have h1 := hz_le u hu_Icc; nlinarith only [h1, hN_nn]
      linarith [div_le_div_of_nonneg_right hle hNx_pos.le]
    have hE_le : ‖innerProd x (γ u)‖ ≤ Real.exp (lambdaCount N k x (2 * (N : ℝ))) :=
      hE.trans (Real.exp_le_exp.mpr hLam_mono)
    dsimp [f']
    rw [norm_mul, norm_mul, Real.exp_add]
    calc ‖outerProd α (γ u)‖ * ‖innerProd x (γ u)‖ * ‖z₂ - z₁‖
        ≤ Real.exp (-M) * Real.exp (lambdaCount N k x (2 * (N : ℝ))) * ‖z₂ - z₁‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hB_le hE_le (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
      _ = ‖z₂ - z₁‖ * (Real.exp (-M) * Real.exp (lambdaCount N k x (2 * (N : ℝ)))) := by ring
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖z₂ - z₁‖ * Real.exp (-M + lambdaCount N k x (2 * (N : ℝ)))) (f := f')
    (fun u hu => hpt u (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hu))
  simpa using hbd

/-- Universal counting bound on `lambdaCount` for Regime 3. -/
lemma r3_lambda_le_klog {d : ℕ} {c : Fin (d - 1) → ℂ} {A_d u₀ : ℂ}
    (S : Sec6SplitData d c A_d u₀) (hk_big : 10 ^ 15 < S.k)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_le : ρ ≤ 2 * (S.N : ℝ)) :
    lambdaCount S.N S.k S.x ρ ≤ 10 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := by
  have hk1 : 1 ≤ S.k := by omega
  have hN1 : 1 ≤ S.N := by have := S.hN_ge2; omega
  have hN_le_d : (S.N : ℝ) ≤ (d : ℝ) := by
    have : S.N ≤ d := by have := S.hNk; omega
    exact_mod_cast this
  obtain ⟨hk_pos, hN_pos, _, hkN_le, hlog_ge1, _, _, _, _, _, _, _, _⟩ :=
    r3_scale_arith S.hd_big hk_big S.hk_le S.hN_ge hN_le_d
  have h1 := lemma_6_2_counting_Lambda_bound S.k S.N hk1 hN1 (1 / 400) ρ (by norm_num) hρ0
    (fun i => ‖S.x i‖) (fun i => norm_pos_iff.mpr (S.hx_ne i)) S.hsqrt_sorted
  have harg : 1 + ρ * (S.N : ℝ) / ((1 / 400 : ℝ) * (S.k : ℝ) ^ 2) ≤ 900 * ((S.N : ℝ) / (S.k : ℝ)) ^ 2 := by
    have hNk_ge1 : 1 ≤ ((S.N : ℝ) / (S.k : ℝ)) ^ 2 := by
      have hNk1 : 1 ≤ (S.N : ℝ) / (S.k : ℝ) := by
        rw [one_le_div hk_pos]
        have hle := (div_le_iff₀ hN_pos).mp hkN_le
        have h2 : 2 * (10 : ℝ)⁻¹ ^ 40 ≤ 1 := by norm_num
        nlinarith only [hle, h2, hN_pos]
      nlinarith only [hNk1]
    have hterm : ρ * (S.N : ℝ) / ((1 / 400 : ℝ) * (S.k : ℝ) ^ 2) ≤ 800 * ((S.N : ℝ) / (S.k : ℝ)) ^ 2 := by
      have h2 : ρ * (S.N : ℝ) ≤ 2 * (S.N : ℝ) * (S.N : ℝ) := mul_le_mul_of_nonneg_right hρ_le hN_pos.le
      calc ρ * (S.N : ℝ) / ((1 / 400 : ℝ) * (S.k : ℝ) ^ 2)
          ≤ (2 * (S.N : ℝ) * (S.N : ℝ)) / ((1 / 400 : ℝ) * (S.k : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ = 800 * ((S.N : ℝ) / (S.k : ℝ)) ^ 2 := by field_simp [hk_pos.ne']; ring
    linarith only [hNk_ge1, hterm]
  have hlog_le : Real.log (1 + ρ * (S.N : ℝ) / ((1 / 400 : ℝ) * (S.k : ℝ) ^ 2)) ≤
      7 + 2 * Real.log ((S.N : ℝ) / (S.k : ℝ)) := by
    have h900 : Real.log 900 ≤ 7 := by
      have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h7 : (900 : ℝ) ≤ Real.exp 7 := by
        have he7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he7]
        have := pow_le_pow_left₀ (by norm_num) h27 7
        norm_num at this; linarith
      calc Real.log 900 ≤ Real.log (Real.exp 7) := Real.log_le_log (by norm_num) h7
        _ = 7 := Real.log_exp 7
    calc Real.log (1 + ρ * (S.N : ℝ) / ((1 / 400 : ℝ) * (S.k : ℝ) ^ 2))
        ≤ Real.log (900 * ((S.N : ℝ) / (S.k : ℝ)) ^ 2) := Real.log_le_log (by positivity) harg
      _ = Real.log 900 + 2 * Real.log ((S.N : ℝ) / (S.k : ℝ)) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ 7 + 2 * Real.log ((S.N : ℝ) / (S.k : ℝ)) := by linarith only [h900]
  unfold lambdaCount
  calc (∑ j : Fin S.k, Real.log (1 + ρ / ((S.N : ℝ) * ‖S.x j‖)))
      ≤ (S.k : ℝ) * (2 + Real.log (1 + ρ * (S.N : ℝ) / ((1 / 400 : ℝ) * (S.k : ℝ) ^ 2))) := h1
    _ ≤ (S.k : ℝ) * (2 + (7 + 2 * Real.log ((S.N : ℝ) / (S.k : ℝ)))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlog_le]) hk_pos.le
    _ ≤ 10 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := by
        nlinarith only [hk_pos, hlog_ge1]

/-- Cubic remainder bound `‖-log(1 - u) - u - u^2/2‖ ≤ ‖u‖^3` for `‖u‖ ≤ 1/2`. -/
lemma r3_log_one_sub_cubic {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - u) - u - u ^ 2 / 2‖ ≤ ‖u‖ ^ 3 := by
  let g : ℝ → ℂ := fun t => -Complex.log (1 - (t : ℂ) * u) - (t : ℂ) * u - ((t : ℂ) * u) ^ 2 / 2
  let g' : ℝ → ℂ := fun t => (t : ℂ) ^ 2 * u ^ 3 / (1 - (t : ℂ) * u)
  have hre : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ (1 - (t : ℂ) * u).re ∧ 1 / 2 ≤ ‖1 - (t : ℂ) * u‖ := by
    intro t ht
    have htu : ‖(t : ℂ) * u‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg u]
    have h1 : 1 / 2 ≤ (1 - (t : ℂ) * u).re := by
      simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm ((t : ℂ) * u)]
    exact ⟨h1, h1.trans (Complex.re_le_norm _)⟩
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
    have hre_pos : 0 < (1 - (t : ℂ) * u).re := lt_of_lt_of_le (by norm_num) (hre t ht_Icc).1
    have hne : 1 - (t : ℂ) * u ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hlog : HasDerivAt (fun s : ℝ => Complex.log (1 - (s : ℂ) * u)) ((1 - (t : ℂ) * u)⁻¹ * (-u)) t := by
      have h2c : HasDerivAt (fun z : ℂ => 1 - z * u) (-u) (t : ℂ) := by
        simpa [sub_eq_add_neg] using
          ((hasDerivAt_const (t : ℂ) (1 : ℂ)).fun_sub ((hasDerivAt_id (t : ℂ)).mul_const u)).congr_deriv (by ring)
      have hc := (Complex.hasDerivAt_log (Or.inl hre_pos)).comp (t : ℂ) h2c
      simpa [Function.comp_def] using hc.comp_ofReal
    have h3 : HasDerivAt (fun s : ℝ => ((s : ℂ) * u) ^ 2 / 2) ((t : ℂ) * u ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ => ((s : ℂ) * u) ^ 2) (2 * ((t : ℂ) * u) ^ 1 * (1 * u)) t :=
        (h1.mul_const u).pow 2
      convert hsq.div_const (2 : ℂ) using 1; ring
    have hall := (hlog.neg.fun_sub (h1.mul_const u)).fun_sub h3
    convert hall using 1
    dsimp [g']; field_simp [hne]; ring
  have hg'_cont : ContinuousOn g' (Set.Icc 0 1) := by
    intro t ht
    have hnum : ContinuousAt (fun s : ℝ => (s : ℂ) ^ 2 * u ^ 3) t := by fun_prop
    have hden : ContinuousAt (fun s : ℝ => 1 - (s : ℂ) * u) t := by fun_prop
    have hne : 1 - (t : ℂ) * u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hre t ht).2)
    exact (hnum.div hden hne).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg'_cont.intervalIntegrable_of_Icc zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = -Complex.log (1 - u) - u - u ^ 2 / 2 := by simp [g]
  rw [hg0, hg1, sub_zero] at hftc
  rw [← hftc]
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * t ^ 2 * ‖u‖ ^ 3 := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hden := (hre t ht_Icc).2
    dsimp [g']
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)]
    have hm := mul_le_mul_of_nonneg_left hden (mul_nonneg (sq_nonneg t) (pow_nonneg (norm_nonneg u) 3))
    linarith only [hm]
  have hint_t2 : (∫ t in (0 : ℝ)..1, (2 * t ^ 2 * ‖u‖ ^ 3 : ℝ)) = (2 / 3 : ℝ) * ‖u‖ ^ 3 := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s ^ 3 * ‖u‖ ^ 3) (2 * t ^ 2 * ‖u‖ ^ 3) t := by
      intro t _
      have h := (((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)).mul_const (‖u‖ ^ 3))
      convert h using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := (0 : ℝ)) (b := 1)
    (g := fun t : ℝ => 2 * t ^ 2 * ‖u‖ ^ 3) zero_le_one
    (Filter.Eventually.of_forall (fun t ht => hpt t ht))
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
  rw [hint_t2] at hle
  nlinarith [pow_nonneg (norm_nonneg u) 3]

/-- Second-order asymptotics of `s⁻¹ - (σ'₀ * zMap s)⁻¹` on `B(0, 2 R₁)` for inside Fourier terms. -/
lemma r3_sigma_second_order {d : ℕ} {c : Fin (d - 1) → ℂ} {A_d u₀ : ℂ}
    (S : Sec6SplitData d c A_d u₀) (hk_big : 10 ^ 15 < S.k)
    {zMap : ℂ → ℂ}
    (hzMap_spec : ∀ s ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ)),
      zMap s ∈ Metric.ball (0 : ℂ) (4 * (10 : ℝ)⁻¹ ^ 3) ∧
      sigmaCoord S.α (zMap s) = s ∧
      ‖zMap s‖ ≤ (2 / (S.N : ℝ)) * ‖s‖ ∧
      HasDerivAt zMap ((deriv (sigmaCoord S.α) (zMap s))⁻¹) s ∧
      1 / (2 * (S.N : ℝ)) ≤ ‖deriv zMap s‖ ∧
      ‖deriv zMap s‖ ≤ 2 / (S.N : ℝ))
    (hσ_d0 : deriv (sigmaCoord S.α) 0 = (S.N : ℂ) + 1 + ((S.N : ℂ)⁻¹) * ∑ l : Fin S.N, (S.α l - 1) ^ 2)
    {s : ℂ} (hs_ne : s ≠ 0) (hs_le : ‖s‖ ≤ 2 * (10 : ℝ)⁻¹ ^ 9 * (S.N : ℝ)) :
    ‖s⁻¹ - (deriv (sigmaCoord S.α) 0 * zMap s)⁻¹ + (1 / (2 * (S.N : ℂ)))‖ ≤
      1000 * (10 : ℝ)⁻¹ ^ 9 / (S.N : ℝ) := by
  have hN_le_d : (S.N : ℝ) ≤ (d : ℝ) := by have := S.hNk; exact_mod_cast (show S.N ≤ d by omega)
  obtain ⟨_, hN_pos, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    r3_scale_arith S.hd_big hk_big S.hk_le S.hN_ge hN_le_d
  have hN_big : (10 : ℝ) ^ 99 ≤ (S.N : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (d : ℝ) ≤ (S.N : ℝ) := by
      have h2 : (1 / 2 : ℝ) ≤ 1 - 2 * (10 : ℝ)⁻¹ ^ 40 := by norm_num
      exact le_trans (mul_le_mul_of_nonneg_right h2 (by linarith [S.hd_big])) S.hN_ge
    have h3 : (10 : ℝ) ^ 99 ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ 100 := by norm_num
    exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_left S.hd_big (by norm_num)) h1)
  have hN_ne : (S.N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  set ϱ₁ : ℝ := (10 : ℝ)⁻¹ ^ 9
  set z : ℂ := zMap s
  have hs_ball : s ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ)) := by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : 2 * ϱ₁ < 2 * (10 : ℝ)⁻¹ ^ 3 := by dsimp [ϱ₁]; norm_num
    exact hs_le.trans_lt (mul_lt_mul_of_pos_right h1 hN_pos)
  have hspec := hzMap_spec s hs_ball
  have hσ_eq : sigmaCoord S.α z = s := hspec.2.1
  have hz_le_4ϱ : ‖z‖ ≤ 4 * ϱ₁ := by
    have h1 : ‖z‖ ≤ (2 / (S.N : ℝ)) * (2 * ϱ₁ * (S.N : ℝ)) :=
      hspec.2.2.1.trans (mul_le_mul_of_nonneg_left hs_le (by positivity))
    have h2 : (2 / (S.N : ℝ)) * (2 * ϱ₁ * (S.N : ℝ)) = 4 * ϱ₁ := by field_simp [hN_pos.ne']; ring
    rw [h2] at h1; exact h1
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h0 : sigmaCoord S.α 0 = 0 := by
      unfold sigmaCoord outerLogB outerNu
      have hsum : ∑ l : Fin S.N, S.α l = (S.N : ℂ) := by
        have := congrArg (fun w : ℂ => (S.N : ℂ) * w) S.hmean
        rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at this; exact this
      simp [hsum, div_self hN_ne]
    rw [hz0, h0] at hσ_eq
    exact hs_ne hσ_eq.symm
  set vc : ℂ := ((S.N : ℂ)⁻¹) * ∑ l : Fin S.N, (S.α l - 1) ^ 2
  set σ'₀ : ℂ := deriv (sigmaCoord S.α) 0
  have hsum_α : ∑ l : Fin S.N, S.α l = (S.N : ℂ) := by
    have := congrArg (fun w : ℂ => (S.N : ℂ) * w) S.hmean
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at this; exact this
  have hsum_α2 : ∑ l : Fin S.N, S.α l ^ 2 = (S.N : ℂ) * (1 + vc) := by
    have hexp : ∀ l : Fin S.N, (S.α l - 1) ^ 2 = S.α l ^ 2 - 2 * S.α l + 1 := fun _ => by ring
    have hvc_mul : ∑ l : Fin S.N, (S.α l - 1) ^ 2 = (S.N : ℂ) * vc := by dsimp [vc]; field_simp [hN_ne]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum_α] at hvc_mul
    linear_combination hvc_mul
  -- Expansion of `outerLogB S.α z`:
  have hB_exp : ‖outerLogB S.α z - ((S.N : ℂ) * z + (1 / 2 : ℂ) * (S.N : ℂ) * (1 + vc) * z ^ 2)‖ ≤
      27 * (S.N : ℝ) * ‖z‖ ^ 3 := by
    have hrew : outerLogB S.α z - ((S.N : ℂ) * z + (1 / 2 : ℂ) * (S.N : ℂ) * (1 + vc) * z ^ 2) =
        ∑ l : Fin S.N, (-Complex.log (1 - S.α l * z) - S.α l * z - (S.α l * z) ^ 2 / 2) := by
      unfold outerLogB
      simp only [Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_div]
      have h2 : ∑ l : Fin S.N, (S.α l * z) ^ 2 = (∑ l : Fin S.N, S.α l ^ 2) * z ^ 2 := by
        simp_rw [mul_pow]; rw [← Finset.sum_mul]
      rw [h2, hsum_α, hsum_α2]; ring
    rw [hrew]
    calc ‖∑ l : Fin S.N, (-Complex.log (1 - S.α l * z) - S.α l * z - (S.α l * z) ^ 2 / 2)‖
        ≤ ∑ l : Fin S.N, ‖-Complex.log (1 - S.α l * z) - S.α l * z - (S.α l * z) ^ 2 / 2‖ := norm_sum_le _ _
      _ ≤ ∑ _l : Fin S.N, 27 * ‖z‖ ^ 3 := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hαz : ‖S.α l * z‖ ≤ 3 * ‖z‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (S.hα_bdd l) (norm_nonneg z)
          have hhalf : ‖S.α l * z‖ ≤ 1 / 2 := by dsimp [ϱ₁] at hz_le_4ϱ; linarith only [hαz, hz_le_4ϱ]
          calc ‖-Complex.log (1 - S.α l * z) - S.α l * z - (S.α l * z) ^ 2 / 2‖
              ≤ ‖S.α l * z‖ ^ 3 := r3_log_one_sub_cubic hhalf
            _ ≤ (3 * ‖z‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hαz 3
            _ = 27 * ‖z‖ ^ 3 := by ring
      _ = 27 * (S.N : ℝ) * ‖z‖ ^ 3 := by simp; ring
  -- Expansion of `outerNu S.α z / N`:
  have hν_exp : ‖outerNu S.α z / (S.N : ℂ) - (1 + (1 + vc) * z)‖ ≤ 54 * ‖z‖ ^ 2 := by
    have hrew : outerNu S.α z / (S.N : ℂ) - (1 + (1 + vc) * z) =
        ((S.N : ℂ)⁻¹) * ∑ l : Fin S.N, (S.α l * (S.α l * z) ^ 2 / (1 - S.α l * z)) := by
      have hterm : ∀ l : Fin S.N, S.α l / (1 - S.α l * z) - S.α l - S.α l ^ 2 * z =
          S.α l * (S.α l * z) ^ 2 / (1 - S.α l * z) := fun l => by
        have hne : 1 - S.α l * z ≠ 0 := by
          have h1 : ‖S.α l * z‖ ≤ 1 / 2 := by
            rw [norm_mul]; have := S.hα_bdd l; dsimp [ϱ₁] at hz_le_4ϱ; nlinarith only [this, hz_le_4ϱ, norm_nonneg z]
          intro h0; have := congrArg norm (sub_eq_zero.mp h0); rw [norm_one] at this; linarith only [this, h1]
        field_simp [hne]; ring
      have hsum : ∑ l : Fin S.N, (S.α l / (1 - S.α l * z) - S.α l - S.α l ^ 2 * z) =
          outerNu S.α z - (S.N : ℂ) - (S.N : ℂ) * (1 + vc) * z := by
        unfold outerNu; simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_α, hsum_α2]
      rw [← Finset.sum_congr rfl (fun l _ => hterm l), hsum]
      field_simp [hN_ne]; ring
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    calc (S.N : ℝ)⁻¹ * ‖∑ l : Fin S.N, S.α l * (S.α l * z) ^ 2 / (1 - S.α l * z)‖
        ≤ (S.N : ℝ)⁻¹ * ∑ l : Fin S.N, ‖S.α l * (S.α l * z) ^ 2 / (1 - S.α l * z)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (S.N : ℝ)⁻¹ * ∑ _l : Fin S.N, 54 * ‖z‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (inv_nonneg.mpr hN_pos.le)
          have hαz : ‖S.α l * z‖ ≤ 3 * ‖z‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (S.hα_bdd l) (norm_nonneg z)
          have hden : 1 / 2 ≤ ‖1 - S.α l * z‖ := by
            have := norm_sub_norm_le (1 : ℂ) (S.α l * z); rw [norm_one] at this
            dsimp [ϱ₁] at hz_le_4ϱ; linarith only [this, hαz, hz_le_4ϱ]
          rw [norm_div, norm_mul, norm_pow, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)]
          have hnum : ‖S.α l‖ * ‖S.α l * z‖ ^ 2 ≤ 3 * (3 * ‖z‖) ^ 2 :=
            mul_le_mul (S.hα_bdd l) (pow_le_pow_left₀ (norm_nonneg _) hαz 2) (sq_nonneg _) (by norm_num)
          nlinarith only [hnum, hden, sq_nonneg ‖z‖]
      _ = 54 * ‖z‖ ^ 2 := by simp [hN_pos.ne']
  -- Bound `‖log(outerNu S.α z / N) - (1 + vc) * z‖ ≤ 60 * ‖z‖^2` via `r3_log_one_sub_cubic`:
  set uν : ℂ := 1 - outerNu S.α z / (S.N : ℂ)
  have hvc_norm : ‖vc‖ ≤ (10 : ℝ)⁻¹ ^ 19 := S.hvc_le
  have h1vc_le : ‖(1 : ℂ) + vc‖ ≤ 2 := by
    calc ‖(1 : ℂ) + vc‖ ≤ ‖(1 : ℂ)‖ + ‖vc‖ := norm_add_le _ _
      _ ≤ 1 + (10 : ℝ)⁻¹ ^ 19 := by rw [norm_one]; linarith only [hvc_norm]
      _ ≤ 2 := by norm_num
  have huν_le : ‖uν‖ ≤ 3 * ‖z‖ := by
    have hsplit : uν = -(1 + vc) * z - (outerNu S.α z / (S.N : ℂ) - (1 + (1 + vc) * z)) := by dsimp [uν]; ring
    rw [hsplit]
    calc ‖-(1 + vc) * z - (outerNu S.α z / (S.N : ℂ) - (1 + (1 + vc) * z))‖
        ≤ ‖-(1 + vc) * z‖ + ‖outerNu S.α z / (S.N : ℂ) - (1 + (1 + vc) * z)‖ := norm_sub_le _ _
      _ ≤ 2 * ‖z‖ + 54 * ‖z‖ ^ 2 := by
          rw [norm_mul, norm_neg]; linarith only [mul_le_mul_of_nonneg_right h1vc_le (norm_nonneg z), hν_exp]
      _ ≤ 3 * ‖z‖ := by dsimp [ϱ₁] at hz_le_4ϱ; nlinarith only [hz_le_4ϱ, norm_nonneg z]
  have hlogν_exp : ‖Complex.log (outerNu S.α z / (S.N : ℂ)) - (1 + vc) * z‖ ≤ 64 * ‖z‖ ^ 2 := by
    have huν_half : ‖uν‖ ≤ 1 / 2 := by dsimp [ϱ₁] at hz_le_4ϱ; linarith only [huν_le, hz_le_4ϱ]
    have hcub := r3_log_one_sub_cubic huν_half
    have h1mu : 1 - uν = outerNu S.α z / (S.N : ℂ) := by dsimp [uν]; ring
    rw [h1mu] at hcub
    have hlog_sub : Complex.log (outerNu S.α z / (S.N : ℂ)) - (1 + vc) * z =
        -(-Complex.log (outerNu S.α z / (S.N : ℂ)) - uν - uν ^ 2 / 2) - uν ^ 2 / 2 +
          (outerNu S.α z / (S.N : ℂ) - (1 + (1 + vc) * z)) := by
      dsimp [uν]; ring
    rw [hlog_sub]
    calc ‖-(-Complex.log (outerNu S.α z / (S.N : ℂ)) - uν - uν ^ 2 / 2) - uν ^ 2 / 2 +
            (outerNu S.α z / (S.N : ℂ) - (1 + (1 + vc) * z))‖
        ≤ ‖-(-Complex.log (outerNu S.α z / (S.N : ℂ)) - uν - uν ^ 2 / 2) - uν ^ 2 / 2‖ +
            ‖outerNu S.α z / (S.N : ℂ) - (1 + (1 + vc) * z)‖ := norm_add_le _ _
      _ ≤ ‖-Complex.log (outerNu S.α z / (S.N : ℂ)) - uν - uν ^ 2 / 2‖ + ‖uν ^ 2 / 2‖ + 54 * ‖z‖ ^ 2 := by
          have h1 := norm_sub_le (-(-Complex.log (outerNu S.α z / (S.N : ℂ)) - uν - uν ^ 2 / 2)) (uν ^ 2 / 2)
          rw [norm_neg] at h1; linarith only [h1, hν_exp]
      _ ≤ ‖uν‖ ^ 3 + ‖uν‖ ^ 2 / 2 + 54 * ‖z‖ ^ 2 := by
          rw [norm_div, norm_pow, Complex.norm_ofNat]; linarith only [hcub]
      _ ≤ (3 * ‖z‖) ^ 3 + (3 * ‖z‖) ^ 2 / 2 + 54 * ‖z‖ ^ 2 := by
          have h2 := pow_le_pow_left₀ (norm_nonneg uν) huν_le 2
          have h3 := pow_le_pow_left₀ (norm_nonneg uν) huν_le 3
          linarith only [h2, h3]
      _ ≤ 64 * ‖z‖ ^ 2 := by dsimp [ϱ₁] at hz_le_4ϱ; nlinarith only [hz_le_4ϱ, norm_nonneg z]
  -- Combine into `s - σ'₀ * z - (1/2) N (1 + vc) z^2`:
  set E_σ : ℂ := s - σ'₀ * z - (1 / 2 : ℂ) * (S.N : ℂ) * (1 + vc) * z ^ 2
  have hEσ_le : ‖E_σ‖ ≤ 27 * (S.N : ℝ) * ‖z‖ ^ 3 + 64 * ‖z‖ ^ 2 := by
    have hrew : E_σ = (outerLogB S.α z - ((S.N : ℂ) * z + (1 / 2 : ℂ) * (S.N : ℂ) * (1 + vc) * z ^ 2)) +
        (Complex.log (outerNu S.α z / (S.N : ℂ)) - (1 + vc) * z) := by
      dsimp [E_σ]; rw [← hσ_eq]; unfold sigmaCoord; rw [hσ_d0]; dsimp [vc]; ring
    rw [hrew]
    exact (norm_add_le _ _).trans (add_le_add hB_exp hlogν_exp)
  -- Now compare `s⁻¹ - (σ'₀ * z)⁻¹ + 1 / (2 N)`:
  have hσ'₀_lo : (S.N : ℝ) / 2 ≤ ‖σ'₀‖ := by
    have htri := norm_sub_norm_le ((S.N : ℂ) + 1) (-vc)
    rw [sub_neg_eq_add, norm_neg] at htri
    have hN1 : ‖(S.N : ℂ) + 1‖ = (S.N : ℝ) + 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hrew : σ'₀ = ((S.N : ℂ) + 1) + vc := hσ_d0
    rw [hrew]; linarith only [htri, hN1, hvc_norm, hN_pos]
  have hσ'₀_ne : σ'₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hσ'₀_lo)
  have hσ'₀_diff : ‖σ'₀ - (S.N : ℂ)‖ ≤ 2 := by
    have hrew : σ'₀ - (S.N : ℂ) = 1 + vc := by rw [hσ_d0]; dsimp [vc]; ring
    rw [hrew]; exact h1vc_le
  have hs_lo : (1 / 2 : ℝ) * (S.N : ℝ) * ‖z‖ ≤ ‖s‖ := by
    have h1 := hspec.2.2.1
    have h2 := mul_le_mul_of_nonneg_left h1 hN_pos.le
    have h3 : (S.N : ℝ) * (2 / (S.N : ℝ) * ‖s‖) = 2 * ‖s‖ := by field_simp [hN_pos.ne']
    linarith only [h2, h3]
  have hs_close : ‖s - σ'₀ * z‖ ≤ 2 * (S.N : ℝ) * ‖z‖ ^ 2 := by
    have hrew : s - σ'₀ * z = (1 / 2 : ℂ) * (S.N : ℂ) * (1 + vc) * z ^ 2 + E_σ := by dsimp [E_σ]; ring
    rw [hrew]
    calc ‖(1 / 2 : ℂ) * (S.N : ℂ) * (1 + vc) * z ^ 2 + E_σ‖
        ≤ ‖(1 / 2 : ℂ) * (S.N : ℂ) * (1 + vc) * z ^ 2‖ + ‖E_σ‖ := norm_add_le _ _
      _ ≤ (S.N : ℝ) * ‖z‖ ^ 2 + (27 * (S.N : ℝ) * ‖z‖ ^ 3 + 64 * ‖z‖ ^ 2) := by
          have h1 : ‖(1 / 2 : ℂ) * (S.N : ℂ) * (1 + vc) * z ^ 2‖ ≤ (S.N : ℝ) * ‖z‖ ^ 2 := by
            rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
            have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
            rw [hhalf]
            have h2 : (1 / 2 : ℝ) * (S.N : ℝ) * ‖1 + vc‖ ≤ (S.N : ℝ) := by nlinarith only [h1vc_le, hN_pos]
            exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          linarith only [h1, hEσ_le]
      _ ≤ 2 * (S.N : ℝ) * ‖z‖ ^ 2 := by
          have h1 : 27 * ‖z‖ ≤ 1 / 2 := by dsimp [ϱ₁] at hz_le_4ϱ; linarith only [hz_le_4ϱ]
          have h2 : (64 : ℝ) ≤ (1 / 2 : ℝ) * (S.N : ℝ) := by linarith only [hN_big]
          have ha : 27 * (S.N : ℝ) * ‖z‖ ^ 3 ≤ (1 / 2 : ℝ) * (S.N : ℝ) * ‖z‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hN_pos.le) (sq_nonneg ‖z‖)
            linarith only [this]
          have hb : 64 * ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) * (S.N : ℝ) * ‖z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖z‖)
          linarith only [ha, hb]
  have hσ'₀_hi : ‖σ'₀‖ ≤ 2 * (S.N : ℝ) := by
    have hrew : σ'₀ = (S.N : ℂ) + (σ'₀ - (S.N : ℂ)) := by ring
    rw [hrew]
    calc ‖(S.N : ℂ) + (σ'₀ - (S.N : ℂ))‖ ≤ ‖(S.N : ℂ)‖ + ‖σ'₀ - (S.N : ℂ)‖ := norm_add_le _ _
      _ ≤ (S.N : ℝ) + 2 := by rw [Complex.norm_natCast]; linarith only [hσ'₀_diff]
      _ ≤ 2 * (S.N : ℝ) := by linarith only [hN_big]
  have hmain : s⁻¹ - (σ'₀ * z)⁻¹ + 1 / (2 * (S.N : ℂ)) =
      -E_σ / (s * (σ'₀ * z)) +
      ((s - σ'₀ * z) * σ'₀ + (σ'₀ - (S.N : ℂ)) * (σ'₀ * z) +
        ((σ'₀ - (S.N : ℂ)) * (S.N : ℂ) - (S.N : ℂ) ^ 2 * vc) * z) /
      (2 * (S.N : ℂ) * s * σ'₀) := by
    have hEdef : σ'₀ * z - s = -(1 / 2 : ℂ) * (S.N : ℂ) * (1 + vc) * z ^ 2 - E_σ := by dsimp [E_σ]; ring
    have h1 : s⁻¹ - (σ'₀ * z)⁻¹ = (σ'₀ * z - s) / (s * (σ'₀ * z)) := by field_simp [hs_ne, hσ'₀_ne, hz_ne]
    rw [h1, hEdef]
    field_simp [hs_ne, hσ'₀_ne, hz_ne, hN_ne]; ring
  rw [hmain]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hterm1 : ‖-E_σ / (s * (σ'₀ * z))‖ ≤ 500 * ϱ₁ / (S.N : ℝ) := by
    rw [norm_div, norm_neg, norm_mul, norm_mul]
    have hden : (1 / 4 : ℝ) * (S.N : ℝ) ^ 2 * ‖z‖ ^ 2 ≤ ‖s‖ * (‖σ'₀‖ * ‖z‖) := by
      have h1 : (1 / 2 : ℝ) * (S.N : ℝ) * ‖z‖ * ((S.N : ℝ) / 2 * ‖z‖) ≤ ‖s‖ * (‖σ'₀‖ * ‖z‖) :=
        mul_le_mul hs_lo (mul_le_mul_of_nonneg_right hσ'₀_lo hz_pos.le) (by positivity) (norm_nonneg s)
      linarith only [h1]
    have hden_pos : 0 < ‖s‖ * (‖σ'₀‖ * ‖z‖) := lt_of_lt_of_le (by positivity) hden
    rw [div_le_div_iff₀ hden_pos hN_pos]
    have h1 : ‖E_σ‖ * (S.N : ℝ) ≤ (27 * (S.N : ℝ) ^ 2 * ‖z‖ + 64 * (S.N : ℝ)) * ‖z‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hEσ_le hN_pos.le; linarith only [hm]
    have h2 : 27 * (S.N : ℝ) ^ 2 * ‖z‖ + 64 * (S.N : ℝ) ≤ 125 * ϱ₁ * (S.N : ℝ) ^ 2 := by
      have ha : 27 * (S.N : ℝ) ^ 2 * ‖z‖ ≤ 108 * ϱ₁ * (S.N : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hz_le_4ϱ (by positivity : (0 : ℝ) ≤ 27 * (S.N : ℝ) ^ 2); linarith only [this]
      have hb : 64 * (S.N : ℝ) ≤ 17 * ϱ₁ * (S.N : ℝ) ^ 2 := by
        have hc : (64 : ℝ) ≤ 17 * ϱ₁ * (10 : ℝ) ^ 99 := by dsimp [ϱ₁]; norm_num
        have hN2 : (10 : ℝ) ^ 99 * (S.N : ℝ) ≤ (S.N : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hN_big hN_pos.le; linarith only [this]
        calc 64 * (S.N : ℝ) ≤ (17 * ϱ₁ * (10 : ℝ) ^ 99) * (S.N : ℝ) := mul_le_mul_of_nonneg_right hc hN_pos.le
          _ = 17 * ϱ₁ * ((10 : ℝ) ^ 99 * (S.N : ℝ)) := by ring
          _ ≤ 17 * ϱ₁ * (S.N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hN2 (by dsimp [ϱ₁]; positivity)
      linarith only [ha, hb]
    have h3 : ‖E_σ‖ * (S.N : ℝ) ≤ 125 * ϱ₁ * (S.N : ℝ) ^ 2 * ‖z‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    have h4 : 125 * ϱ₁ * (S.N : ℝ) ^ 2 * ‖z‖ ^ 2 ≤ 500 * ϱ₁ * (‖s‖ * (‖σ'₀‖ * ‖z‖)) := by
      have hm := mul_le_mul_of_nonneg_left hden (by dsimp [ϱ₁]; positivity : (0 : ℝ) ≤ 500 * ϱ₁)
      have heq : 500 * ϱ₁ * (1 / 4 * (S.N : ℝ) ^ 2 * ‖z‖ ^ 2) = 125 * ϱ₁ * (S.N : ℝ) ^ 2 * ‖z‖ ^ 2 := by ring
      exact heq.symm.trans_le hm
    exact h3.trans h4
  have hterm2 : ‖((s - σ'₀ * z) * σ'₀ + (σ'₀ - (S.N : ℂ)) * (σ'₀ * z) +
      ((σ'₀ - (S.N : ℂ)) * (S.N : ℂ) - (S.N : ℂ) ^ 2 * vc) * z) / (2 * (S.N : ℂ) * s * σ'₀)‖ ≤
      500 * ϱ₁ / (S.N : ℝ) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    have hden : (1 / 2 : ℝ) * (S.N : ℝ) ^ 3 * ‖z‖ ≤ 2 * (S.N : ℝ) * ‖s‖ * ‖σ'₀‖ := by
      have h1 : (S.N : ℝ) * ((1 / 2 : ℝ) * (S.N : ℝ) * ‖z‖) * ((S.N : ℝ) / 2) ≤ (S.N : ℝ) * ‖s‖ * ‖σ'₀‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs_lo hN_pos.le) hσ'₀_lo (by positivity) (by positivity)
      linarith only [h1]
    have hden_pos : 0 < 2 * (S.N : ℝ) * ‖s‖ * ‖σ'₀‖ := lt_of_lt_of_le (by positivity) hden
    rw [div_le_div_iff₀ hden_pos hN_pos]
    have hnum_le : ‖(s - σ'₀ * z) * σ'₀ + (σ'₀ - (S.N : ℂ)) * (σ'₀ * z) +
        ((σ'₀ - (S.N : ℂ)) * (S.N : ℂ) - (S.N : ℂ) ^ 2 * vc) * z‖ ≤
        (4 * (S.N : ℝ) ^ 2 * ‖z‖ + 6 * (S.N : ℝ) + (10 : ℝ)⁻¹ ^ 19 * (S.N : ℝ) ^ 2) * ‖z‖ := by
      have ha : ‖(s - σ'₀ * z) * σ'₀‖ ≤ 4 * (S.N : ℝ) ^ 2 * ‖z‖ ^ 2 := by
        rw [norm_mul]
        have := mul_le_mul hs_close hσ'₀_hi (norm_nonneg _) (by positivity)
        linarith only [this]
      have hb : ‖(σ'₀ - (S.N : ℂ)) * (σ'₀ * z)‖ ≤ 4 * (S.N : ℝ) * ‖z‖ := by
        rw [norm_mul, norm_mul]
        have h1 := mul_le_mul hσ'₀_diff (mul_le_mul_of_nonneg_right hσ'₀_hi hz_pos.le) (by positivity) (by norm_num)
        linarith only [h1]
      have hc : ‖((σ'₀ - (S.N : ℂ)) * (S.N : ℂ) - (S.N : ℂ) ^ 2 * vc) * z‖ ≤
          (2 * (S.N : ℝ) + (10 : ℝ)⁻¹ ^ 19 * (S.N : ℝ) ^ 2) * ‖z‖ := by
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ hz_pos.le
        calc ‖(σ'₀ - (S.N : ℂ)) * (S.N : ℂ) - (S.N : ℂ) ^ 2 * vc‖
            ≤ ‖(σ'₀ - (S.N : ℂ)) * (S.N : ℂ)‖ + ‖(S.N : ℂ) ^ 2 * vc‖ := norm_sub_le _ _
          _ ≤ 2 * (S.N : ℝ) + (S.N : ℝ) ^ 2 * (10 : ℝ)⁻¹ ^ 19 := by
              rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
              exact add_le_add (mul_le_mul_of_nonneg_right hσ'₀_diff hN_pos.le)
                (mul_le_mul_of_nonneg_left hvc_norm (sq_nonneg _))
          _ = 2 * (S.N : ℝ) + (10 : ℝ)⁻¹ ^ 19 * (S.N : ℝ) ^ 2 := by ring
      have htri : ‖(s - σ'₀ * z) * σ'₀ + (σ'₀ - (S.N : ℂ)) * (σ'₀ * z) +
          ((σ'₀ - (S.N : ℂ)) * (S.N : ℂ) - (S.N : ℂ) ^ 2 * vc) * z‖ ≤
          ‖(s - σ'₀ * z) * σ'₀‖ + ‖(σ'₀ - (S.N : ℂ)) * (σ'₀ * z)‖ +
          ‖((σ'₀ - (S.N : ℂ)) * (S.N : ℂ) - (S.N : ℂ) ^ 2 * vc) * z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith only [htri, ha, hb, hc]
    have hcoeff : 4 * (S.N : ℝ) ^ 2 * ‖z‖ + 6 * (S.N : ℝ) + (10 : ℝ)⁻¹ ^ 19 * (S.N : ℝ) ^ 2 ≤
        250 * ϱ₁ * (S.N : ℝ) ^ 2 := by
      have ha : 4 * (S.N : ℝ) ^ 2 * ‖z‖ ≤ 16 * ϱ₁ * (S.N : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hz_le_4ϱ (by positivity : (0 : ℝ) ≤ 4 * (S.N : ℝ) ^ 2); linarith only [this]
      have hb : 6 * (S.N : ℝ) ≤ 10 * ϱ₁ * (S.N : ℝ) ^ 2 := by
        have hc : (6 : ℝ) ≤ 10 * ϱ₁ * (10 : ℝ) ^ 99 := by dsimp [ϱ₁]; norm_num
        have hN2 : (10 : ℝ) ^ 99 * (S.N : ℝ) ≤ (S.N : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hN_big hN_pos.le; linarith only [this]
        calc 6 * (S.N : ℝ) ≤ (10 * ϱ₁ * (10 : ℝ) ^ 99) * (S.N : ℝ) := mul_le_mul_of_nonneg_right hc hN_pos.le
          _ = 10 * ϱ₁ * ((10 : ℝ) ^ 99 * (S.N : ℝ)) := by ring
          _ ≤ 10 * ϱ₁ * (S.N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hN2 (by dsimp [ϱ₁]; positivity)
      have hc : (10 : ℝ)⁻¹ ^ 19 * (S.N : ℝ) ^ 2 ≤ ϱ₁ * (S.N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by dsimp [ϱ₁]; norm_num) (sq_nonneg _)
      have h250 : 16 * ϱ₁ * (S.N : ℝ) ^ 2 + 10 * ϱ₁ * (S.N : ℝ) ^ 2 + ϱ₁ * (S.N : ℝ) ^ 2 ≤
          250 * ϱ₁ * (S.N : ℝ) ^ 2 := by
        have hnn : 0 ≤ ϱ₁ * (S.N : ℝ) ^ 2 := by dsimp [ϱ₁]; positivity
        linarith only [hnn]
      exact (add_le_add (add_le_add ha hb) hc).trans h250
    have h1 : ‖(s - σ'₀ * z) * σ'₀ + (σ'₀ - (S.N : ℂ)) * (σ'₀ * z) +
        ((σ'₀ - (S.N : ℂ)) * (S.N : ℂ) - (S.N : ℂ) ^ 2 * vc) * z‖ * (S.N : ℝ) ≤
        250 * ϱ₁ * (S.N : ℝ) ^ 3 * ‖z‖ := by
      have hm1 := mul_le_mul_of_nonneg_right hnum_le hN_pos.le
      have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hz_pos.le) hN_pos.le
      have heq : 250 * ϱ₁ * (S.N : ℝ) ^ 2 * ‖z‖ * (S.N : ℝ) = 250 * ϱ₁ * (S.N : ℝ) ^ 3 * ‖z‖ := by ring
      exact hm1.trans (hm2.trans_eq heq)
    have h2 : 250 * ϱ₁ * (S.N : ℝ) ^ 3 * ‖z‖ ≤ 500 * ϱ₁ * (2 * (S.N : ℝ) * ‖s‖ * ‖σ'₀‖) := by
      have hm := mul_le_mul_of_nonneg_left hden (by dsimp [ϱ₁]; positivity : (0 : ℝ) ≤ 500 * ϱ₁)
      have heq : 500 * ϱ₁ * (1 / 2 * (S.N : ℝ) ^ 3 * ‖z‖) = 250 * ϱ₁ * (S.N : ℝ) ^ 3 * ‖z‖ := by ring
      exact heq.symm.trans_le hm
    exact h1.trans h2
  calc ‖-E_σ / (s * (σ'₀ * z)) +
          ((s - σ'₀ * z) * σ'₀ + (σ'₀ - (S.N : ℂ)) * (σ'₀ * z) +
            ((σ'₀ - (S.N : ℂ)) * (S.N : ℂ) - (S.N : ℂ) ^ 2 * vc) * z) / (2 * (S.N : ℂ) * s * σ'₀)‖
      ≤ 500 * ϱ₁ / (S.N : ℝ) + 500 * ϱ₁ / (S.N : ℝ) := (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    _ = 1000 * ϱ₁ / (S.N : ℝ) := by ring

end DualSmale.Sec6

