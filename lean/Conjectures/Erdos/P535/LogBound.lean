import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Explicit estimates for the prime cutoff ⌈√(log N)⌉.
All constants are independent of N. -/

namespace GcdSunflower
open Real

noncomputable def cutoff (N : ℕ) : ℕ := ⌈√(log (N : ℝ))⌉₊

private theorem log_budget {N b : ℕ} (hN : 0 < N) (hb : 0 < b) :
    (Nat.log b N : ℝ) * log (b : ℝ) ≤ log (N : ℝ) := by
  have h : (b : ℝ) ^ Nat.log b N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self b hN.ne'
  rw [← log_pow]
  exact log_le_log (by positivity) h

private theorem half_log_two : (1 : ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

private theorem log_sq {z : ℝ} (hz : 1 ≤ z) : (log z)^2 ≤ 16 * √z := by
  have hz' : 0 < z := by linarith
  have h : log z ≤ 4 * z ^ ((1 : ℝ)/4) := by
    linarith [log_le_rpow_div hz'.le (show (0:ℝ) < 1/4 by norm_num)]
  have hroot : (z ^ ((1 : ℝ)/4)) ^ 2 = √z := by
    rw [sq, ← rpow_add hz', sqrt_eq_rpow]
    norm_num
  calc
    _ ≤ (4 * z ^ ((1 : ℝ)/4)) ^ 2 := by gcongr; exact log_nonneg hz
    _ = _ := by rw [mul_pow, hroot]; norm_num

theorem cutoff_bounds (N : ℕ) (hz : 4 ≤ log (N : ℝ)) :
    1 < cutoff N ∧ √(log (N : ℝ)) ≤ (cutoff N : ℝ) ∧
    (cutoff N : ℝ) ≤ 2 * √(log (N : ℝ)) := by
  have hl : (2 : ℝ) ≤ √(log (N : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hceil : √(log (N : ℝ)) ≤ (cutoff N : ℝ) := Nat.le_ceil _
  have hu : (cutoff N : ℝ) < √(log (N : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  exact ⟨by exact_mod_cast (show (1 : ℝ) < (cutoff N : ℝ) by linarith), hceil, by linarith⟩

private theorem small_budget (N : ℕ) (hN : 0 < N) (hz : 4 ≤ log (N : ℝ)) :
    (cutoff N : ℝ) * log ((Nat.log 2 N : ℝ) + 1) * log (log (N : ℝ)) ≤
      64 * log (N : ℝ) := by
  let z := log (N : ℝ)
  have hz1 : 1 ≤ z := by dsimp [z]; linarith
  have hz0 : 0 ≤ z := by linarith
  have hb : (Nat.log 2 N : ℝ) * log 2 ≤ z := by
    simpa [z] using log_budget (b := 2) hN (by decide)
  have hE : (Nat.log 2 N : ℝ) + 1 ≤ z ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left half_log_two
      (show (0 : ℝ) ≤ (Nat.log 2 N : ℝ) by positivity)
    have h₂ : 4 ≤ z := hz
    nlinarith
  have he : log ((Nat.log 2 N : ℝ) + 1) ≤ 2 * log z := by
    have h := log_le_log (by positivity) hE
    rw [log_pow] at h
    norm_num at h
    exact h
  have hy := (cutoff_bounds N hz).2.2
  have hlog := log_nonneg hz1
  calc
    _ ≤ (2 * √z) * (2 * log z) * log z := by
      apply mul_le_mul_of_nonneg_right _ hlog
      exact mul_le_mul hy he (log_nonneg (by simp)) (by positivity)
    _ = 4 * √z * (log z) ^ 2 := by ring
    _ ≤ 4 * √z * (16 * √z) := mul_le_mul_of_nonneg_left (log_sq hz1) (by positivity)
    _ = 64 * z := by nlinarith [sq_sqrt hz0]

private theorem large_budget (N : ℕ) (hN : 0 < N) (hz : 4 ≤ log (N : ℝ)) :
    (Nat.log (cutoff N) N : ℝ) * log (log (N : ℝ)) ≤ 2 * log (N : ℝ) := by
  obtain ⟨hY, hlow, _⟩ := cutoff_bounds N hz
  have hlarge := log_budget hN (show 0 < cutoff N by omega)
  have hlog := log_le_log (Real.sqrt_pos.mpr (show 0 < log (N : ℝ) by linarith)) hlow
  rw [log_sqrt (by linarith)] at hlog
  have h := mul_le_mul_of_nonneg_left hlog
    (show (0 : ℝ) ≤ (Nat.log (cutoff N) N : ℝ) by positivity)
  linarith

theorem growth_bound (C N : ℕ) (hC : 0 < C) (hN : 0 < N) (hz : 4 ≤ log (N : ℝ)) :
    (((Nat.log 2 N + 1) ^ cutoff N * (2*C) ^ Nat.log (cutoff N) N : ℕ) : ℝ) ≤
      (N : ℝ) ^ ((64 + 2 * log ((2*C : ℕ) : ℝ)) / log (log (N : ℝ))) := by
  have hl : 0 < log (log (N : ℝ)) := log_pos (by linarith)
  have hC1 : 1 ≤ ((2*C : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2*C by omega)
  have hc := log_nonneg hC1
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_rpow (by positivity), div_mul_eq_mul_div, le_div_iff₀ hl]
  have h₁ := small_budget N hN hz
  have h₂ := mul_le_mul_of_nonneg_left (large_budget N hN hz) hc
  linarith only [h₁, h₂]

end GcdSunflower
