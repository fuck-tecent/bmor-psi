import Mathlib

namespace KummerLarge

theorem transfer (X₀ : ℕ) : ∃ N₀ : ℕ, ∀ N B : ℕ, N₀ ≤ N → N ≤ B^4 →
    X₀ ≤ B ∧ ∀ m : ℝ, 0 ≤ m →
      m * Real.log (B:ℝ)^2 ≤ (B:ℝ) * Real.log (B:ℝ) ^ (1/4:ℝ) →
      m*Real.log N ≤ B := by
  have hlim : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.1 (hlim.eventually (Filter.eventually_ge_atTop 16))
  refine ⟨(max X₀ K + 1)^4, fun N B hn hb => ?_⟩
  have hbn : max X₀ K + 1 ≤ B := by
    by_contra! h
    exact (not_lt_of_ge (hn.trans hb)) (Nat.pow_lt_pow_left h (by decide))
  have hn0 : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hL : 16 ≤ Real.log B := hK B (by omega)
  have hlog : Real.log N ≤ 4 * Real.log B := by
    have e := Real.log_le_log (show (0:ℝ) < N by positivity)
      (show (N:ℝ) ≤ B^4 by exact_mod_cast hb)
    rw [Real.log_pow] at e
    norm_num at e
    exact e
  refine ⟨by omega, fun m hm hu => ?_⟩
  have hl : 0 < Real.log B := by linarith
  have hq : Real.log B ^ (1/4:ℝ) ≤ Real.sqrt (Real.log B) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsq := Real.sq_sqrt hl.le
  have hs : 4 * Real.log B ^ (1/4:ℝ) ≤ Real.log B := by
    nlinarith [Real.sqrt_nonneg (Real.log B)]
  apply le_of_mul_le_mul_right _ hl
  calc
    _ ≤ m * (4 * Real.log B) * Real.log B := by gcongr
    _ = (m * Real.log B ^ 2) * 4 := by ring
    _ ≤ ((B : ℝ) * Real.log B ^ (1/4:ℝ)) * 4 := by gcongr
    _ = (B : ℝ) * (4 * Real.log B ^ (1/4:ℝ)) := by ring
    _ ≤ _ := by gcongr

end KummerLarge
