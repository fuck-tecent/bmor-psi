import Conjectures.Goldbach.CubicFixedLinearDefect

namespace KummerLarge
open Finset Filter

/-- Uniformly over all subfamilies of divisors with small complementary quotient. -/
theorem smallSum : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ D : Finset ℕ, D ⊆ N.divisors →
    (∀ d ∈ D, (N/d)^4 < N) →
    (∑ d ∈ D, ((N/d : ℕ) : ℝ)) * Real.log N ≤ Real.sqrt N := by
  obtain ⟨C, hC, ht⟩ := CubicDivisor.divisor_envelope 8 (by decide)
  have hc : 0 < C := by linarith
  have hl := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/8 by norm_num)).bound
    (show (0:ℝ) < C⁻¹ by positivity)
  apply eventually_atTop.mp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl, eventually_ge_atTop 1]
    with N hlog hn D hD hs
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hl0 := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  have hl' : Real.log N ≤ C⁻¹ * (N:ℝ) ^ (1/8:ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hl0,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using hlog
  have hd : (D.card:ℝ) ≤ C * (N:ℝ) ^ (1/8:ℝ) := by
    have h := ht N N le_rfl
    norm_num at h
    exact (show (D.card:ℝ) ≤ N.divisors.card by exact_mod_cast card_le_card hD).trans h
  have hsum : (∑ d ∈ D, ((N/d : ℕ) : ℝ)) ≤ (D.card:ℝ) * (N:ℝ)^(1/4:ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun d h => ?_
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) hn'.le (by norm_num),
      Real.rpow_ofNat]
    exact_mod_cast (hs d h).le
  calc
    _ ≤ C * (N:ℝ)^(1/8:ℝ) * (N:ℝ)^(1/4:ℝ) * (C⁻¹ * (N:ℝ)^(1/8:ℝ)) :=
      mul_le_mul (hsum.trans (mul_le_mul_of_nonneg_right hd (by positivity))) hl' hl0 (by positivity)
    _ = (N:ℝ)^(1/8:ℝ) * (N:ℝ)^(1/4:ℝ) * (N:ℝ)^(1/8:ℝ) := by field_simp
    _ = _ := by
      rw [← Real.rpow_add hn', ← Real.rpow_add hn', Real.sqrt_eq_rpow]
      norm_num

end KummerLarge
