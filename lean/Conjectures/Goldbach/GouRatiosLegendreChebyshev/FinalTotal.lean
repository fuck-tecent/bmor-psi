import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalSum
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalB

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

/-- Sum of the dyadic blocks between `T₀` and `T₀ 2^J = N^(7/5)`. -/
theorem fs_sum_blocks (hRH : RiemannHypothesis) {e ω CB H₀ : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hω : 0 < ω) (hω2 : ω ≤ 1 / 2) (hCB : 0 ≤ CB)
    (hB : BlockHyp (1 / 2 + e / 100) ω CB H₀ (e / 4))
    {N T₀ a₁ b₁ : ℝ} {J : ℕ} (hN : 16 ≤ N) (hT₀H : H₀ ≤ T₀) (hT₀1 : 1 ≤ T₀)
    (hTJ : T₀ * 2 ^ J = N ^ (7 / 5 : ℝ))
    (ha : N ^ 2 / 2 ≤ a₁) (hab : a₁ ≤ b₁) (hba : b₁ - a₁ ≤ 4 * N)
    (hb : b₁ + N ^ (1 - ω / 3) ≤ 2 * N ^ 2) :
    ‖∫ t in T₀..(T₀ * 2 ^ J), d2E (1 / 2 + e / 100) a₁ b₁ (N ^ (1 - ω / 3)) t‖ ≤
      J * (N ^ (1 - ω / 3) * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB)) *
        N ^ (1 - ω / 3 + e / 4)) := by
  have hN0 : 0 < N := by linarith
  have hd : (1 / 2 : ℝ) < 1 / 2 + e / 100 := by linarith
  have hd1 : (1 / 2 + e / 100 : ℝ) < 1 := by linarith
  have hΘ0 : 0 < N ^ (1 - ω / 3) := Real.rpow_pos_of_pos hN0 _
  have ha0 : 0 < a₁ := lt_of_lt_of_le (by positivity) ha
  have hcont := d2E_continuous hRH hd hd1 ha0 hab hΘ0
  set f : ℝ → ℂ := d2E (1 / 2 + e / 100) a₁ b₁ (N ^ (1 - ω / 3)) with hf
  set a : ℕ → ℝ := fun k => T₀ * 2 ^ k with hadef
  have hint : ∀ k < J, IntervalIntegrable f volume (a k) (a (k + 1)) := fun k _ =>
    hcont.intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have ha0' : a 0 = T₀ := by simp [hadef]
  have haJ : a J = T₀ * 2 ^ J := rfl
  rw [ha0', haJ] at hsum
  rw [← hsum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range J, ‖∫ x in a k..a (k + 1), f x‖ ≤
      N ^ (1 - ω / 3) * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB)) *
        N ^ (1 - ω / 3 + e / 4) := by
    intro k hk
    have hkJ : k < J := Finset.mem_range.mp hk
    have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hT₀0 : 0 < T₀ := by linarith
    have hak : a (k + 1) = 2 * a k := by
      simp only [hadef]
      rw [pow_succ]
      ring
    rw [hak]
    have hH1 : 1 ≤ a k := by
      simp only [hadef]
      nlinarith
    have hH₀ : H₀ ≤ a k := by
      simp only [hadef]
      nlinarith
    have hHT : a k ≤ N ^ (7 / 5 : ℝ) / 2 := by
      have h1 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hkJ
      have h2 : T₀ * 2 ^ (k + 1) ≤ T₀ * 2 ^ J := mul_le_mul_of_nonneg_left h1 hT₀0.le
      rw [hTJ, pow_succ] at h2
      simp only [hadef]
      linarith
    exact fs_block hRH he0 he1 hω hω2 hCB hB hN hH₀ hH1 hHT ha hab hba hb
  calc ∑ k ∈ Finset.range J, ‖∫ x in a k..a (k + 1), f x‖
      ≤ ∑ _k ∈ Finset.range J, N ^ (1 - ω / 3) *
          (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB)) * N ^ (1 - ω / 3 + e / 4) :=
        Finset.sum_le_sum hterm
    _ = J * (N ^ (1 - ω / 3) * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB)) *
          N ^ (1 - ω / 3 + e / 4)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The starting height of the dyadic decomposition. -/
theorem fs_T0 {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (7 / 5 : ℝ) / 2 ^ (Nat.log 2 n) * 2 ^ (Nat.log 2 n) = (n : ℝ) ^ (7 / 5 : ℝ) ∧
    (n : ℝ) ^ (2 / 5 : ℝ) ≤ (n : ℝ) ^ (7 / 5 : ℝ) / 2 ^ (Nat.log 2 n) ∧
    (n : ℝ) ^ (7 / 5 : ℝ) / 2 ^ (Nat.log 2 n) ≤ 2 * (n : ℝ) ^ (2 / 5 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2J : (0 : ℝ) < 2 ^ (Nat.log 2 n) := by positivity
  have hle : ((2 : ℝ) ^ (Nat.log 2 n)) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlt : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hsplit : (n : ℝ) ^ (7 / 5 : ℝ) = (n : ℝ) ^ (2 / 5 : ℝ) * n := by
    have : (n : ℝ) ^ (7 / 5 : ℝ) = (n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by
      rw [← Real.rpow_add hn0]
      norm_num
    rwa [Real.rpow_one] at this
  have hp : 0 < (n : ℝ) ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hn0 _
  refine ⟨div_mul_cancel₀ _ h2J.ne', ?_, ?_⟩
  · rw [le_div_iff₀ h2J, hsplit]
    exact mul_le_mul_of_nonneg_left hle hp.le
  · rw [div_le_iff₀ h2J, hsplit]
    rw [pow_succ] at hlt
    nlinarith

end

end GouLegendre
