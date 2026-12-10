import Mathlib
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB

/-!
# `Σ_(p ≤ z) 1/(p - 1) ≤ log log z + O(1)` (from Mertens' theorem on main)
-/

namespace KcShiftP71.TypeI

open Finset

theorem sum_inv_mul_pred_le (K : ℕ) :
    ∑ n ∈ Icc 2 K, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
  have key : ∀ K : ℕ, 1 ≤ K →
      ∑ n ∈ Icc 2 K, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (K : ℝ) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [show Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) by
        ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp), ih]
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      rw [show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring]
      push_cast
      field_simp
      ring
  rcases Nat.eq_zero_or_pos K with h0 | hK
  · subst h0; simp
  · rw [key K hK]
    have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith

/-- `Σ_(p ≤ z) 1/(p - 1) ≤ log log z + C`. -/
theorem sum_prime_inv_pred_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 2 ≤ z →
    ∑ p ∈ (Icc 1 (Nat.floor z)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤
      Real.log (Real.log z) + C := by
  obtain ⟨C, hC⟩ := Mertens.sum_prime_div_eq_log_log
  refine ⟨|C| + 1, by positivity, fun z hz => ?_⟩
  have h1 := hC z hz
  have hset : (Icc 1 (Nat.floor z)).filter Nat.Prime = (Ioc 0 (Nat.floor z)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
  rw [hset]
  have hsplit : ∀ p ∈ (Ioc 0 (Nat.floor z)).filter Nat.Prime,
      (1 : ℝ) / ((p : ℝ) - 1) = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have h2 : ∑ p ∈ (Ioc 0 (Nat.floor z)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    refine le_trans ?_ (sum_inv_mul_pred_le (Nat.floor z))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      rw [Finset.mem_Icc]
      exact ⟨hp.2.two_le, hp.1.2⟩
    · intro n hn _
      rw [Finset.mem_Icc] at hn
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
      have : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      positivity
  have h3 := (abs_le.mp h1).2
  have h4 : C ≤ |C| := le_abs_self C
  linarith

end KcShiftP71.TypeI
