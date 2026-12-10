import Mathlib

/-!
Series helpers for the union bound over `n`.
-/

namespace PliegoSeries

open Finset Real

theorem exp_neg_le_factorial_div (y : ℝ) (hy : 0 < y) (k : ℕ) :
    exp (-y) ≤ (k.factorial : ℝ) / y ^ k := by
  have h := Real.pow_div_factorial_le_exp y hy.le k
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hyk : 0 < y ^ k := pow_pos hy k
  rw [div_le_iff₀ hfac] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos y) hyk]
  linarith

theorem sum_Icc_inv_sq_le (N L : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc N L, ((n : ℝ) ^ 2)⁻¹ ≤ 2 / N := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) (N - 1) (L + 1)
  have e : Icc N L = Ioo (N - 1) (L + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega
  have e2 : ((N - 1 : ℕ) : ℝ) + 1 = N := by
    rw [Nat.cast_sub hN]; push_cast; ring
  rw [e]
  rw [e2] at h
  exact h

end PliegoSeries
