import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace RepunitProof

theorem log_sum_lower (x n : ℕ) (hx : 2 ≤ x) (hn : 12 ≤ n) :
    ((n : ℝ) - 1) * Real.log (x : ℝ) ≤
      Real.log (∑ i ∈ Finset.range n, x ^ i : ℕ) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hs : x ^ (n - 1) ≤ ∑ i ∈ Finset.range n, x ^ i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (x ^ i))
      (Finset.mem_range.mpr (by omega))
  have hsR : (x : ℝ) ^ (n - 1) ≤ (∑ i ∈ Finset.range n, x ^ i : ℕ) := by
    exact_mod_cast hs
  have h := Real.log_le_log (pow_pos hx0 (n - 1)) hsR
  rw [Real.log_pow, Nat.cast_sub (by omega), Nat.cast_one] at h
  exact h

set_option maxRecDepth 16000 in
theorem small_of_height (x n : ℕ) (hx : 2 ≤ x) (hn : 12 ≤ n)
    (h : (2 / 5 : ℝ) * Real.log (∑ i ∈ Finset.range n, x ^ i : ℕ) ≤
      max 9 ((n : ℝ) / 3 * Real.log (x : ℝ) + 1 / 16) + 3.002) :
    x ^ (n - 6) < 2 ^ 67 := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hlpos : 0 < Real.log (x : ℝ) := Real.log_pos hx1
  have hs := log_sum_lower x n hx hn
  have ht := Real.log_two_gt_d9
  have hb : ((n : ℝ) - 6) * Real.log (x : ℝ) < 67 * Real.log 2 := by
    rcases le_total 9 ((n : ℝ) / 3 * Real.log (x : ℝ) + 1 / 16) with hc | hc
    · rw [max_eq_right hc] at h
      nlinarith
    · have hsmall : (n : ℝ) * Real.log (x : ℝ) ≤ 27 := by nlinarith
      nlinarith
  have hpow : (x : ℝ) ^ (n - 6) < (2 : ℝ) ^ 67 := by
    apply (Real.log_lt_log_iff (pow_pos hx0 _) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow, Nat.cast_sub (by omega)]
    norm_num only [Nat.cast_ofNat]
    exact hb
  exact_mod_cast hpow

end RepunitProof
