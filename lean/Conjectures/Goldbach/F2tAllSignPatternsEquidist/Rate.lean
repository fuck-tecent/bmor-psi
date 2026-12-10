import Mathlib

open Finset

namespace F2tSignPatterns

theorem logarithmic_of_eventual {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) {N : ℕ}
    (hlarge : ∀ d : ℕ, N ≤ d → |f d| ≤ C / (d:ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 2 ≤ d → |f d| ≤ K * Real.log (d:ℝ) / (d:ℝ) := by
  let L : ℝ := ∑ n ∈ range N, |f n| * (n:ℝ)
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg i)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K := (C+L+1)/Real.log 2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro d hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hbd : |f d| * (d:ℝ) ≤ C+L := by
    by_cases hn : N ≤ d
    · exact ((le_div_iff₀ hd').mp (hlarge d hn)).trans (le_add_of_nonneg_right hL)
    · have hsum : |f d| * (d:ℝ) ≤ L := single_le_sum
          (f := fun n : ℕ => |f n| * (n:ℝ)) (fun i _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg i))
          (mem_range.mpr (by omega : d < N))
      linarith
  apply (le_div_iff₀ hd').mpr
  calc
    _ ≤ C+L := hbd
    _ ≤ C+L+1 := by linarith
    _ = K * Real.log 2 := (div_mul_cancel₀ _ hlog.ne').symm
    _ ≤ K * Real.log (d:ℝ) := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) (by exact_mod_cast hd)) hK.le

end F2tSignPatterns
