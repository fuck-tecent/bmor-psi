import Mathlib

/-! An elementary numerical normalization for the reverse sieve. -/

namespace Wang2.Reverse

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
private lemma harmonic_bound : (75081/10000 : ℚ) ≤ harmonic 1023 := by decide +kernel

theorem euler_bound : 2 * Real.exp (-Real.eulerMascheroniConstant) < 1.124 := by
  have hg : (0.5766:ℝ) ≤ Real.eulerMascheroniConstant := by
    have hh := (Rat.cast_le (K:=ℝ)).2 harmonic_bound
    push_cast at hh
    have ht := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 1023
    have he : (↑(1023:ℕ) + 1:ℝ) = 2^10 := by norm_num
    rw [Real.eulerMascheroniSeq,he,Real.log_pow] at ht
    norm_num only [Nat.cast_ofNat] at ht
    linarith only [hh,ht,Real.log_two_lt_d9]
  rw [Real.exp_neg,← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  have he := (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5766) 7).trans
    (Real.exp_le_exp.mpr hg)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [he]

end Wang2.Reverse
