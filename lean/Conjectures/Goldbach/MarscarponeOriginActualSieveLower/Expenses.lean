import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.PrimeWave

namespace OriginSieve
open Filter Finset SieveDirect ChenCore
noncomputable section

lemma expenses (C : ℝ) (hc : 0 < C) :
    ∀ᶠ N : ℕ in atTop, (labels N).card ≤ tiny N ∧ C*Real.log (2*N) ≤ tiny N := by
  obtain ⟨B,_,hb⟩ := exists_nat_log_pow_le_rpow (c := 1/27) (α := 1/100000)
    (by norm_num) (by norm_num) 3
  obtain ⟨D,_,hd⟩ := exists_nat_log_pow_le_rpow (c := 1/(2*C)) (α := 1/100000)
    (by positivity) (by norm_num) 1
  have lg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop D,lg.eventually_ge_atTop 1,
    eventually_ge_atTop 2] with N hB hD hl hN
  change 1 ≤ Real.log N at hl
  constructor
  · have h : (Nat.log 2 N : ℝ) ≤ 2*Real.log N := by
      refine (nat_log2_le_real_log_div hN).trans ?_
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [Real.log_two_gt_d9]
    have hs : (labels N).card = (Nat.log 2 N+1)^3 := by
      simp [labels,pow_succ,mul_assoc]
    rw [hs,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    refine (pow_le_pow_left₀ (by positivity) (by linarith : (Nat.log 2 N : ℝ)+1 ≤ 3*Real.log N) 3).trans ?_
    unfold tiny
    linarith only [hb N hB]
  · rw [Real.log_mul (by norm_num) (by positivity)]
    have hi := hd N hD
    rw [pow_one,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hi
    unfold tiny
    nlinarith [Real.log_two_lt_d9]

lemma pay {N : ℕ} (ht : 2 ≤ tiny N) (hn : 2 ≤ N) :
    tiny N * (1 + tiny N * (tiny N^3 * Real.sqrt N)) ≤ noise N := by
  have ht' : 1 ≤ tiny N := by linarith
  have hs := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
  have h1 : 1 ≤ tiny N^4 * Real.sqrt N :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht') hs
  calc
    _ ≤ tiny N * (tiny N * (tiny N^4 * Real.sqrt N)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith only [h1,mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ tiny N^4 * Real.sqrt N)]
    _ = tiny N^6 * Real.sqrt N := by ring
    _ ≤ _ := by
      have h : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      unfold tiny noise
      rw [← Real.rpow_mul_natCast (by positivity),Real.sqrt_eq_rpow,← Real.rpow_add (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)
end
end OriginSieve
