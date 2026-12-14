import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.RosserAllocation

/-!
Control the difference between the dyadic label and the true logarithmic
position. The labels and the basic estimates are from
Conjectures.Goldbach.RoughSemiprimeJointTenth.RosserAllocation,
goldbach-proofs 535756d182695a46dcc52db63def774131db933d, Apache-2.0.
-/

noncomputable section
namespace Wang2.Tail
open WangSieve

theorem bin_close {k N p : ℕ} (hk : 0 < k) (hN : 2 ≤ N) (hl : 2^k ≤ 2*N)
    (hu : N ≤ 2^k) (hp : 0 < p) (hc : (p:ℝ) ≤ (2^k:ℝ) ^ (201/1000:ℝ)) :
    |Wang2.Sort.bin k p - Real.log p / Real.log N| ≤ 1/(k:ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN' : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have ht := h2.trans_le hN'
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hB : 0 < Real.log (2^k:ℝ) := by rw [Real.log_pow]; positivity
  have hlo : Real.log N ≤ Real.log (2^k:ℝ) :=
    Real.log_le_log hN0 (by exact_mod_cast hu)
  have hhi : Real.log (2^k:ℝ) ≤ Real.log 2 + Real.log N := by
    rw [← Real.log_mul (by norm_num) hN0.ne']
    exact Real.log_le_log (by positivity) (by exact_mod_cast hl)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hpL := Real.log_le_log hp0 hc
  rw [Real.log_rpow (by positivity)] at hpL
  have hx : Real.log p / Real.log N ≤ 1 := by
    rw [div_le_iff₀ ht]
    linarith only [hN',h2,hhi,hpL]
  have heq : 1/(k:ℝ) * Real.log (2^k:ℝ) = Real.log 2 := by
    rw [Real.log_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0), one_mul]
  have hcov := Real.log_le_log hp0 (JointTenth.Sort.bin_covers hk hc)
  rw [Real.log_rpow (by positivity)] at hcov
  have hpos := div_nonneg (Real.log_natCast_nonneg p) ht.le
  have hsub := mul_le_mul_of_nonneg_left hlo hpos
  have hadd := mul_le_mul_of_nonneg_left hhi hpos
  rw [div_mul_cancel₀ _ ht.ne'] at hsub
  rw [mul_add,div_mul_cancel₀ _ ht.ne'] at hadd
  have hbound := mul_le_mul_of_nonneg_right hx h2.le
  change |JointTenth.Sort.bin k p - _| ≤ _
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ hB
    rw [neg_mul,heq,sub_mul]
    linarith only [hadd,hbound,hcov]
  · apply le_of_mul_le_mul_right _ hB
    rw [heq,sub_mul]
    linarith only [hsub, JointTenth.Sort.bin_log hk hp]

theorem bin_close_band {k N p : ℕ} {η z : ℝ} (hk : 0 < k) (hN : 2 ≤ N)
    (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k) (hz : z ≤ 0.162) (hp : p ∈ band η z N) :
    |Wang2.Sort.bin k p - Real.log p / Real.log N| ≤ 1/(k:ℝ) := by
  apply bin_close hk hN hl hu (band_gt hp).1.pos
  refine (band_mem.mp hp).2.2.2.2.trans ?_
  have hone : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact (Real.rpow_le_rpow_of_exponent_le hone (by linarith : z ≤ 201/1000)).trans
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num))

end Wang2.Tail
end
