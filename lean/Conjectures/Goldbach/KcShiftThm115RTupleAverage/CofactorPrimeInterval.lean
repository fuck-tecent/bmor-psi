import Mathlib

open Finset Filter

namespace KcShiftTuple

/-- Lower bound for the actual denominator in the dyadic prime-cofactor mean. -/
theorem prime_interval_lower : ∀ᶠ Q : ℝ in atTop,
    Q ≤ 4 * (((Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime).card : ℝ) * Real.log Q := by
  have ht := Chebyshev.tendsto_theta_div_atTop
  have h₂ := (ht.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))).eventually
    (lt_mem_nhds (by norm_num : (7/8:ℝ)<1))
  filter_upwards [h₂, ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<5/4)),
    eventually_ge_atTop (2:ℝ)] with Q h₂Q h₁Q hQ
  have hQ0 : 0 < Q := by linarith
  change 7/8 < Chebyshev.theta (2*Q)/(2*Q) at h₂Q
  have hθ : Q/2 ≤ Chebyshev.theta (2*Q) - Chebyshev.theta Q := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 2*Q)).mp h₂Q,(div_lt_iff₀ hQ0).mp h₁Q]
  let S := (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime
  have hsub := Nat.primesLE_mono (Nat.floor_mono (show Q ≤ 2*Q by linarith))
  have hset : (⌊2*Q⌋₊).primesLE \ (⌊Q⌋₊).primesLE = S := by
    apply Finset.ext
    intro n
    rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
    change _ ↔ n ∈ (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime
    rw [mem_filter,mem_Ioc]
    by_cases hp : n.Prime <;> simp [hp]; omega
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE,←sum_sdiff_eq_sub hsub,hset] at hθ
  have hb : ∑ p ∈ S, Real.log p ≤ S.card * Real.log (2*Q) := calc
    _ ≤ ∑ _p ∈ S, Real.log (2*Q) := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hI,hpr⟩ := mem_filter.mp hp
          exact Real.log_le_log (by exact_mod_cast hpr.pos)
            ((Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp hI).2)
    _ = _ := by simp
  have hL : Real.log (2*Q) ≤ 2*Real.log Q := by
    rw [Real.log_mul (by norm_num) hQ0.ne']; linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hQ]
  change Q ≤ 4*(S.card : ℝ)*Real.log Q
  nlinarith only [hθ,hb,mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg S.card)]

end KcShiftTuple
