import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod

/- TwoScale -/
section

/-! The truncated binary length, its normalization, and the negligible padding. -/

namespace Lin2

open Filter
open scoped Topology

noncomputable section

def len (N : ℕ) : ℕ := 99999999 * Nat.log 2 N / 100000000

def factor : ℝ := Real.log 2 / (2*(99999999/100000000))

theorem factor_le : factor ≤ 0.3465741 := by
  unfold factor
  rw [div_le_iff₀ (by norm_num)]
  linarith [Real.log_two_lt_d9]

theorem len_grows : Tendsto len atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2^(2*k) : ℕ)] with N hN
  have h := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) hN
  unfold len
  omega

private lemma len_logs (N : ℕ) (hN : 0 < N) :
    (len N:ℝ)*Real.log 2 ≤ (99999999/100000000:ℝ)*Real.log N ∧
    (99999999/100000000:ℝ)*Real.log N ≤ ((len N:ℝ)+2)*Real.log 2 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hbot : (2:ℝ)^(Nat.log 2 N) ≤ (N:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have htop : (N:ℝ) < (2:ℝ)^((Nat.log 2 N)+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) N
  have h₁ := Real.log_le_log (by positivity) hbot
  have h₂ := Real.log_le_log hn htop.le
  rw [Real.log_pow] at h₁
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at h₂
  have h₃ : (len N:ℝ)*100000000 ≤ 99999999*(Nat.log 2 N:ℝ) := by
    exact_mod_cast (Nat.div_mul_le_self (99999999*Nat.log 2 N) 100000000)
  have h₄ : 99999999*(Nat.log 2 N:ℝ) < 100000000*((len N:ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ (99999999*Nat.log 2 N) (by decide : 0 < 100000000)
  constructor
  · linarith [mul_le_mul_of_nonneg_right h₃ htwo.le]
  · linarith [mul_le_mul_of_nonneg_right h₄.le htwo.le]

theorem len_scale :
    Tendsto (fun N : ℕ => Real.log N / (2*(len N : ℝ))) atTop (𝓝 factor) := by
  have hg : Tendsto (fun N => (len N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp len_grows
  have hu : Tendsto (fun N => factor + 2*factor/(len N:ℝ)) atTop (𝓝 factor) := by
    simpa only [add_zero] using (hg.const_div_atTop (2*factor)).const_add factor
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ),len_grows.eventually (eventually_gt_atTop 0)]
      with N hN hlen
    have hl : 0 < (len N:ℝ) := by exact_mod_cast hlen
    unfold factor
    field_simp
    linarith [(len_logs N hN).1]
  · filter_upwards [eventually_gt_atTop (0:ℕ),len_grows.eventually (eventually_gt_atTop 0)]
      with N hN hlen
    have hl : 0 < (len N:ℝ) := by exact_mod_cast hlen
    unfold factor
    field_simp
    linarith [(len_logs N hN).2]

theorem len_bound (N : ℕ) (hN : 0 < N) :
    (2:ℝ)^(len N) ≤ (N:ℝ)^((99999999/100000000):ℝ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_rpow hn]
  exact (len_logs N hN).1

theorem len_mul_bound (b : ℕ) :
    Tendsto (fun N : ℕ => (2:ℝ)^(len N)*(Real.log N)^b/(N:ℝ)) atTop (𝓝 0) := by
  have hu : Tendsto (fun N : ℕ => (Real.log N)^b/(N:ℝ)^(1-99999999/100000000:ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (b:ℝ)
        (by norm_num : (0:ℝ) < 1-99999999/100000000)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
    have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    rw [Real.rpow_sub hn, Real.rpow_one, div_div_eq_mul_div, mul_comm ((Real.log N)^b)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (len_bound N hN) (pow_nonneg hlog b)) hn.le

theorem len_pad : Tendsto (fun N : ℕ => (2:ℝ)^(len N)/(N:ℝ)) atTop (𝓝 0) := by
  simpa using len_mul_bound 0

end

end Lin2

end
