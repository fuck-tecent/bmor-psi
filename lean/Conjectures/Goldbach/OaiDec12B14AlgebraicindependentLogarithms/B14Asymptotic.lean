import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Levels
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.
-- Adapted for the Goldbach module layout and strict checks.
-- Further changes for B14: use explicit positive casts and normalize powers and inverses.

-- MixedTate.LoopD.Scales
section
namespace OAI.NumberTheory.Transcendence.LoopD
open Mobile MixedTate.Kalman Filter Real

private lemma gap {x : ℝ} (hx : 10000 ≤ x) {i j : ℕ} (h : i < j) :
    10000 * x^i ≤ x^j := by
  have h1 : 1 ≤ x := by linarith
  apply le_trans _ (pow_le_pow_right₀ h1 h)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hx (by positivity)

private lemma binary_log (s n : ℕ) :
    (s:ℝ)^n / 2 ≤ log ((2 ^ (s^n) : ℕ):ℝ) ∧
    log ((2 ^ (s^n) : ℕ):ℝ) ≤ (s:ℝ)^n := by
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) (by positivity)
  · exact mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9])

private lemma primary_log (s : ℕ) (p : Nat.Primes) (hp : p.val ≤ s) :
    (s:ℝ)^20000 / 2 ≤ log (primary s p) ∧ log (primary s p) ≤ (s:ℝ)^20001 := by
  rw [primary, digits_def, Nat.cast_pow, Real.log_pow, Nat.cast_pow]
  have hp2 : (2:ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  have hp0 : (0:ℝ) < p.val := by linarith
  constructor
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (le_trans (by linarith only [Real.log_two_gt_d9])
      (Real.log_le_log (by norm_num) hp2)) (by positivity)
  · rw [pow_succ (s:ℝ) 20000]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_self hp0.le).trans (by exact_mod_cast hp))
      (by positivity)

private lemma extra_log (s : ℕ) (hs : 1 ≤ (s:ℝ)) :
    (s:ℝ)^5000 / 2 ≤ log (extra s) ∧ log (extra s) ≤ 2 * (s:ℝ)^5000 := by
  have h := binary_log s 5000
  have he : (1:ℝ) ≤ ((2^(s^5000):ℕ):ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  rw [extra_def, Nat.cast_add, Nat.cast_one]
  constructor
  · exact h.1.trans (Real.log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one))
  · apply le_trans (Real.log_le_log (by positivity)
      (show ((2^(s^5000):ℕ):ℝ) + 1 ≤ 2 * ((2^(s^5000):ℕ):ℝ) by linarith only [he]))
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [h.2,Real.log_two_lt_d9,one_le_pow₀ (n:=5000) hs]

private lemma cast_pos_of_neZero (n : ℕ) [NeZero n] : 0 < (n : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))

private lemma log_level_split (s : ℕ) (p : Nat.Primes) :
    log (level s p) = log (primary s p) + log (extra s) := by
  rw [level, Nat.cast_mul, Real.log_mul (cast_pos_of_neZero (primary s p)).ne'
    (cast_pos_of_neZero (extra s)).ne']

private lemma exp_twice {x y : ℝ} (h : x + 1 ≤ y) : 2 * exp x ≤ exp y := by
  rw [mul_comm]
  apply le_trans _ (Real.exp_le_exp.mpr h)
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1]) (Real.exp_nonneg _)

set_option maxHeartbeats 2500000 in
theorem WorldScales.assemblyStep : WorldScales := by
  have ht : Tendsto (fun s : ℕ => exp (s:ℝ) / (s:ℝ)^20002) atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop 20002).comp tendsto_natCast_atTop_atTop
  unfold WorldScales
  filter_upwards [eventually_ge_atTop 10000, ht.eventually (eventually_ge_atTop 1)] with s hs hf
  intro p hp B hB b _ _ hb
  have hb' : (Fintype.card b : ℝ) ≤ s := by exact_mod_cast hb
  have sx : 10000 ≤ (s:ℝ) := by exact_mod_cast hs
  have s1 : 1 ≤ (s:ℝ) := by linarith only [sx]
  have s0 : 0 < (s:ℝ) := zero_lt_one.trans_le s1
  have huge : (s:ℝ)^20002 ≤ exp s := (one_le_div (by positivity)).mp hf
  have k := binary_log s 10000
  rw [← alphabet_def] at k
  have kp := cast_pos_of_neZero (alphabet s)
  have lp := cast_pos_of_neZero (level s p)
  have pp := cast_pos_of_neZero (primary s p)
  have hpr := primary_log s p hp
  have hex := extra_log s s1
  have split := log_level_split s p
  have gl : log (level s p) ≤ exp s := by
    apply le_trans _ huge
    linarith only [split,hpr.2,hex.2,gap sx (by decide : 20001 < 20002),
      gap sx (by decide : 5000 < 20002),show 0 ≤ (s:ℝ)^20002 by positivity]
  have gk : exp ((s:ℝ)^1000) ≤ alphabet s := by
    apply (Real.le_log_iff_exp_le kp).mp
    linarith only [k.1,gap sx (by decide : 1000 < 10000),show 0 ≤ (s:ℝ)^1000 by positivity]
  have sy : (s:ℝ) ≤ (s:ℝ)^1000 := le_self_pow₀ s1 (by decide)
  have large : (s:ℝ) ≤ alphabet s :=
    sy.trans ((Layout.expMajorant _).trans gk)
  have hs2 : (2:ℝ)^s ≤ exp s := by
    simpa only [Real.exp_nat_mul, mul_one] using
      (show (2:ℝ)^s ≤ exp ((s:ℝ)*1) by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _)
  have hb0 : 0 < B := zero_lt_one.trans_le hB
  have oh : 11 * exp s ≤ exp ((s:ℝ)^25000) := by
    have h : (s:ℝ) + 10 ≤ (s:ℝ)^25000 := by
      have h := gap sx (by decide : 1 < 25000)
      rw [pow_one] at h
      linarith only [h,sx]
    apply le_trans _ (Real.exp_le_exp.mpr h)
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 10]) (by positivity)
  have hE : exp s ≤ exp s * B := le_mul_of_one_le_right (by positivity) hB
  have hO := mul_le_mul_of_nonneg_right oh hb0.le
  refine ⟨⟨Fintype.card_pos,hb,gk,?_,?_,?_⟩,?_,?_,gl,?_,?_,?_,?_,?_,?_⟩
  · apply (Real.le_log_iff_exp_le lp).mp
    linarith only [split,hpr.1,hex.1,gap sx (by decide : 250 < 20000),
      show 0 ≤ (s:ℝ)^250 by positivity, show 0 ≤ (s:ℝ)^5000 by positivity]
  · apply (Real.log_le_iff_le_exp lp).mp
    rw [cfg_ell, overhead_def]
    linarith only [hO,gl,hE,Real.exp_pos s]
  · rw [cfg_k,cfg_ell,overhead_def]
    apply le_trans _ (le_mul_of_one_le_right (Real.exp_nonneg _) hB)
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Nat.cast_add, Nat.cast_ofNat]
    have hh : (Fintype.card b:ℝ) + 10 ≤ 2 * s := by linarith only [hb',sx]
    apply le_trans (mul_le_mul hh k.2 (Real.log_natCast_nonneg _) (by positivity))
    rw [mul_assoc, ← pow_succ']
    change 2 * (s:ℝ)^10001 ≤ (s:ℝ)^25000
    linarith only [gap sx (by decide : 10001 < 25000),show 0 ≤ (s:ℝ)^10001 by positivity]
  · rw [Config.goodPrec, cfg_k, cfg_ell, overhead_def, hcap_def, precision_def,
      le_div_iff₀ (Real.exp_pos _)]
    have h : exp ((s:ℝ)^40) * ((alphabet s:ℝ)^1000 * exp ((s:ℝ)^25000)) *
        exp ((s:ℝ)^90) ≤ exp ((s:ℝ)^30000) := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
        Real.log_pow,Real.log_exp,Real.log_exp,Real.log_exp, Nat.cast_ofNat]
      linarith only [k.2,gap sx (by decide : 40 < 30000),gap sx (by decide : 90 < 30000),
        gap sx (by decide : 10000 < 30000),gap sx (by decide : 25000 < 30000),
        show 0 ≤ (s:ℝ)^30000 by positivity]
    convert mul_le_mul_of_nonneg_right h hb0.le using 1
    ring
  · exact k.2.trans ((pow_le_pow_right₀ s1 (by decide : 10000 ≤ 20002)).trans huge)
  · apply le_trans (mul_le_mul_of_nonneg_right hs2 (by positivity))
    apply (Real.log_le_log_iff (by positivity) lp).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Nat.cast_ofNat]
    linarith only [split,hpr.1,hex.1,k.2,gap sx (by decide : 10000 < 20000),
      le_self_pow₀ s1 (by decide : 10000 ≠ 0), show 0 ≤ (s:ℝ)^5000 by positivity,s1]
  · rw [bits,overhead_def]
    linarith only [hO,hE,gl,mul_le_mul_of_nonneg_right hs2 hb0.le]
  · rw [Config.planeCount,cfg_k,cfg_s,Real.rpow_def_of_pos kp,lastWidth_def]
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    have hi : (s:ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith only [sx])
    have h := mul_le_mul_of_nonneg_left hi (Real.log_natCast_nonneg (alphabet s))
    linarith only [h,k.1,(binary_log s 6000).2,gap sx (by decide : 6000 < 10000),
      show 0 ≤ (s:ℝ)^6000 by positivity]
  · rw [Config.tiny,cfg_s,div_le_iff₀ lp]
    apply le_trans (mul_le_mul_of_nonneg_left hs2 pp.le)
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp,Real.log_exp]
    linarith only [split,hex.1,gap sx (by decide : 250 < 5000),le_self_pow₀ s1 (by decide : 250 ≠ 0),s1]
  · rw [Config.stepPrec,cfg_s,hcap_def,bits,precision_def]
    have he : 2 * exp ((s:ℝ)^10) ≤ exp ((s:ℝ)^90) := by
      apply exp_twice
      linarith only [gap sx (by decide : 10 < 90),one_le_pow₀ (n:=10) s1]
    have hn : 2 * exp s ≤ exp ((s:ℝ)^30000) := by
      apply exp_twice
      have h := gap sx (by decide : 1 < 30000)
      rw [pow_one] at h
      linarith only [h,sx]
    have h1 := mul_le_mul_of_nonneg_right he
      (show 0 ≤ exp ((s:ℝ)^30000)*B / exp ((s:ℝ)^90) by positivity)
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne'] at h1
    linarith only [h1,mul_le_mul_of_nonneg_right hn hb0.le,mul_le_mul_of_nonneg_right hs2 hb0.le]
  · rw [Config.D,cfg_k]
    push_cast
    have hk1 := s1.trans large
    calc
      _ ≤ (alphabet s:ℝ) * alphabet s * alphabet s := by
        have h200 : (200:ℝ) ≤ alphabet s := (le_trans (by norm_num) sx).trans large
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h200 (hb'.trans large) (Nat.cast_nonneg _) kp.le) kp.le
      _ ≤ _ := by rw [← sq,← pow_succ]; exact pow_le_pow_right₀ hk1 (by decide)

end OAI.NumberTheory.Transcendence.LoopD
end
