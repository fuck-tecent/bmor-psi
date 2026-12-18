import Mathlib

open Real Filter Finset

namespace Mesh24

theorem sum_half (N : ℕ) :
    (∑ n ∈ Icc 2 N, 1 / √(n:ℝ)) ≤ 2*√(N:ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hn : N = 0
    · subst N
      norm_num
    rw [sum_Icc_succ_top (by omega)]
    have hle : √(N:ℝ) ≤ √(N.succ:ℝ) := sqrt_le_sqrt (by simp)
    have hh : 1 / √(N.succ:ℝ) ≤ 2*(√(N.succ:ℝ) - √(N:ℝ)) := by
      rw [div_le_iff₀ (by positivity : 0 < √(N.succ:ℝ))]
      have ha := sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
      have hb := sq_sqrt (Nat.cast_nonneg (α := ℝ) N.succ)
      have heq : (N.succ:ℝ) = N + 1 := by simp
      nlinarith [sq_nonneg (√(N.succ:ℝ) - √(N:ℝ))]
    linarith

/-- The exponent 31 saves half a power from the square root of the polynomial length.
It still makes 44/31 strictly smaller than the Riemann–Siegel error exponent. -/
theorem gw_scales (A : ℝ) :
    ∀ᶠ q : ℝ in atTop, 100 ≤ q ∧ 100 ≤ log q ∧
    31 * log q ≤ 2*q^16 ∧
    ∀ u H : ℝ, 0 ≤ u → u ≤ 2*q^16+5 → 0 ≤ H → H ≤ 22 * log q + 1 →
    u*H/(31*log q) + (4+18*H)*(2*√(exp (31*log q))) + A*(1+H) ≤ 1.44*q^16 := by
  have ho := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).def
    (show (0:ℝ) < 1/1000000 by norm_num)
  filter_upwards [eventually_ge_atTop (100:ℝ), eventually_ge_atTop A,
    tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ)), ho] with q hq ha hl he
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hs : 1000000 * log q ≤ √q := by
    rw [← sqrt_eq_rpow, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < log q),
      Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg q)] at he
    linarith
  have hsq : √q ≤ q := by nlinarith [sq_sqrt hq0.le]
  have hp : q ≤ q^16 := le_self_pow₀ hq1 (by decide : (16:ℕ) ≠ 0)
  refine ⟨hq, hl, by linarith, ?_⟩
  intro u H hu hu' hH hH'
  have hh : H ≤ 0.711 * (31*log q) := by linarith
  have hm : u*H/(31*log q) ≤ 1.424*q^16 := by
    rw [div_le_iff₀ (by linarith : 0 < 31*log q)]
    have hp' : u*0.711 ≤ 1.424*q^16 := by linarith
    linarith only [mul_le_mul_of_nonneg_left hh hu,
      mul_le_mul_of_nonneg_right hp' (show 0 ≤ 31*log q by linarith)]
  have hs' : √q * √(exp (31*log q)) = q^16 := by
    rw [← Real.sqrt_mul hq0.le, show exp (31*log q) = q^31 by
      rw [show (31:ℝ) = (↑(31:ℕ):ℝ) by norm_num, exp_nat_mul, exp_log hq0],
      show q*q^31 = (q^16)^2 by ring, Real.sqrt_sq (by positivity)]
  have hc : (4+18*H)*(2*√(exp (31*log q))) ≤ 0.002*q^16 := by
    rw [← hs']
    have h1 : 2*(4+18*H) ≤ 0.002*√q := by linarith
    linarith only [mul_le_mul_of_nonneg_right h1 (sqrt_nonneg (exp (31*log q)))]
  have ha' : A*(1+H) ≤ 0.001*q^16 := by
    have h1 : 1+H ≤ 0.001*q := by linarith
    have ht : q^2 ≤ q^16 := pow_le_pow_right₀ hq1 (by decide)
    nlinarith only [ht, mul_le_mul ha h1 (by linarith only [hH]) hq0.le]
  linarith [pow_pos hq0 16]

theorem log_deficit {q η h : ℝ} (hq : 1 ≤ q) (hη : 1/q^22 ≤ η) (hh : 1 ≤ h) :
    -log (1-exp (-(η*h))) ≤ 22*log q + 1 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q^22 := one_le_pow₀ hq
  let v := 1/q^22
  have hv : 0 < v := by unfold v; positivity
  have hv' : v ≤ 1 := (one_div_le_one_div_of_le one_pos hq1).trans (by norm_num)
  have hvη : v ≤ η*h := hη.trans (le_mul_of_one_le_right (hv.le.trans hη) hh)
  have he := add_one_le_exp v
  have hdiv : v/2 ≤ 1-exp (-v) := by
    rw [exp_neg, le_sub_comm, inv_le_comm₀ (exp_pos _) (by linarith : 0 < 1-v/2),
      inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-v/2)]
    nlinarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1-v/2),
      mul_nonneg hv.le (sub_nonneg.mpr hv')]
  have hdiv' : v/2 ≤ 1-exp (-(η*h)) :=
    hdiv.trans (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hvη)) 1)
  have hj := log_le_log (show 0 < v/2 by positivity) hdiv'
  rw [log_div hv.ne' (by norm_num), show log v = -(22*log q) by
      unfold v
      rw [one_div, log_inv, log_pow]
      norm_num] at hj
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end Mesh24
