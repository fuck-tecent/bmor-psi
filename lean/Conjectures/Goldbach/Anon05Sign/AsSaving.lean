import Conjectures.Goldbach.Anon05Sign.AsEstimate
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical ComplexConjugate
noncomputable section
namespace As05


lemma shrink {x : ℝ} (hx : 1 ≤ x) : √x ≤ x := by
  rw [sqrt_le_iff]
  exact ⟨by linarith, by nlinarith⟩

lemma saving : ∀ᶠ r : ℝ in atTop,
    294 * exp (-√(log r)) * (4096 * log r)^4 < 1 := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [h.eventually_lt_const (show (0:ℝ) < 1/(294 * 4096^4) by norm_num),
    eventually_ge_atTop (1:ℝ)] with r he hr
  change (√(log r))^8 * exp (-√(log r)) < 1/(294 * 4096^4) at he
  rw [show (8:ℕ) = 2*4 by decide,pow_mul,sq_sqrt (log_nonneg hr),
    lt_div_iff₀ (by positivity)] at he
  exact (show 294 * exp (-√(log r)) * (4096 * log r)^4 =
    log r ^ 4 * exp (-√(log r)) * (294 * 4096^4) by ring).trans_lt he

lemma upper_window : ∀ᶠ r : ℝ in atTop,
    (4096*log r)^(1.005:ℝ) ≤ (log r)^(1.01:ℝ) := by
  have h := (tendsto_rpow_atTop (show (0:ℝ) < 0.005 by norm_num)).comp Real.tendsto_log_atTop
  filter_upwards [h.eventually (eventually_ge_atTop ((4096:ℝ)^(1.005:ℝ))),
    eventually_gt_atTop (1:ℝ)] with r he hr
  have hl := log_pos hr
  change (4096:ℝ)^(1.005:ℝ) ≤ log r ^ (0.005:ℝ) at he
  rw [Real.mul_rpow (by norm_num) hl.le, show (1.01:ℝ) = 0.005+1.005 by norm_num,
    Real.rpow_add hl]
  exact mul_le_mul_of_nonneg_right he (by positivity)

lemma savings_arithmetic {x y t u : ℝ} (hx : 1 ≤ x) (ht : 0 < t)
    (h2 : y ≤ x*u) (hh : 294*u*(4096*t)^4 < 1) :
    47*x*u + 247*y < x / (4096*t)^4 := by
  have h3 := mul_lt_mul_of_pos_left hh (zero_lt_one.trans_le hx)
  rw [lt_div_iff₀ (by positivity)]
  calc
    _ ≤ (47*x*u + 247*(x*u)) * (4096*t)^4 := by gcongr
    _ = x * (294 * u * (4096 * t)^4) := by ring
    _ < _ := by simpa only [mul_one] using h3

set_option maxRecDepth 30000 in
lemma convert_error {r : ℝ} (hr : 1 ≤ r) (hl : 1 ≤ log r)
    (hh : 294 * exp (-√(log r)) * (4096 * log r)^4 < 1) :
    47*r^4096*exp (-√(log r)) + 247*r^4094 < r^4096 / log (r^4096) ^ 4 := by
  have hr0 : 0 < r := by linarith
  have hl0 : 0 < log r := by linarith
  have h1 : 1 ≤ r ^ 2 * exp (-√(log r)) := by
    rw [show r ^ 2 = exp (2*log r) by rw [two_mul,Real.exp_add,Real.exp_log hr0,sq],
      ← Real.exp_add]
    exact Real.one_le_exp (by linarith [shrink hl])
  have h2 : r^4094 ≤ r^4096 * exp (-√(log r)) := by
    calc
      _ ≤ r^4094 * (r^2 * exp (-√(log r))) := le_mul_of_one_le_right (by positivity) h1
      _ = _ := by ring
  rw [Real.log_pow,Nat.cast_ofNat]
  have ho : 1 ≤ r^4096 := one_le_pow₀ hr
  generalize r^4096 = x at ho h2 ⊢
  generalize r^4094 = y at h2 ⊢
  exact savings_arithmetic ho hl0 h2 hh

end As05
