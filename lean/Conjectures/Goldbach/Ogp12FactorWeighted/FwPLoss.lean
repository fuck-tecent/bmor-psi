import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Filter Topology

lemma fwLogLog_loss {ε : ℝ} (he : 0 < ε) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, C * (Real.log (Real.log X))^2 ≤ ε * Real.log X := by
  have h : Tendsto (fun x : ℝ => C * ((Real.log x)^2 / x)) atTop (𝓝 0) := by
    simpa only [mul_zero,Real.rpow_natCast_mul,Real.rpow_one,Real.rpow_two] using
      (tendsto_const_nhds (x := C)).mul
        (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  filter_upwards [Real.tendsto_log_atTop (eventually_gt_atTop 0),
      Real.tendsto_log_atTop ((tendsto_order.mp h).2 ε he)] with X hx hX
  exact ((div_lt_iff₀ hx).mp (by rw [mul_div_assoc]; exact hX)).le

theorem fwSelect_loss {ε : ℝ} (he : 0 < ε) (i j : ℕ) :
    ∀ᶠ X : ℝ in atTop, let G := Real.log X ^ i
                      let P := G ^ j
                      G^3 * P^(4*Real.log G / Real.log 2) ≤ X^ε := by
  let C := 3 * (i:ℝ) + (4 * i / Real.log 2) * (j:ℝ) * i
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop
      (Real.tendsto_log_atTop (eventually_ge_atTop 1)),fwLogLog_loss he C] with X hx hl hC
  have hx' : 0 < X := zero_lt_one.trans hx
  have hx'' := Real.log_pos hx
  change 1 ≤ Real.log (Real.log X) at hl
  dsimp only
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_rpow (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_rpow hx']
  apply le_trans _ hC
  have h₁ := mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide : (2:ℕ) ≠ 0))
    (show 0 ≤ 3 * (i:ℝ) by positivity)
  unfold C
  push_cast
  simp only [div_eq_mul_inv]
  linarith only [h₁]

end Conjectures.Goldbach.Ogp12FactorWeighted_aux
