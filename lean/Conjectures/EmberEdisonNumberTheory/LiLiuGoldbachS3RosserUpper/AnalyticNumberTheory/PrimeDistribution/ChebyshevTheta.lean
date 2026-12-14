import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.PrimeNumberTheorem

/-
SPDX-License-Identifier: Apache-2.0
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source AnalyticNumberTheory.PrimeDistribution.ChebyshevTheta (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.PrimeDistribution

open Asymptotics Filter Real
open scoped Chebyshev

theorem chebyshevTheta_error :
    (Chebyshev.theta - id) =O[atTop] fun x : ℝ => x / log x := by
  obtain ⟨c, hc, htheta⟩ :=
    LixiangAnalyticNumberTheory.PrimeDistribution.theta_sub_id_isBigO_exp
  have hpow : (fun x : ℝ => Real.sqrt (log x) ^ (-2 : ℝ)) =ᶠ[atTop]
      fun x => (log x)⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two,
      Real.sq_sqrt (Real.log_nonneg hx)]
  have hdecay : (fun x : ℝ => exp (-c * Real.sqrt (log x))) =o[atTop]
      fun x => (log x)⁻¹ :=
    ((isLittleO_exp_neg_mul_rpow_atTop hc (-2)).comp_tendsto
      (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).congr'
      (Eventually.of_forall fun _ => rfl) hpow
  have hscale : (fun x : ℝ => x * exp (-c * Real.sqrt (log x))) =o[atTop]
      fun x => x / log x := by
    simpa only [Pi.mul_apply, div_eq_mul_inv] using
      (isBigO_refl (fun x : ℝ => x) atTop).mul_isLittleO hdecay
  exact (htheta.trans hscale.isBigO).congr_left (fun _ => rfl)

theorem chebyshevTheta_endpoint_error :
    (fun x : ℝ => (Chebyshev.theta x - x) / (x * log x)) =O[atTop]
      fun x : ℝ => 1 / (log x) ^ 2 := by
  have hkernel : (fun x : ℝ => (x * log x)⁻¹) =O[atTop]
      fun x : ℝ => (x * log x)⁻¹ :=
    isBigO_refl _ _
  have h := chebyshevTheta_error.mul hkernel
  refine h.congr' ?_ ?_
  · exact Eventually.of_forall fun x => by simp [div_eq_mul_inv]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlog : log x ≠ 0 := (Real.log_pos hx).ne'
    field_simp

end AnalyticNumberTheory.PrimeDistribution
