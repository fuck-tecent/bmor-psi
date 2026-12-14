import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.LogPerronContours
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.AnalyticTools.LaplaceInversion

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.DirichletSeries.LogWeightedInversion (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section

open Complex Set MeasureTheory
open LixiangAnalyticNumberTheory.AnalyticTools

namespace LixiangAnalyticNumberTheory.DirichletSeries

theorem logWeightedSum_eq_of_laplaceTransform {a : ℕ → ℂ} {G : ℝ → ℂ} {σ x : ℝ}
    (hσ : 0 < σ) (ha : LSeriesSummable a (σ:ℂ)) (hx : 1 < x)
    (hc : ContinuousAt G (Real.log x))
    (hi : IntegrableOn (fun u : ℝ => Complex.exp (-(σ:ℂ)*u)*G u) (Ioi 0))
    (H : ∀ t : ℝ, laplaceTransform G ((σ:ℂ)+t*I) = LSeries a ((σ:ℂ)+t*I)/((σ:ℂ)+t*I)^2) :
    logWeightedSum a x = G (Real.log x) := by
  have hx₀ := zero_lt_one.trans hx
  have htrace : Integrable fun t : ℝ => laplaceTransform G ((σ:ℂ)+t*I) := by
    apply (integrable_logPerronTrace_LSeries hσ ha 1).congr
    apply ae_of_all _ fun t => ?_
    dsimp only
    rw [logPerronTrace_eq_cpow _ _ zero_lt_one,H]
    simp
  have h := laplace_inversion (σ := σ) (Real.log_pos hx) hc hi htrace
  rw [←h,logWeightedSum_eq_perron hx₀ hσ ha,bromwichIntegral]
  congr 1
  apply integral_congr_ae
  apply ae_of_all _ fun t => ?_
  dsimp only
  rw [H,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx₀.ne'),
    ←Complex.ofReal_log hx₀.le,mul_comm ((σ:ℂ)+t*I)]
  ring

end LixiangAnalyticNumberTheory.DirichletSeries
