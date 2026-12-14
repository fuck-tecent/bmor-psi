import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.RiemannZeta.AsymptoticsAndMeans
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.CriticalMeanValues

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.RiemannZeta.CriticalMeanSquare (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

open Complex Real Finset Filter MeasureTheory
open scoped Topology Asymptotics
open LixiangAnalyticNumberTheory.DirichletSeries

namespace LixiangAnalyticNumberTheory.RiemannZeta

theorem mean_sq_riemannZeta_half_asymptotic :
    (fun T : ℝ => ∫ t in (1:ℝ)..T, ‖riemannZeta ((1/2:ℂ)+t*I)‖^2) ~[atTop]
      (fun T : ℝ => T*Real.log T) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · apply criticalMeanSquare_of_approx continuous_riemannZeta_half (fun _ => 1)
      (fun _ => by simp) (zero_le_one) _ (fun T => ⌊T⌋₊+1) _ _
    · exact ⟨0,fun M => by simp only [harmonicMass,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,
        Rat.cast_natCast,norm_one,one_pow,one_div,one_mul,sub_self,abs_zero,le_refl]⟩
    · refine ⟨2,by norm_num,?_⟩
      filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
      refine ⟨le_rfl,?_⟩
      push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ T)]
    · obtain ⟨C,_,H⟩ := mean_sq_zeta_sub_long_dirichletPoly_half
      exact ⟨C,(eventually_ge_atTop (1:ℝ)).mono (fun T h => H h)⟩
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T h
    exact mul_ne_zero (by linarith) (Real.log_pos h).ne'

end LixiangAnalyticNumberTheory.RiemannZeta
