import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.RightHalfPlaneLowerBound
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.SmoothedPerron
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.LogPerronKernel

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.DirichletSeries.LogPerron (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section

open Complex Filter MeasureTheory Finset Set
open scoped Topology

namespace LixiangAnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable (F : DirichletFrequency) (a : ℕ → ℂ)

theorem integral_partialSum_logPerron {σ : ℝ} (hσ : 0 < σ) (u : ℝ) (N : ℕ) :
    (∫ t : ℝ, F.partialSum a ((σ : ℂ)+t*I) N * logPerronKernel σ u t)/(2*Real.pi) =
      ∑ n ∈ range N, a n * ((max (u-F n) 0 : ℝ) : ℂ) :=
  F.integral_partialSum_smoothedPerron a (fun z => z^2) (fun v => ((max v 0 : ℝ) : ℂ)) σ
    (integrable_logPerronKernel hσ) (integral_logPerronKernel hσ) u N

theorem norm_sum_absolute_line_le {σ : ℝ} (h : F.AbsConvergesAt a (σ : ℂ)) (t : ℝ) :
    ‖F.sum a ((σ : ℂ)+t*I)‖ ≤ ∑' n, ‖a n‖ * Real.exp (-σ*F n) :=
  h.norm_sum_le_right_halfPlane (by simp)

theorem integrable_sum_logPerron {σ : ℝ} (hσ : 0 < σ) (h : F.AbsConvergesAt a (σ : ℂ)) (u : ℝ) :
    Integrable (fun t : ℝ => F.sum a ((σ : ℂ)+t*I) * logPerronKernel σ u t) :=
  (F.integrable_tendsto_integral_partialSum_mul a h (integrable_logPerronKernel hσ u)).1

theorem logPerron_formula {σ : ℝ} (hσ : 0 < σ) (h : F.AbsConvergesAt a (σ : ℂ)) (u : ℝ) :
    (∫ t : ℝ, F.sum a ((σ : ℂ)+t*I) * logPerronKernel σ u t)/(2*Real.pi) =
      ∑ n ∈ range (F.count u), a n * ((u-F n : ℝ) : ℂ) := by
  have H := F.smoothedPerron_formula a (fun z => z^2) (fun v => ((max v 0 : ℝ) : ℂ)) h
    (integrable_logPerronKernel hσ) (integral_logPerronKernel hσ)
    (fun v hv => by simp [max_eq_right hv.le]) u
  apply H.trans
  refine sum_congr rfl fun n hn => ?_
  rw [max_eq_left (sub_nonneg.mpr (F.lt_count_iff.mp (mem_range.mp hn)))]

end LixiangAnalyticNumberTheory.DirichletSeries.DirichletFrequency
