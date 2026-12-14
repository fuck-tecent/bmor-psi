import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.CahenAbsolute

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.DirichletSeries.OrdinaryCahen (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section

namespace LixiangAnalyticNumberTheory.DirichletSeries

open DirichletFrequency

theorem abscissaOfConvergence_eq_prefix_rate {a : ℕ → ℂ} (h : ¬ DirichletConvergesAt a 0) :
    abscissaOfConvergence a = logarithmic.exponentialRate (fun n => coeffPartialSum a (n+1)) := by
  simpa only [logarithmic_abscissa, logarithmic_partialSum, coeffPartialSum_eq_dirichletPartialSum_zero]
    using logarithmic.abscissa_eq_exponentialRate_prefix (fun n => a (n+1))
      (fun hc => h ((logarithmic_convergesAt a 0).mp hc))

theorem abscissaOfConvergence_eq_tail_rate {a : ℕ → ℂ} (h : DirichletConvergesAt a 0) :
    abscissaOfConvergence a =
      logarithmic.exponentialRate (fun n => dirichletSum a 0 - coeffPartialSum a n) := by
  simpa only [logarithmic_abscissa, logarithmic_sum, logarithmic_partialSum,
    coeffPartialSum_eq_dirichletPartialSum_zero] using
    logarithmic.abscissa_eq_exponentialRate_tail (fun n => a (n+1)) ((logarithmic_convergesAt a 0).mpr h)

theorem abscissaOfAbsConv_eq_prefix_rate {a : ℕ → ℂ} (h : ¬ Summable (fun k => ‖a (k+1)‖)) :
    LSeries.abscissaOfAbsConv a =
      logarithmic.exponentialRate (fun n => ((∑ k ∈ Finset.range (n+1), ‖a (k+1)‖ : ℝ) : ℂ)) := by
  simpa only [logarithmic_absoluteAbscissa] using
    logarithmic.absoluteAbscissa_eq_exponentialRate_prefix (fun k => a (k+1)) h

theorem abscissaOfAbsConv_eq_tail_rate {a : ℕ → ℂ} (h : Summable (fun k => ‖a (k+1)‖)) :
    LSeries.abscissaOfAbsConv a =
      logarithmic.exponentialRate (fun n => ((∑' k, ‖a (k+n+1)‖ : ℝ) : ℂ)) := by
  simpa only [logarithmic_absoluteAbscissa] using
    logarithmic.absoluteAbscissa_eq_exponentialRate_tail (fun k => a (k+1)) h

end LixiangAnalyticNumberTheory.DirichletSeries
