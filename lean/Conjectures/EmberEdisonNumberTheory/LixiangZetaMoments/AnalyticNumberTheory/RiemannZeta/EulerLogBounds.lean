import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.RiemannZeta.HadamardProduct
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.PositiveMajorant

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.RiemannZeta.EulerLogBounds (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section

open Complex
open scoped ComplexOrder

namespace LixiangAnalyticNumberTheory.RiemannZeta

theorem logZetaCoeff_nonneg (n : ℕ) : 0 ≤ logZetaCoeff n := by
  rw [logZetaCoeff, MulChar.one_apply (isUnit_of_subsingleton (n : ZMod 1)), one_mul,
    ← Complex.ofReal_div, Complex.zero_le_real]
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)

theorem lSeriesSummable_logZetaCoeff {s : ℂ} (hs : 1 < s.re) : LSeriesSummable logZetaCoeff s := by
  apply Summable.of_norm
  apply (LSeriesSummable_one_iff.mpr hs).norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  exact LSeries.norm_term_le s (by simpa using norm_logZetaCoeff_le_one n)

theorem norm_logZeta_le_log_norm_riemannZeta {a : ℝ} (ha : 1 < a) {s : ℂ} (hs : a ≤ s.re) :
    ‖logZeta s‖ ≤ Real.log ‖riemannZeta (a : ℂ)‖ := by
  have ha' : 1 < (a : ℂ).re := ha
  have hsum := lSeriesSummable_logZetaCoeff ha'
  rw [logZeta_eq_LSeries (ha.trans_le hs), ← logZeta_re_eq_log_norm ha',
    logZeta_eq_LSeries ha']
  exact LixiangAnalyticNumberTheory.DirichletSeries.norm_LSeries_le_re_of_nonnegative logZetaCoeff_nonneg hsum hs

end LixiangAnalyticNumberTheory.RiemannZeta
