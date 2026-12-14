import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.DirichletSeries.VerticalOrder

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.DirichletSeries.PositiveMajorant (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

open Complex
open scoped ComplexOrder

namespace LixiangAnalyticNumberTheory.DirichletSeries

theorem norm_LSeries_le_re_of_nonnegative {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    {σ : ℝ} (hsum : LSeriesSummable a (σ : ℂ)) {s : ℂ} (hs : σ ≤ s.re) :
    ‖LSeries a s‖ ≤ (LSeries a (σ : ℂ)).re := by
  apply (norm_LSeries_le_tsum_norm_of_re_ge hsum hs).trans_eq
  rw [LSeries, Complex.re_tsum hsum]
  apply tsum_congr
  intro n
  exact (congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (LSeries.term_nonneg (ha n) σ))).symm

end LixiangAnalyticNumberTheory.DirichletSeries
