import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.LittlewoodStripGrowth
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.ExponentialSums.HigherLogarithmicBlocks

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.RiemannZeta.Littlewood (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

open Filter Complex
namespace LixiangAnalyticNumberTheory.RiemannZeta

theorem littlewood_strip_growth : LittlewoodStripGrowth :=
  littlewood_strip_growth_of_logarithmic_blocks ExponentialSums.logarithmic_block_power_saving

theorem littlewood_zero_free {B : ℝ} (hB : 0<B) :
    ∀ᶠ T : ℝ in atTop, ∀ σ t : ℝ, T ≤ |t| → 1-B/Real.log |t| ≤ σ →
      riemannZeta ((σ:ℂ)+t*I) ≠ 0 :=
  littlewood_zero_free_of_stripGrowth littlewood_strip_growth hB

end LixiangAnalyticNumberTheory.RiemannZeta
