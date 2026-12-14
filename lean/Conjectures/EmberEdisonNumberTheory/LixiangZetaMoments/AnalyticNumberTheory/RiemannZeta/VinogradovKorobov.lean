import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.ExponentialSums.VinogradovLogarithmicSums
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.VinogradovKorobovZeroFree

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.RiemannZeta.VinogradovKorobov (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

open Real Complex Filter
open LixiangAnalyticNumberTheory.ExponentialSums LixiangAnalyticNumberTheory.PrimeDistribution
namespace LixiangAnalyticNumberTheory.RiemannZeta

theorem vinogradovKorobov_strip_growth : VinogradovKorobovStripGrowth :=
  vinogradovKorobov_growth_of_blocks vinogradov_logarithmic_block

theorem vinogradovKorobov_zero_free :
    ∃ d>(0:ℝ), ∀ᶠ T : ℝ in atTop, ∀ σ t : ℝ, T≤|t| →
      1-d/vinogradovKorobovDenom |t|≤σ → riemannZeta ((σ:ℂ)+t*I)≠0 :=
  vinogradovKorobov_zero_free_of_stripGrowth vinogradovKorobov_strip_growth

theorem vinogradovKorobov_zero_gap : VinogradovKorobovZeroFreeHypothesis :=
  vinogradovKorobov_zero_free_of_blocks vinogradov_logarithmic_block

theorem superLogZeroFree : SuperLogZeroFreeHypothesis :=
  superLogZeroFree_of_vinogradovKorobov vinogradovKorobov_zero_gap

end LixiangAnalyticNumberTheory.RiemannZeta
