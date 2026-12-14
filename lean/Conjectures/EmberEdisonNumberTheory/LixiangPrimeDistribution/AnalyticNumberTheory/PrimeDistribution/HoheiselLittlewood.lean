import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.Hoheisel
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.Littlewood

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.PrimeDistribution.HoheiselLittlewood (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section
open Filter Asymptotics
open scoped Topology
open LixiangAnalyticNumberTheory.RiemannZeta
namespace LixiangAnalyticNumberTheory.PrimeDistribution

theorem hoheisel_prime_asymptotic_of_strip_growth (h : LittlewoodStripGrowth) :
    ∃ θ₀ ∈ Set.Ioo (1/2:ℝ) 1, ∀ θ ∈ Set.Ico θ₀ 1,
      (fun x : ℝ => primePi (x+x^θ)-primePi x) ~[atTop] (fun x : ℝ => x^θ/Real.log x) :=
  hoheisel_prime_asymptotic_of_growing_gap (growingZetaScaledGap_of_arbitrary_width
    (fun _ hB => littlewood_zero_free_of_stripGrowth h hB))

theorem hoheisel_prime_asymptotic :
    ∃ θ₀ ∈ Set.Ioo (1/2:ℝ) 1, ∀ θ ∈ Set.Ico θ₀ 1,
      (fun x : ℝ => primePi (x+x^θ)-primePi x) ~[atTop] (fun x : ℝ => x^θ/Real.log x) :=
  hoheisel_prime_asymptotic_of_strip_growth littlewood_strip_growth

theorem hoheisel_chebyshev_asymptotic :
    ∃ θ₀ ∈ Set.Ioo (1/2:ℝ) 1, ∀ θ ∈ Set.Ico θ₀ 1,
      ((fun x : ℝ => Chebyshev.psi (x+x^θ)-Chebyshev.psi x) ~[atTop] (fun x : ℝ => x^θ)) ∧
      ((fun x : ℝ => Chebyshev.theta (x+x^θ)-Chebyshev.theta x) ~[atTop] (fun x : ℝ => x^θ)) := by
  obtain ⟨θ₀,hθ₀,H⟩ := hoheisel_power_intervals
  refine ⟨θ₀,hθ₀,fun θ hθ => ?_⟩
  have hψ := (H θ hθ).2 (growingZetaScaledGap_of_arbitrary_width (fun _ hB => littlewood_zero_free hB))
  exact ⟨hψ,theta_shortInterval_of_psi_equivalent (hθ₀.1.trans_le hθ.1) hθ.2.le hψ⟩

end LixiangAnalyticNumberTheory.PrimeDistribution
