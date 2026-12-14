import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryFullLevelDomain
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryFourierIntegral

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryExtractedAnalyticReduction (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

noncomputable section
open Classical Finset Filter
open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wExtractedBlockExponential (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop)
    (R S ξ : ℝ) (b : ℕ) (u : ℝ) : ℂ :=
  wFourierExponentialSum
    (frequencyBlock (wExtractedFrequencies H N Q a P R S ξ) Prod.snd b)
    (fun t => wExtractedCoefficient β c₁ γ ζ t.1) a
    (fun t => (wExtractedOriginal t.1).1.1)
    (fun t => (wExtractedOriginal t.1).1.2)
    (fun t => (wExtractedOriginal t.1).2.1)
    (fun t => (wExtractedOriginal t.1).2.2) Prod.snd u

theorem wExtractedFrequencyBlock_le_max {M : ℝ} (hM : 0 < M)
    (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop)
    (R S ξ : ℝ) (b : ℕ) :
    ∃ y ∈ Set.Icc (1 / 2 : ℝ) 3,
      (∀ z ∈ Set.Icc (1 / 2 : ℝ) 3,
        ‖wExtractedBlockExponential H N Q β c₁ γ ζ a P R S ξ b (M * z)‖ ≤
          ‖wExtractedBlockExponential H N Q β c₁ γ ζ a P R S ξ b (M * y)‖) ∧
      ‖∑ t ∈ frequencyBlock (wExtractedFrequencies H N Q a P R S ξ) Prod.snd b,
        wExtractedFrequencyTerm M β c₁ γ ζ a t‖ ≤
          3 * M * ‖wExtractedBlockExponential H N Q β c₁ γ ζ a P R S ξ b (M * y)‖ := by
  exact norm_sum_wPoissonFrequency_le_three_mul_max hM _ _ _ _ _ _ _ _
    (fun _ ht => (Finset.mem_filter.mp ht).2.1)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
