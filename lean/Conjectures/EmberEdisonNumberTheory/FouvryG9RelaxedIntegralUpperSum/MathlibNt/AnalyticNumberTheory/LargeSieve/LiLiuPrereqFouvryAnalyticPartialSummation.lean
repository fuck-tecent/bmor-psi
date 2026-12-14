import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryAnalyticPrefix
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryRectangleSlowVariation

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryAnalyticPartialSummation (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

noncomputable section
open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open FouvryPrereq

def wAnalyticVariationConstant (Z : ℝ) : ℝ :=
  2048 * (6 + 2 * Real.pi) ^ 5 * (1 + 112 * Z) ^ 5

theorem wAnalyticVariationConstant_nonneg {Z : ℝ} (hZ : 0 ≤ Z) :
    0 ≤ wAnalyticVariationConstant Z := by
  unfold wAnalyticVariationConstant
  positivity

def wAnalyticKeyPrefixMajorant (U : Finset (WExtractedTuple × ℤ))
    (K : WExtractedKey) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ j ∈ U.image wAnalyticDyadicKey, wBlockAmplitude K j *
    (wAnalyticBlockPrefixMax (wAnalyticDyadicBlock U j true) j β c₁ γ ζ a +
      wAnalyticBlockPrefixMax (wAnalyticDyadicBlock U j false) j β c₁ γ ζ a)

theorem wAnalyticKeyPrefixMajorant_nonneg (U : Finset (WExtractedTuple × ℤ))
    (K : WExtractedKey) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) :
    0 ≤ wAnalyticKeyPrefixMajorant U K β c₁ γ ζ a := by
  apply sum_nonneg
  intro j _
  exact mul_nonneg (by unfold wBlockAmplitude; positivity)
    (add_nonneg (wAnalyticBlockPrefixMax_nonneg _ _ _ _ _ _ _)
      (wAnalyticBlockPrefixMax_nonneg _ _ _ _ _ _ _))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
