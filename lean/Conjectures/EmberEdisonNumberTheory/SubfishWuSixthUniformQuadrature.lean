import Mathlib
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthUniformQuadrature.UniformGrid

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) the subfish-zhou/goldbach-lean authors. Adapted for Goldbach Proofs.
https://github.com/subfish-zhou/goldbach-lean/blob/591d56c105533ea4416870944e63dbdb6edc124e/research/wu2008/src/WR2XiSixthUniformGrid.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.SubfishWuSixthUniformQuadrature :
    ∀ (q : ℕ → ℝ) (target : ℝ),
  let x : ℕ → ℝ := fun i => 2 + ((41453 : ℝ) / 10300 - 2) * (i : ℝ) / 1024
  (∀ i < 1024, q i ≤ 8 * (x (i + 1) - x i) *
    (WuPaper.R2Xi.SixthContinuous.densityLower (x i) (x (i + 1)) * WuPaper.R2Xi.SixthContinuous.pointLower (x (i + 1)))) →
  target ≤ Finset.sum (Finset.range 1024) q →
  target ≤ 8 * intervalIntegral
    (fun s => WuPaper.R2Xi.SixthContinuous.density s *
      WuTarget.W01Continuous.hContinuous WuPaper.R2Xi.RationalCandidate.lowerH s)
    2 WuSource.SrcSixthGain.endpoint MeasureTheory.volume := by
  intro q target
  dsimp only
  intro hq ht
  exact WuPaper.R2Xi.SixthContinuous.uniform_certificate hq ht
