import Mathlib
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthCompactTail.DirectCheck

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) the subfish-zhou/goldbach-lean authors. Adapted for Goldbach Proofs.
https://github.com/subfish-zhou/goldbach-lean/blob/591d56c105533ea4416870944e63dbdb6edc124e/research/wu2008/src/WR2XiSixthTailCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.SubfishWuSixthCompactTail :
    ∀ (k : ℕ) (s : ℝ), 2 ≤ k → k ≤ 11 →
  (if k = 2 then (1 : ℝ) else NodeExtension.rNode (k - 1)) ≤ s - 1 →
  s - 1 ≤ NodeExtension.rNode k →
  let tail : ℕ → ℕ
  | 2 => 5535423130
  | 3 => 4575665125
  | 4 => 3717705858
  | 5 => 2982256805
  | 6 => 2364295249
  | 7 => 1877671460
  | 8 => 1515413357
  | 9 => 1245841839
  | 10 => 1003818662
  | 11 => 803308555
  | _ => 0
  WuPaper.R2Xi.SourceRational.upperLower k *
      WuPaper.SourceLogRational.lower (NodeExtension.rNode k / (s - 1)) +
    (tail k : ℝ) / 1000000000000 ≤ WuPaper.R2Xi.SixthContinuous.pointLower s := by
  intro k s hk hk11 hs0 hs1
  exact WuPaper.R2Xi.SixthContinuous.compact_point_lower hk hk11 hs0 hs1
