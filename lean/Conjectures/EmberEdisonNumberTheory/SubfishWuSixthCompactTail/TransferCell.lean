import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthPanelIntegralLower.RationalProfileLower

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) the subfish-zhou/goldbach-lean authors. Adapted for Goldbach Proofs.
https://github.com/subfish-zhou/goldbach-lean/blob/591d56c105533ea4416870944e63dbdb6edc124e/research/wu2008/src/WR2XiSourceLowerCertificate.lean
-/

noncomputable section
namespace WuPaper.R2Xi.SourceRational
open Real NodeExtension Finset
open scoped Classical

def transferCellNumerator : ℕ → ℕ
  | 6 => 617961556
  | 7 => 486623789
  | 8 => 362258103
  | 9 => 269571518
  | 10 => 242023177
  | 11 => 200510107
  | 12 => 164522938
  | 13 => 134553902
  | 14 => 109571405
  | 15 => 88745491
  | 16 => 71402620
  | 17 => 56991954
  | 18 => 45059889
  | 19 => 35230554
  | 20 => 27190728
  | 21 => 20678043
  | 22 => 15471700
  | 23 => 11374197
  | 24 => 8197625
  | 25 => 5765314
  | 26 => 3920762
  | 27 => 2526953
  | 28 => 1464258
  | 29 => 640222
  | _ => 0

theorem transferCell_paid {i : ℕ} (hi : 6 ≤ i) (hi29 : i ≤ 29) :
    (transferCellNumerator i:ℝ)/1000000000000 ≤
      WuPaper.R2Xi.SourceRational.upperLower i*SourceLogRational.lower (NodeExtension.rNode i/NodeExtension.rNode (i-1)) := by
  interval_cases i <;> norm_num [transferCellNumerator, WuPaper.R2Xi.SourceRational.upperLower, WuPaper.R2Xi.SourceRational.upperNumerator,
    NodeExtension.rNode, SourceLogRational.lower, WuPaper.R2Xi.RationalCandidate.lowerH]


end WuPaper.R2Xi.SourceRational
