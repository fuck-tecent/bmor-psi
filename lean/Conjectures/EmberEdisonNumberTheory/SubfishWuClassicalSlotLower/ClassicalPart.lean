import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2XiSourceFinalBudget.lean
-/

noncomputable section
namespace WuPaper.R2Xi.SourceContinuousCount
open Wu2008DoubleSieve Wu08TerminalAlignment Wu08OriginalFourWeights

/-- The unchanged original classical slots, with both four-prime costs. -/
def classicalPart : ℝ :=
  (3*firstMain+secondMain-thirdMain-fourthMain+fifthMain+sixthMain-
    2*seventhMain-eighthMain-ninthMain-original10-original11)/4

end WuPaper.R2Xi.SourceContinuousCount
