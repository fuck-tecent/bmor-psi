import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart102
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ClassicalCertificate

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalCertificate.lean:10-12
-/

theorem Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower :
    (17401:ℝ)/20000 ≤
      (3*Wu08TerminalAlignment.firstMain+
        Wu08TerminalAlignment.secondMain-Wu08TerminalAlignment.thirdMain-
        Wu08TerminalAlignment.fourthMain+Wu08TerminalAlignment.fifthMain+
        Wu08TerminalAlignment.sixthMain-2*Wu08TerminalAlignment.seventhMain-
        Wu08TerminalAlignment.eighthMain-Wu08TerminalAlignment.ninthMain-
        Wu08OriginalFourWeights.original10-
        Wu08OriginalFourWeights.original11)/4 := by
  simpa only [WuPaper.R2Xi.SourceContinuousCount.classicalPart] using
    WuPaper.ClassicalSlots.classical_lower
