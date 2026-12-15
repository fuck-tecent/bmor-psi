import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthRawCertificate
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionCertificate

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalEighthCertificate.lean
-/

noncomputable section
namespace WuPaper.ClassicalEighth
theorem eighth_main_upper : Wu08TerminalAlignment.eighthMain ≤ (13199:ℝ)/2500 := by
  have hr := raw_upper
  have hc := ClassicalEighthCorrection.correction_lower
  unfold Wu08TerminalAlignment.eighthMain
  linarith only [hr,hc]
end WuPaper.ClassicalEighth
