import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalCCertificate
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalSecondCertificate
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalSeventhCertificate
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCertificate
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalNinthCertificate
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ClassicalSlotBudget

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalKnownSlots.lean
-/

noncomputable section
namespace WuPaper.ClassicalSlots
open Wu08TerminalAlignment

/-- The remaining classical numerical obligations are exactly slots four, five and six. -/
theorem classical_lower_of_three_slots
    (h4 : fourthMain ≤ (1964373:ℝ)/100000)
    (h5 : (165533:ℝ)/100000 ≤ fifthMain)
    (h6 : (381909:ℝ)/100000 ≤ sixthMain) :
    (17401:ℝ)/20000 ≤ R2Xi.SourceContinuousCount.classicalPart := by
  apply classical_lower_of_slots ClassicalC.first_main_lower ClassicalSecond.second_main_lower
    h4 h5 h6 ClassicalSeventh.seventh_main_upper ClassicalEighth.eighth_main_upper
  have h := ClassicalNinth.ninth_main_upper
  norm_num only at h ⊢
  exact h

end WuPaper.ClassicalSlots
