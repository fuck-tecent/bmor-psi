import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ClassicalKnownSlots
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalFourthCertificate
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalFifthCertificate
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalSixthCertificate

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalCertificate.lean
-/

noncomputable section
namespace WuPaper.ClassicalSlots

/-- All original classical slots, using the fourth slot to control the third. -/
theorem classical_lower : (17401:ℝ)/20000 ≤ R2Xi.SourceContinuousCount.classicalPart :=
  classical_lower_of_three_slots ClassicalFourthConditions.fourth_main_upper
    ClassicalFifthRational.fifth_main_lower ClassicalSixthRational.sixth_main_lower

end WuPaper.ClassicalSlots
