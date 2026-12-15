import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalFourthTableCheck
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalFourthBqSoundness

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalFourthAllLog.lean
-/

namespace WuPaper.ClassicalFourthConditions
theorem all_Log (i : ℕ) (hi : i < 10541) : WuPaper.ClassicalB.splitUpper (WuPaper.ClassicalFourthRecurrence.node 2 (i)) ≤ val WuPaper.ClassicalFourthData.Bq (i) := by
  apply ClassicalFourthTableCheck.logCondition_sound
  exact FourthBqInteger.Bq_paid (by omega)
end WuPaper.ClassicalFourthConditions
