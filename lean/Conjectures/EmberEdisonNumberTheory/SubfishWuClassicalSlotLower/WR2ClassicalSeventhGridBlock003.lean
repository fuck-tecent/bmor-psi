import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalSeventhTableCheck

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalSeventhGridBlock003.lean
-/

namespace WuPaper.ClassicalSeventh
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem grid_block_003 (j : Fin 64) : upperValue ((point (64*3+j.val)+point ((64*3+j.val)+1))/2) ≤ payment (64*3+j.val) := by
  apply ClassicalSeventhTableCheck.condition_sound
  exact (by unfold ClassicalSeventhTableCheck.condition; decide +kernel :
    ∀ j : Fin 64, ClassicalSeventhTableCheck.condition (64*3+j.val)) j
end WuPaper.ClassicalSeventh
